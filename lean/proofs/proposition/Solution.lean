import Target
import Mathlib.Analysis.Subadditive
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

def linked37 (r : Cell37) (S : Shape37) : Prop :=
  r ∈ S ∧ ∀ U : Shape37, r ∈ U → (∃ z ∈ S, z ∉ U) →
    ∃ x ∈ S, x ∈ U ∧ ∃ y ∈ S, y ∉ U ∧ y ∈ near37 x


theorem move37_injective (d : Cell37) : Function.Injective (move37 d) := by
  intro p q same
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [move37, Prod.mk.injEq, add_left_inj] at same
  simp [same.1,same.2]

theorem translate37_comp (a b : Cell37) (s : Shape37) :
    translate37 a (translate37 b s) = translate37 (a+b) s := by
  unfold translate37
  rw [Finset.image_image]
  congr 1
  funext p
  simp [move37,Prod.mk.injEq]
  constructor <;> ring

theorem translate37_zero (s : Shape37) : translate37 0 s = s := by
  have h : move37 0 = id := by funext p; simp [move37]
  simp [translate37,h]

theorem translate37_card (d : Cell37) (s : Shape37) : (translate37 d s).card = s.card :=
  Finset.card_image_of_injective _ (move37_injective d)

theorem move37_mem_translate {d p : Cell37} {s : Shape37} :
    move37 d p ∈ translate37 d s ↔ p ∈ s := by
  constructor
  · intro member
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp member
    exact (move37_injective d eq) ▸ hq
  · exact Finset.mem_image_of_mem _

private theorem minImageShift37 (c : ℤ) (p : Cell37 → ℤ)
    (s t : Shape37) (hs : s.Nonempty) (ht : t.Nonempty)
    (shift : t.image p = (s.image p).image (fun x => x+c)) :
    low37 p t = low37 p s + c := by
  rw [low37, dite_eq_left ht, low37, dite_eq_left hs]
  apply (Finset.min'_eq_iff _ _ _).2
  constructor
  · rw [shift]
    exact Finset.mem_image_of_mem _ (Finset.min'_mem _ _)
  · intro y hy
    rw [shift] at hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact add_le_add_left (Finset.min'_le _ _ hx) c

theorem norm37_translate (d : Cell37) (s : Shape37) :
    norm37 (translate37 d s) = norm37 s := by
  by_cases hs : s.Nonempty
  · have ht : (translate37 d s).Nonempty := hs.image _
    have hfst : low37 Prod.fst (translate37 d s) = low37 Prod.fst s + d.1 := by
      apply minImageShift37 d.1 Prod.fst s _ hs ht
      simp only [translate37, Finset.image_image]
      rfl
    have hsnd : low37 Prod.snd (translate37 d s) = low37 Prod.snd s + d.2 := by
      apply minImageShift37 d.2 Prod.snd s _ hs ht
      simp only [translate37, Finset.image_image]
      rfl
    unfold norm37
    rw [translate37_comp]
    congr 1
    apply Prod.ext <;> simp [offset37,hfst,hsnd]
  · have empty := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    simp [translate37]

theorem norm37_eq_iff_translate (s t : Shape37) :
    norm37 s = norm37 t ↔ ∃ d, translate37 d s = t := by
  constructor
  · intro equal
    refine ⟨-offset37 t + offset37 s, ?_⟩
    rw [← translate37_comp]
    change translate37 (-offset37 t) (norm37 s) = t
    rw [equal]
    unfold norm37
    rw [translate37_comp, neg_add_cancel, translate37_zero]
  · rintro ⟨d,rfl⟩
    exact (norm37_translate d s).symm

theorem near37_move (d p : Cell37) :
    near37 (move37 d p) = translate37 d (near37 p) := by
  unfold near37 translate37
  simp only [Finset.image_insert,Finset.image_singleton,move37]
  have add (a b : ℤ) : a+b+1 = a+1+b := by ring
  have sub (a b : ℤ) : a+b-1 = a-1+b := by ring
  rw [add,sub,add,sub]

theorem norm37_singleton (p : Cell37) : norm37 {p} = {(0,0)} := by
  have hx : low37 Prod.fst ({p} : Shape37) = p.1 := by
    simp [low37, Finset.singleton_nonempty]
  have hy : low37 Prod.snd ({p} : Shape37) = p.2 := by
    simp [low37, Finset.singleton_nonempty]
  simp [norm37,offset37,hx,hy,translate37,move37]

theorem singletonLinked37 (r : Cell37) : linked37 r {r} := by
  refine ⟨by simp, ?_⟩
  intro U hr missing
  obtain ⟨z, hz, outside⟩ := missing
  exact (outside ((Finset.mem_singleton.mp hz).symm ▸ hr)).elim

theorem linkedInsert37 {s : Shape37} {r p q : Cell37} (h : linked37 r s)
    (hp : p ∈ s) (near : q ∈ near37 p) : linked37 r (insert q s) := by
  refine ⟨Finset.mem_insert_of_mem h.1, ?_⟩
  intro U hr outside
  by_cases oldOutside : ∃ z ∈ s, z ∉ U
  · obtain ⟨x,hx,xIn,y,hy,yOut,adj⟩ := h.2 U hr oldOutside
    exact ⟨x,Finset.mem_insert_of_mem hx,xIn,y,Finset.mem_insert_of_mem hy,yOut,adj⟩
  · have pIn : p ∈ U := by
      by_contra! missed
      exact oldOutside ⟨p,hp,missed⟩
    obtain ⟨y,hy,yOut⟩ := outside
    have yEq := (Finset.mem_insert.mp hy).resolve_right (fun hy => oldOutside ⟨y,hy,yOut⟩)
    subst y
    exact ⟨p,Finset.mem_insert_of_mem hp,pIn,q,Finset.mem_insert_self _ _,yOut,near⟩

theorem linkedTranslate37 {s : Shape37} {r : Cell37} (h : linked37 r s) (d : Cell37) :
    linked37 (move37 d r) (translate37 d s) := by
  refine ⟨move37_mem_translate.mpr h.1, ?_⟩
  intro U hr outside
  let before := s.filter (fun p => move37 d p ∈ U)
  have rBefore : r ∈ before := Finset.mem_filter.mpr ⟨h.1,hr⟩
  obtain ⟨z,hz,zOut⟩ := outside
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  have wOut : w ∉ before := fun h => zOut (Finset.mem_filter.mp h).2
  obtain ⟨p,hp,pIn,q,hq,qOut,adj⟩ := h.2 before rBefore ⟨w,hw,wOut⟩
  refine ⟨move37 d p,move37_mem_translate.mpr hp,(Finset.mem_filter.mp pIn).2,
    move37 d q,move37_mem_translate.mpr hq,fun h => qOut (Finset.mem_filter.mpr ⟨hq,h⟩),?_⟩
  rw [near37_move]
  exact move37_mem_translate.mpr adj

theorem fixed37_sound {k : ℕ} {s : Shape37} (hs : s ∈ fixed37 k) :
    s.card = k+1 ∧ (∃ r, linked37 r s) ∧ norm37 s = s := by
  induction k generalizing s with
  | zero =>
      have e : s = {(0,0)} := Finset.mem_singleton.mp hs
      subst s
      exact ⟨rfl,⟨_,singletonLinked37 (0,0)⟩,norm37_singleton (0,0)⟩
  | succ k ih =>
      obtain ⟨old,ho,added⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨next,hn,rfl⟩ := Finset.mem_image.mp added
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨adjacent,absent⟩ := Finset.mem_filter.mp hq
      obtain ⟨p,hp,near⟩ := Finset.mem_biUnion.mp adjacent
      obtain ⟨card,⟨r,connected⟩,_⟩ := ih ho
      refine ⟨?_,⟨_,linkedTranslate37 (linkedInsert37 connected hp near) _⟩,?_⟩
      · rw [norm37,translate37_card,Finset.card_insert_of_notMem absent,card]
      · exact norm37_translate _ _

theorem fixed37_complete {s : Shape37} {r : Cell37} (linked : linked37 r s)
    {k : ℕ} (size : s.card = k+1) : norm37 s ∈ fixed37 k := by
  have grow : ∀ i, i ≤ k → ∃ U : Shape37, U ⊆ s ∧ r ∈ U ∧ U.card = i+1 ∧ norm37 U ∈ fixed37 i := by
    intro i
    induction i with
    | zero =>
        intro _
        refine ⟨{r}, Finset.singleton_subset_iff.mpr linked.1, by simp, by simp, ?_⟩
        rw [norm37_singleton]
        exact Finset.mem_singleton.mpr rfl
    | succ i ih =>
        intro hi
        obtain ⟨U, sub, root, card, UGenerated⟩ := ih (by omega)
        have different : ∃ z ∈ s, z ∉ U := by
          by_contra! none
          have bound := Finset.card_le_card (show s ⊆ U from fun z hz => none z hz)
          omega
        obtain ⟨p,hp,pIn,q,hq,qOut,near⟩ := linked.2 U root different
        refine ⟨insert q U, (by intro z hz; rcases Finset.mem_insert.mp hz with eq | inOld; exacts [eq ▸ hq, sub inOld]), Finset.mem_insert_of_mem root,
          by rw [Finset.card_insert_of_notMem qOut,card], ?_⟩
        let d := offset37 U
        have newStep : insert (move37 d q) (norm37 U) ∈ step37 (norm37 U) := by
          apply Finset.mem_image.mpr
          refine ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨move37 d p,
            move37_mem_translate.mpr pIn, ?_⟩,fun h => qOut (move37_mem_translate.mp h)⟩,rfl⟩
          rw [near37_move]
          exact move37_mem_translate.mpr near
        have same : insert (move37 d q) (norm37 U) = translate37 d (insert q U) := by
          unfold norm37 translate37
          rw [Finset.image_insert]
        unfold fixed37
        apply Finset.mem_biUnion.mpr
        refine ⟨norm37 U,UGenerated,Finset.mem_image.mpr ⟨_,newStep,?_⟩⟩
        rw [same,norm37_translate]
  obtain ⟨U, sub, _, card, done⟩ := grow k le_rfl
  have equal : U = s := Finset.eq_of_subset_of_card_le sub (by rw [size,card])
  rwa [equal] at done

private theorem nearSymmetric37 {p q : Cell37} (h : q ∈ near37 p) : p ∈ near37 q := by
  rcases p with ⟨x,y⟩
  simp only [near37,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;>
    simp [near37,Finset.mem_insert,Finset.mem_singleton]

private theorem linkedChangeRoot37 {s : Shape37} {r p : Cell37}
    (h : linked37 r s) (pMem : p ∈ s) : linked37 p s := by
  refine ⟨pMem,?_⟩
  intro U pIn outside
  by_cases rIn : r ∈ U
  · exact h.2 U rIn outside
  · let other := s \ U
    have rOther : r ∈ other := Finset.mem_sdiff.mpr ⟨h.1,rIn⟩
    have pOutsideOther : p ∉ other := fun q => (Finset.mem_sdiff.mp q).2 pIn
    obtain ⟨x,hx,xIn,y,hy,yOut,near⟩ := h.2 other rOther ⟨p,pMem,pOutsideOther⟩
    have yIn : y ∈ U := by
      by_contra! missed
      exact yOut (Finset.mem_sdiff.mpr ⟨hy,missed⟩)
    exact ⟨y,hy,yIn,x,hx,(Finset.mem_sdiff.mp xIn).2,nearSymmetric37 near⟩

private theorem linkedUnion37 {s t : Shape37} {r p q : Cell37} (hs : linked37 r s)
    (ht : linked37 q t) (pMem : p ∈ s) (bridge : q ∈ near37 p) :
    linked37 r (s ∪ t) := by
  refine ⟨Finset.mem_union_left _ hs.1,?_⟩
  intro U rIn missing
  by_cases leftMissing : ∃ x ∈ s, x ∉ U
  · obtain ⟨x,hx,xIn,y,hy,yOut,near⟩ := hs.2 U rIn leftMissing
    exact ⟨x,Finset.mem_union_left _ hx,xIn,y,Finset.mem_union_left _ hy,yOut,near⟩
  have leftAll : s ⊆ U := by
    intro x hx
    by_contra! missed
    exact leftMissing ⟨x,hx,missed⟩
  by_cases qIn : q ∈ U
  · have rightMissing : ∃ y ∈ t, y ∉ U := by
      obtain ⟨y,hy,yOut⟩ := missing
      exact ⟨y,(Finset.mem_union.mp hy).resolve_left (fun h => yOut (leftAll h)),yOut⟩
    obtain ⟨x,hx,xIn,y,hy,yOut,near⟩ := ht.2 U qIn rightMissing
    exact ⟨x,Finset.mem_union_right _ hx,xIn,y,Finset.mem_union_right _ hy,yOut,near⟩
  · exact ⟨p,Finset.mem_union_left _ pMem,leftAll pMem,q,Finset.mem_union_right _ ht.1,qIn,bridge⟩

theorem translateUnion37 (d : Cell37) (s t : Shape37) :
    translate37 d (s ∪ t) = translate37 d s ∪ translate37 d t := by
  exact Finset.image_union _ _

private theorem pointFirstTranslate37 (d : Cell37) (p : Cell37) : (move37 d p).1 = p.1 + d.1 := rfl

private theorem disjointOfSeparation37 {s t : Shape37} (separated : ∀ p ∈ s, ∀ q ∈ t, p.1 < q.1) :
    Disjoint s t := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact (lt_irrefl _ (separated p hp p hq))

private theorem translateSeparation37 {s t : Shape37} (d : Cell37)
    (separated : ∀ p ∈ s, ∀ q ∈ t, p.1 < q.1) :
    ∀ p ∈ translate37 d s, ∀ q ∈ translate37 d t, p.1 < q.1 := by
  intro x hx y hy
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
  exact add_lt_add_left (separated p hp q hq) d.1

private theorem uniqueSeparatedSplit37 {s t u v : Shape37}
    (first : ∀ p ∈ s, ∀ q ∈ t, p.1 < q.1)
    (second : ∀ p ∈ u, ∀ q ∈ v, p.1 < q.1)
    (total : s ∪ t = u ∪ v) (sameCard : s.card = u.card) :
    s = u ∧ t = v := by
  have left : s ⊆ u := by
    intro a ha
    by_contra! aOut
    have aIn : a ∈ v := by
      have : a ∈ u ∪ v := total ▸ Finset.mem_union_left _ ha
      exact (Finset.mem_union.mp this).resolve_left aOut
    have other : ∃ b ∈ u, b ∉ s := by
      by_contra! all
      have equal := Finset.eq_of_subset_of_card_le (show u ⊆ s from all) sameCard.le
      exact aOut (equal ▸ ha)
    obtain ⟨b,hb,bOut⟩ := other
    have bIn : b ∈ t := by
      have : b ∈ s ∪ t := total.symm ▸ Finset.mem_union_left _ hb
      exact (Finset.mem_union.mp this).resolve_left bOut
    exact (lt_asymm (first a ha b bIn)) (second b hb a aIn)
  have equal := Finset.eq_of_subset_of_card_le left sameCard.ge
  subst u
  refine ⟨rfl,?_⟩
  ext x
  constructor
  · intro ht
    have : x ∈ s ∪ v := total ▸ Finset.mem_union_right _ ht
    exact (Finset.mem_union.mp this).resolve_left
      (fun hs => lt_irrefl _ (first x hs x ht))
  · intro hv
    have : x ∈ s ∪ t := total.symm ▸ Finset.mem_union_right _ hv
    exact (Finset.mem_union.mp this).resolve_left
      (fun hs => lt_irrefl _ (second x hs x hv))

private theorem glueExists37 {s t : Shape37} {r u : Cell37}
    (left : linked37 r s) (right : linked37 u t) :
    ∃ d : Cell37,
      (∀ p ∈ s, ∀ q ∈ translate37 d t, p.1 < q.1) ∧ linked37 r (s ∪ translate37 d t) := by
  let rightmost := (s.image Prod.fst).max' ((show s.Nonempty from ⟨r,left.1⟩).image Prod.fst)
  let leftmost := (t.image Prod.fst).min' ((show t.Nonempty from ⟨u,right.1⟩).image Prod.fst)
  obtain ⟨p,hp,hpx⟩ := Finset.mem_image.mp (show rightmost ∈ s.image Prod.fst from Finset.max'_mem _ _)
  obtain ⟨q,hq,hqx⟩ := Finset.mem_image.mp (show leftmost ∈ t.image Prod.fst from Finset.min'_mem _ _)
  let d : Cell37 := (p.1+1-q.1,p.2-q.2)
  have moved : move37 d q = (p.1+1,p.2) := by
    apply Prod.ext <;> simp [move37,d]
  refine ⟨d,?_,linkedUnion37 left (linkedTranslate37 (linkedChangeRoot37 right hq) d) hp ?_⟩
  · intro a ha b hb
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    have lower : leftmost ≤ v.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hv)
    have upper : a.1 ≤ rightmost := Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst ha)
    change a.1 < v.1 + (p.1+1-q.1)
    omega
  · rw [moved]
    simp [near37]

theorem fixedConcatenationBound37 (m n : ℕ) :
    (fixed37 m).card * (fixed37 n).card ≤ (fixed37 (m+n+1)).card := by
  classical
  let I := ↥(fixed37 m) × ↥(fixed37 n)
  have each (p : I) : ∃ d : Cell37,
      (∀ a ∈ p.1.val, ∀ b ∈ translate37 d p.2.val, a.1 < b.1) ∧
      ∃ r, linked37 r (p.1.val ∪ translate37 d p.2.val) := by
    obtain ⟨r,l⟩ := (fixed37_sound p.1.property).2.1
    obtain ⟨u,rh⟩ := (fixed37_sound p.2.property).2.1
    obtain ⟨d,separated,combined⟩ := glueExists37 l rh
    exact ⟨d,separated,r,combined⟩
  let shift (p : I) := (each p).choose
  have sep (p : I) := (each p).choose_spec.1
  let joined (p : I) := p.1.val ∪ translate37 (shift p) p.2.val
  let map (p : I) : ↥(fixed37 (m+n+1)) := ⟨norm37 (joined p),by
    obtain ⟨r,hr⟩ := (each p).choose_spec.2
    apply fixed37_complete hr
    change (p.1.val ∪ translate37 (shift p) p.2.val).card = m+n+1+1
    rw [Finset.card_union_of_disjoint (disjointOfSeparation37 (sep p)),translate37_card,
      (fixed37_sound p.1.property).1,(fixed37_sound p.2.property).1]
    omega⟩
  have inj : Function.Injective map := by
    intro p q equal
    have norms : norm37 (joined p) = norm37 (joined q) := congrArg Subtype.val equal
    obtain ⟨d, hd⟩ := (norm37_eq_iff_translate _ _).mp norms
    change translate37 d (p.1.val ∪ translate37 (shift p) p.2.val) =
      q.1.val ∪ translate37 (shift q) q.2.val at hd
    rw [translateUnion37] at hd
    have lc : (translate37 d p.1.val).card = q.1.val.card := by
      rw [translate37_card,(fixed37_sound p.1.property).1,(fixed37_sound q.1.property).1]
    obtain ⟨left,right⟩ := uniqueSeparatedSplit37 (translateSeparation37 d (sep p)) (sep q) hd lc
    have first := congrArg norm37 left
    rw [norm37_translate,(fixed37_sound p.1.property).2.2,(fixed37_sound q.1.property).2.2] at first
    have second := congrArg norm37 right
    rw [norm37_translate,norm37_translate,norm37_translate,
      (fixed37_sound p.2.property).2.2,(fixed37_sound q.2.property).2.2] at second
    exact Prod.ext (Subtype.ext first) (Subtype.ext second)
  simpa only [I,Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective map inj

private theorem adjacencySymmetric37 {p q : Cell37} (h : q ∈ near37 p) : p ∈ near37 q := by
  rcases p with ⟨x,y⟩
  simp only [near37,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp [near37,Finset.mem_insert,Finset.mem_singleton]

private theorem adjacencyIrreflexive37 (p : Cell37) : p ∉ near37 p := by
  rcases p with ⟨x,y⟩
  simp [near37,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  omega

def shapeGraph37 (s : Shape37) : SimpleGraph ↥s where
  Adj p q := q.val ∈ near37 p.val
  symm := ⟨fun _ _ => adjacencySymmetric37⟩
  loopless := ⟨fun p => adjacencyIrreflexive37 p.val⟩

theorem linkedGraphConnected37 {s : Shape37} {r : Cell37} (linked : linked37 r s) :
    (shapeGraph37 s).Connected := by
  classical
  let origin : ↥s := ⟨r,linked.1⟩
  have reach (v : ↥s) : (shapeGraph37 s).Reachable origin v := by
    by_contra missing
    let U := ((Finset.univ : Finset ↥s).filter (fun v => (shapeGraph37 s).Reachable origin v)).image Subtype.val
    have rIn : r ∈ U := Finset.mem_image.mpr ⟨origin, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩,rfl⟩
    have getReach {p : Cell37} (h : p ∈ U) (hp : p ∈ s) :
        (shapeGraph37 s).Reachable origin ⟨p,hp⟩ := by
      obtain ⟨a,ha,e⟩ := Finset.mem_image.mp h
      have eq : a = ⟨p,hp⟩ := Subtype.ext e
      exact eq ▸ (Finset.mem_filter.mp ha).2
    have vOut : v.val ∉ U := fun h => missing (getReach h v.property)
    obtain ⟨p,hp,pIn,q,hq,qOut,edge⟩ := linked.2 U rIn ⟨v.val,v.property,vOut⟩
    let last : ↥s := ⟨q,hq⟩
    have joined : (shapeGraph37 s).Reachable origin last :=
      (getReach pIn hp).trans (SimpleGraph.Adj.reachable (G:=shapeGraph37 s) edge)
    exact qOut (Finset.mem_image.mpr ⟨last,Finset.mem_filter.mpr ⟨Finset.mem_univ _,joined⟩,rfl⟩)
  let : Nonempty ↥s := ⟨origin⟩
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

theorem linkedGraphSpanningTree37 {s : Shape37} {r : Cell37} (linked : linked37 r s) :
    ∃ T ≤ shapeGraph37 s, T.IsTree := (linkedGraphConnected37 linked).exists_isTree_le

instance shapeGraphDecidableAdj37 (s : Shape37) : DecidableRel (shapeGraph37 s).Adj :=
  fun p q => inferInstanceAs (Decidable (q.val ∈ near37 p.val))

theorem shapeGraphDegreeBound37 (s : Shape37) (p : ↥s) :
    (shapeGraph37 s).degree p ≤ 4 := by
  classical
  let map : (shapeGraph37 s).neighborSet p → ↥(near37 p.val) :=
    fun q => ⟨q.val.val,q.property⟩
  have injective : Function.Injective map := by
    intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun v : ↥(near37 p.val) => v.val) eq
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  refine (Fintype.card_le_of_injective map injective).trans ?_
  rw [Fintype.card_coe]
  unfold near37
  calc
    _ ≤ ({(p.val.1-1,p.val.2), (p.val.1,p.val.2+1), (p.val.1,p.val.2-1)} : Shape37).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ (({(p.val.1,p.val.2+1), (p.val.1,p.val.2-1)} : Shape37).card + 1) + 1 :=
      Nat.add_le_add_right (Finset.card_insert_le _ _) _
    _ ≤ 4 := by
      have h := Finset.card_insert_le (s := ({(p.val.1,p.val.2-1)} : Shape37)) (a := (p.val.1,p.val.2+1))
      rw [Finset.card_singleton] at h
      omega

theorem balancedBranchFromComponentSizes37 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (neighbors : V → Finset V) (size : V → V → ℕ) (n : ℕ)
    (nonempty : ∀ v, (neighbors v).Nonempty)
    (degree : ∀ v, (neighbors v).card ≤ 4)
    (partition : ∀ v, (∑ w ∈ neighbors v, size v w) = n-1)
    (reverse : ∀ {v w}, w ∈ neighbors v → size v w + size w v = n)
    (forward : ∀ {v w u}, w ∈ neighbors v → u ∈ neighbors w → u ≠ v → size w u < size v w) :
    ∃ v w, w ∈ neighbors v ∧ n ≤ 4*size v w+1 ∧ 2*size v w ≤ n := by
  classical
  let largest (v : V) := ((neighbors v).image (size v)).max' ((nonempty v).image _)
  obtain ⟨v,_,minimal⟩ := (Finset.univ : Finset V).exists_min_image largest Finset.univ_nonempty
  obtain ⟨w,hw,asMax⟩ := Finset.mem_image.mp (Finset.max'_mem ((neighbors v).image (size v))
    ((nonempty v).image (size v)))
  change size v w = largest v at asMax
  have allSmaller (x : V) (hx : x ∈ neighbors v) : size v x ≤ size v w := by
    rw [asMax]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx)
  have sumBound : n-1 ≤ 4*size v w := by
    rw [← partition v]
    calc
      _ ≤ ∑ _ ∈ neighbors v, size v w := Finset.sum_le_sum allSmaller
      _ = (neighbors v).card * size v w := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (degree v)
  refine ⟨v,w,hw,by omega,?_⟩
  by_contra! tooBig
  have less (h : ℕ) (hh : h ∈ (neighbors w).image (size w)) : h < size v w := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hh
    by_cases eq : u = v
    · subst u
      have complement := reverse hw
      omega
    · exact forward hw hu eq
  have smaller : largest w < size v w := less _ (Finset.max'_mem _ _)
  exact (not_lt_of_ge (minimal w (Finset.mem_univ w))) (asMax ▸ smaller)

open SimpleGraph
open scoped Sym2

theorem reachableAfterCutEither37 {V : Type} {G : SimpleGraph V}
    {r w x : V} (connected : G.Reachable r x) :
    (G.deleteEdges {s(r,w)}).Reachable r x ∨ (G.deleteEdges {s(r,w)}).Reachable w x := by
  have steps := (G.reachable_iff_reflTransGen r x).mp connected
  induction steps with
  | refl => exact Or.inl Reachable.rfl
  | @tail u v _ edge ih =>
      by_cases removed : s(u,v) = s(r,w)
      · rcases Sym2.eq_iff.mp removed with ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact Or.inr Reachable.rfl
        · exact Or.inl Reachable.rfl
      · have step : (G.deleteEdges {s(r,w)}).Adj u v := deleteEdges_adj.mpr ⟨edge,removed⟩
        exact (ih ((G.reachable_iff_reflTransGen r u).mpr (by assumption))).imp (fun h => h.trans step.reachable) (fun h => h.trans step.reachable)

private theorem reachableAvoidVertex37 {V : Type} {G H : SimpleGraph V} (le : G ≤ H)
    {u x excluded other : V} (walk : G.Reachable u x) (blocked : ¬ G.Reachable u excluded) :
    (H.deleteEdges {s(excluded,other)}).Reachable u x := by
  have steps := (G.reachable_iff_reflTransGen u x).mp walk
  induction steps with
  | refl => exact Reachable.rfl
  | @tail v w prev adj ih =>
      have uToV := (G.reachable_iff_reflTransGen u v).mpr prev
      have notV : v ≠ excluded := fun eq => blocked (eq ▸ uToV)
      have notW : w ≠ excluded := fun eq => blocked (eq ▸ uToV.trans adj.reachable)
      have keep : (H.deleteEdges {s(excluded,other)}).Adj v w := by
        refine deleteEdges_adj.mpr ⟨le adj,?_⟩
        intro same
        rcases Sym2.eq_iff.mp same with ⟨eq,_⟩ | ⟨_,eq⟩
        · exact notV eq
        · exact notW eq
      exact (ih uToV).trans keep.reachable

noncomputable def treeBranch37 {V : Type} [Fintype V] (T : SimpleGraph V) (r w : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => (T.deleteEdges {s(r,w)}).Reachable w x)

theorem mem_treeBranch37 {V : Type} [Fintype V] {T : SimpleGraph V} {r w x : V} :
    x ∈ treeBranch37 T r w ↔ (T.deleteEdges {s(r,w)}).Reachable w x := by
  classical
  simp [treeBranch37]

theorem treeEdgeDisconnects37 {V : Type} {T : SimpleGraph V} (tree : T.IsTree)
    {r w : V} (adj : T.Adj r w) : ¬ (T.deleteEdges {s(r,w)}).Reachable r w := by
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.2 adj)

theorem treeBranchReverse37 {V : Type} [Fintype V] {T : SimpleGraph V} (tree : T.IsTree)
    {r w : V} (adj : T.Adj r w) : (treeBranch37 T r w).card + (treeBranch37 T w r).card = Fintype.card V := by
  classical
  have edgeSymm : s(w,r) = s(r,w) := Sym2.eq_swap
  have cover : treeBranch37 T r w ∪ treeBranch37 T w r = Finset.univ := by
    ext x
    simp only [Finset.mem_union, mem_treeBranch37, edgeSymm, Finset.mem_univ, iff_true]
    exact (reachableAfterCutEither37 (tree.1.preconnected r x)).symm
  have disjoint : Disjoint (treeBranch37 T r w) (treeBranch37 T w r) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [mem_treeBranch37] at hx hy
    rw [edgeSymm] at hy
    exact treeEdgeDisconnects37 tree adj (hy.trans hx.symm)
  rw [← Finset.card_union_of_disjoint disjoint,cover,Finset.card_univ]

theorem treeBranchForward37 {V : Type} [Fintype V] {T : SimpleGraph V} (tree : T.IsTree)
    {r w u : V} (rwAdj : T.Adj r w) (wuAdj : T.Adj w u) (noBack : u ≠ r) :
    (treeBranch37 T w u).card < (treeBranch37 T r w).card := by
  classical
  have wToU : (T.deleteEdges {s(r,w)}).Reachable w u := by
    apply SimpleGraph.Adj.reachable
    refine deleteEdges_adj.mpr ⟨wuAdj,?_⟩
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨h,_⟩ | ⟨_,h⟩
    · exact rwAdj.ne h.symm
    · exact noBack h
  have contained : treeBranch37 T w u ⊆ treeBranch37 T r w := by
    intro x hx
    rw [mem_treeBranch37] at hx ⊢
    have keep := reachableAvoidVertex37 (G := T.deleteEdges {s(w,u)}) (H:=T)
      (deleteEdges_le _) (excluded := w) (other := r) hx (fun h => treeEdgeDisconnects37 tree wuAdj h.symm)
    rw [show s(w,r) = s(r,w) from Sym2.eq_swap] at keep
    exact wToU.trans keep
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨contained,?_⟩
  intro eq
  have wMem : w ∈ treeBranch37 T r w := mem_treeBranch37.mpr Reachable.rfl
  rw [← eq,mem_treeBranch37] at wMem
  exact treeEdgeDisconnects37 tree wuAdj wMem.symm

private theorem treeBranchDisjoint37 {V : Type} [Fintype V] {T : SimpleGraph V}
    (tree : T.IsTree) {r u v : V} (ru : T.Adj r u) (rv : T.Adj r v) (different : u ≠ v) :
    Disjoint (treeBranch37 T r u) (treeBranch37 T r v) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rw [mem_treeBranch37] at hx hy
  have keep : (T.deleteEdges {s(r,v)}).Adj r u := by
    refine deleteEdges_adj.mpr ⟨ru,?_⟩
    intro same
    rcases Sym2.eq_iff.mp same with ⟨_,eq⟩ | ⟨eq,_⟩
    · exact different eq
    · exact rv.ne eq
  have blocked : ¬ (T.deleteEdges {s(r,u)}).Reachable u r := fun h =>
    treeEdgeDisconnects37 tree ru h.symm
  have connected := reachableAvoidVertex37 (H:=T) (deleteEdges_le _) (other := v) hx blocked
  exact treeEdgeDisconnects37 tree rv (keep.reachable.trans (connected.trans hy.symm))

private theorem treeBranchCover37 {V : Type} [Fintype V] {T : SimpleGraph V}
    (tree : T.IsTree) {r x : V} (different : x ≠ r) :
    ∃ u, T.Adj r u ∧ x ∈ treeBranch37 T r u := by
  have reachable := tree.1.preconnected r x
  have steps := (T.reachable_iff_reflTransGen r x).mp reachable
  induction steps with
  | refl => exact (different rfl).elim
  | @tail v w prev edge ih =>
      by_cases rv : v = r
      · subst v
        exact ⟨w,edge,mem_treeBranch37.mpr Reachable.rfl⟩
      · obtain ⟨u,ru,hu⟩ := ih rv ((T.reachable_iff_reflTransGen r v).mpr prev)
        have next : (T.deleteEdges {s(r,u)}).Adj v w := by
          refine deleteEdges_adj.mpr ⟨edge,?_⟩
          intro same
          rcases Sym2.eq_iff.mp same with ⟨eq,_⟩ | ⟨_,eq⟩
          · exact rv eq
          · exact different eq
        exact ⟨u,ru,mem_treeBranch37.mpr ((mem_treeBranch37.mp hu).trans next.reachable)⟩

theorem treeBranchPartition37 {V : Type} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (tree : T.IsTree) (r : V) :
    (∑ u ∈ T.neighborFinset r, (treeBranch37 T r u).card) = Fintype.card V - 1 := by
  classical
  have union : (T.neighborFinset r).biUnion (treeBranch37 T r) = Finset.univ.erase r := by
    ext x
    simp only [Finset.mem_biUnion,Finset.mem_erase,Finset.mem_univ,and_true,mem_neighborFinset]
    constructor
    · rintro ⟨u,adj,mem⟩ rfl
      exact treeEdgeDisconnects37 tree adj (mem_treeBranch37.mp mem).symm
    · exact treeBranchCover37 tree
  have disjoint : Set.PairwiseDisjoint (↑(T.neighborFinset r) : Set V) (treeBranch37 T r) := by
    intro u hu v hv neq
    have au : T.Adj r u := by simpa using hu
    have av : T.Adj r v := by simpa using hv
    exact treeBranchDisjoint37 tree au av neq
  rw [← Finset.card_biUnion disjoint,union,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]

open SimpleGraph
open scoped Sym2

private noncomputable def branchShape37 {s : Shape37} (T : SimpleGraph ↥s) (v w : ↥s) : Shape37 :=
  (treeBranch37 T v w).image Subtype.val

private theorem branchShapeLinked37 {s : Shape37} {T : SimpleGraph ↥s}
    (subgraph : T ≤ shapeGraph37 s) (v w : ↥s) :
    linked37 w.val (branchShape37 T v w) := by
  classical
  let cut := T.deleteEdges {s(v,w)}
  have inBranch {p : ↥s} (reach : cut.Reachable w p) : p.val ∈ branchShape37 T v w :=
    Finset.mem_image.mpr ⟨p,mem_treeBranch37.mpr reach,rfl⟩
  refine ⟨inBranch Reachable.rfl,?_⟩
  intro U wIn outside
  obtain ⟨z,hz,zOut⟩ := outside
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  have reach : cut.Reachable w x := mem_treeBranch37.mp hx
  by_contra missing
  have extend {p q : ↥s} (hp : cut.Reachable w p) (edge : cut.Adj p q)
      (start : p.val ∈ U) : q.val ∈ U := by
    by_contra! qOut
    have forward : (shapeGraph37 s).Adj p q := subgraph ((deleteEdges_le _ : cut ≤ T) edge)
    exact missing ⟨p.val,inBranch hp,start,q.val,inBranch (hp.trans edge.reachable),qOut,forward⟩
  have valid : ∀ y : ↥s, cut.Reachable w y → y.val ∈ U := by
    intro y path
    induction (cut.reachable_iff_reflTransGen w y).mp path with
    | refl => exact wIn
    | @tail p q previous edge ih =>
        have before := (cut.reachable_iff_reflTransGen w p).mpr previous
        exact extend before edge (ih before)
  exact zOut (valid x reach)

private theorem branchShapeCard37 {s : Shape37} (T : SimpleGraph ↥s) (v w : ↥s) :
    (branchShape37 T v w).card = (treeBranch37 T v w).card :=
  Finset.card_image_of_injective _ Subtype.val_injective

theorem balancedConnectedSplit37 {s : Shape37} {origin : Cell37}
    (linked : linked37 origin s) (large : 2 ≤ s.card) :
    ∃ (left right : Shape37) (a b : Cell37),
      left ∪ right = s ∧ Disjoint left right ∧ linked37 a left ∧ linked37 b right ∧
      b ∈ near37 a ∧ s.card ≤ 4*left.card+1 ∧ 2*left.card ≤ s.card := by
  classical
  have : Nonempty ↥s := ⟨⟨origin,linked.1⟩⟩
  have : Nontrivial ↥s := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (show 1 < s.card from large))
  obtain ⟨T,subgraph,tree⟩ := linkedGraphSpanningTree37 linked
  let : DecidableRel T.Adj := Classical.decRel _
  let neighbors (v : ↥s) : Finset ↥s := T.neighborFinset v
  have found := balancedBranchFromComponentSizes37 neighbors
    (fun v w => (treeBranch37 T v w).card) (Fintype.card ↥s)
    (fun p => by
      obtain ⟨q,hq⟩ := tree.1.preconnected.exists_adj_of_nontrivial p
      exact ⟨q,by simpa [neighbors] using hq⟩)
    (fun p => (T.card_neighborFinset_eq_degree p).le.trans
      ((T.degree_le_of_le (v := p) subgraph).trans (shapeGraphDegreeBound37 s p)))
    (treeBranchPartition37 tree)
    (fun mem => treeBranchReverse37 tree (by simpa [neighbors] using mem))
    (fun m₁ m₂ ne => treeBranchForward37 tree (by simpa [neighbors] using m₁) (by simpa [neighbors] using m₂) ne)
  obtain ⟨v,w,adj,lower,upper⟩ := found
  have actual : T.Adj v w := by simpa [neighbors] using adj
  let left := branchShape37 T v w
  let right := branchShape37 T w v
  have cover : left ∪ right = s := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with l|r
      · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp l
        exact z.property
      · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp r
        exact z.property
    · intro hx
      let y : ↥s := ⟨x,hx⟩
      have r := reachableAfterCutEither37 (w := w) (tree.1.preconnected v y)
      rcases r with vr|wr
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨y,mem_treeBranch37.mpr ?_,rfl⟩
        rw [show s(w,v) = s(v,w) from Sym2.eq_swap]
        exact vr
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y,mem_treeBranch37.mpr wr,rfl⟩)
  have disjoint : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hy
    have same : q = p := Subtype.ext eq
    subst q
    rw [mem_treeBranch37] at hp hq
    rw [show s(w,v) = s(v,w) from Sym2.eq_swap] at hq
    exact treeEdgeDisconnects37 tree actual (hq.trans hp.symm)
  refine ⟨left,right,w.val,v.val,cover,disjoint,branchShapeLinked37 subgraph v w,
    branchShapeLinked37 subgraph w v,subgraph actual.symm,?_,?_⟩
  · simpa only [left,branchShapeCard37,Fintype.card_coe] using lower
  · simpa only [left,branchShapeCard37,Fintype.card_coe] using upper

private theorem nearCard37 (p : Cell37) : (near37 p).card ≤ 4 := by
  unfold near37
  calc
    _ ≤ ({(p.1-1,p.2), (p.1,p.2+1), (p.1,p.2-1)} : Shape37).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ (({(p.1,p.2+1), (p.1,p.2-1)} : Shape37).card + 1) + 1 :=
      Nat.add_le_add_right (Finset.card_insert_le _ _) _
    _ ≤ 4 := by
      have h := Finset.card_insert_le (s := ({(p.1,p.2-1)} : Shape37)) (a := (p.1,p.2+1))
      rw [Finset.card_singleton] at h
      omega

private theorem cardBiUnionBound37 {A B : Type} [DecidableEq B] (s : Finset A)
    (f : A → Finset B) (bound : ℕ) (h : ∀ a ∈ s, (f a).card ≤ bound) :
    (s.biUnion f).card ≤ s.card * bound :=
  Finset.card_biUnion_le.trans (by simpa using Finset.sum_le_sum h)

private def joins37 (s t : Shape37) : Finset Shape37 :=
  (s ×ˢ t).biUnion fun pq =>
    (near37 pq.1).image fun r => norm37 (s ∪ translate37 (r - pq.2) t)

private theorem cardJoins37 (s t : Shape37) :
    (joins37 s t).card ≤ s.card * t.card * 4 := by
  unfold joins37
  have bound (pq : Cell37 × Cell37) :
      ((near37 pq.1).image fun r => norm37 (s ∪ translate37 (r-pq.2) t)).card ≤ 4 :=
    Finset.card_image_le.trans (nearCard37 _)
  simpa only [Finset.card_product] using cardBiUnionBound37 (s ×ˢ t) _ 4 (fun pq _ => bound pq)

private theorem normalizedJoinIncluded37 {s t : Shape37} {p q : Cell37}
    (pMem : p ∈ s) (qMem : q ∈ t) (near : q ∈ near37 p) :
    norm37 (s ∪ t) ∈ joins37 (norm37 s) (norm37 t) := by
  let p' := move37 (offset37 s) p
  let q' := move37 (offset37 t) q
  let r := move37 (offset37 s) q
  have pq : (p',q') ∈ norm37 s ×ˢ norm37 t :=
    Finset.mem_product.mpr ⟨move37_mem_translate.mpr pMem,move37_mem_translate.mpr qMem⟩
  have rNear : r ∈ near37 p' := by
    change move37 (offset37 s) q ∈ near37 (move37 (offset37 s) p)
    rw [near37_move]
    exact move37_mem_translate.mpr near
  have shift : r - q' + offset37 t = offset37 s := by
    apply Prod.ext <;> simp [r,q',move37]
  apply Finset.mem_biUnion.mpr
  refine ⟨(p',q'),pq,Finset.mem_image.mpr ⟨r,rNear,?_⟩⟩
  change norm37 (norm37 s ∪ translate37 (r-q') (norm37 t)) = norm37 (s ∪ t)
  rw [show norm37 t = translate37 (offset37 t) t from rfl,
    translate37_comp,shift]
  change norm37 (translate37 (offset37 s) s ∪ translate37 (offset37 s) t) = norm37 (s ∪ t)
  rw [← translateUnion37,norm37_translate]

private def splitSizes37 (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun l => 1 ≤ l ∧ n ≤ 4*l+1 ∧ 2*l ≤ n

private def possibleAtSplit37 (n l : ℕ) : Finset Shape37 :=
  (fixed37 (l-1) ×ˢ fixed37 (n-l-1)).biUnion fun st => joins37 st.1 st.2

private theorem possibleAtSplitCard37 {n l : ℕ} (left : 1 ≤ l) (right : l < n) :
    (possibleAtSplit37 n l).card ≤ n^2 * ((fixed37 (l-1)).card * (fixed37 (n-l-1)).card) := by
  unfold possibleAtSplit37
  have bound (p : Shape37 × Shape37) (hp : p ∈ fixed37 (l-1) ×ˢ fixed37 (n-l-1)) :
      (joins37 p.1 p.2).card ≤ n^2 := by
    have h := cardJoins37 p.1 p.2
    have p1 := (fixed37_sound (Finset.mem_product.mp hp).1).1
    have p2 := (fixed37_sound (Finset.mem_product.mp hp).2).1
    have one : l-1+1 = l := by omega
    have two : n-l-1+1 = n-l := by omega
    rw [p1,p2,one,two] at h
    have sum : l + (n-l) = n := by omega
    have squares : l * l + (n-l)*(n-l) ≥ 2*l*(n-l) := by
      let r := n-l
      change 2*l*r ≤ l*l + r*r
      have h : 2*(l:ℤ)*(r:ℤ) ≤ (l:ℤ)*(l:ℤ) + (r:ℤ)*(r:ℤ) := by
        nlinarith only [sq_nonneg ((l:ℤ)-(r:ℤ))]
      exact_mod_cast h
    have bound' : l*(n-l)*4 ≤ n^2 := by
      calc
        _ ≤ (l+(n-l))^2 := by nlinarith only [squares]
        _ = _ := by rw [sum]
    exact h.trans bound'
  rw [Nat.mul_comm]
  simpa only [Finset.card_product] using cardBiUnionBound37 _ _ (n^2) bound

private theorem compositionCoverage37 {n : ℕ} (large : 2 ≤ n) :
    fixed37 (n-1) ⊆ (splitSizes37 n).biUnion (possibleAtSplit37 n) := by
  intro s member
  obtain ⟨card,⟨r,h⟩,normalized⟩ := fixed37_sound member
  have sCard : s.card = n := by omega
  obtain ⟨a,b,p,q,union,disjoint,ac,bc,adj,lo,hi⟩ :=
    balancedConnectedSplit37 h (by simpa [sCard] using large)
  let l := a.card
  have lPos : 1 ≤ l := Finset.card_pos.mpr ⟨p,ac.1⟩
  have bPos : 1 ≤ b.card := Finset.card_pos.mpr ⟨q,bc.1⟩
  have sum : l + b.card = n := by
    rw [← sCard,← union,Finset.card_union_of_disjoint disjoint]
  have bCard : b.card = n-l := by omega
  have lMem : l ∈ splitSizes37 n := by
    simp only [splitSizes37,Finset.mem_filter,Finset.mem_range]
    exact ⟨by omega,lPos,by simpa only [sCard,l] using lo,by simpa only [sCard,l] using hi⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨l,lMem,Finset.mem_biUnion.mpr ⟨(norm37 a,norm37 b),?_,?_⟩⟩
  · apply Finset.mem_product.mpr
    exact ⟨fixed37_complete ac (by omega),fixed37_complete bc (by omega)⟩
  · have existsJoin := normalizedJoinIncluded37 ac.1 bc.1 adj
    rwa [union,normalized] at existsJoin

theorem fixedBalancedCompositionBound37 {n : ℕ} (large : 5 ≤ n) :
    ∃ l : ℕ, 1 ≤ l ∧ n ≤ 4*l+1 ∧ 2*l ≤ n ∧
      (fixed37 (n-1)).card ≤ n^3 * ((fixed37 (l-1)).card * (fixed37 (n-l-1)).card) := by
  classical
  let weight (l : ℕ) := (fixed37 (l-1)).card * (fixed37 (n-l-1)).card
  have sizeNonempty : (splitSizes37 n).Nonempty := by
    refine ⟨n/2,?_⟩
    simp only [splitSizes37,Finset.mem_filter,Finset.mem_range]
    omega
  obtain ⟨l,lMem,maximum⟩ := (splitSizes37 n).exists_max_image weight sizeNonempty
  have lBounds := (Finset.mem_filter.mp lMem).2
  refine ⟨l,lBounds.1,lBounds.2.1,lBounds.2.2,?_⟩
  have count : (splitSizes37 n).card ≤ n := by
    simpa [splitSizes37] using Finset.card_le_card
      (Finset.filter_subset (fun l => 1 ≤ l ∧ n ≤ 4*l+1 ∧ 2*l ≤ n) (Finset.range n))
  calc
    _ ≤ ((splitSizes37 n).biUnion (possibleAtSplit37 n)).card :=
      Finset.card_le_card (compositionCoverage37 (by omega))
    _ ≤ (splitSizes37 n).card * (n^2 * weight l) := by
      refine cardBiUnionBound37 _ _ _ ?_
      intro j hj
      have inside := Finset.mem_filter.mp hj
      exact (possibleAtSplitCard37 inside.2.1 (Finset.mem_range.mp inside.1)).trans
        (Nat.mul_le_mul_left _ (maximum j hj))
    _ ≤ n * (n^2 * weight l) := Nat.mul_le_mul_right _ count
    _ = _ := by dsimp [weight]; ring

open Filter Topology

theorem intervalErrorTendsToZero37 : Tendsto error37 atTop (𝓝 0) := by
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have inverse : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp cast
  have logRatio : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp cast
  have combined := ((inverse.const_mul (Real.log 28)).add logRatio).const_mul (3 : ℝ)
  simp only [mul_zero, add_zero] at combined
  refine combined.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  change 3 * (Real.log 28 * (n : ℝ)⁻¹ + Real.log (n : ℝ) / n) = error37 n
  rw [error37, Real.log_mul (by norm_num : (28:ℝ) ≠ 0) pos.ne']
  ring

private theorem logSplitDominates37 {n l : ℕ} (nFive : 5 ≤ n)
    (lo : n ≤ 4*l+1) (hi : 2*l ≤ n) :
    Real.log (7*(l : ℝ)) + Real.log (7*((n : ℝ)-l)) ≥
      Real.log (n : ℝ) + Real.log (7*(n : ℝ)) := by
  have nPos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have lLower : (n : ℝ) / 5 ≤ l := by
    have h : n ≤ 5*l := by omega
    have h' : (n : ℝ) ≤ 5 * (l : ℝ) := by exact_mod_cast h
    linarith
  have half : 2*(l : ℝ) ≤ n := by exact_mod_cast hi
  have lPos : (0 : ℝ) < l := by linarith
  have remPos : (0 : ℝ) < (n : ℝ)-l := by linarith
  have product := mul_nonneg (sub_nonneg.mpr lLower) (show 0 ≤ (n : ℝ)-(l : ℝ)-(n : ℝ)/5 by linarith)
  rw [← Real.log_mul (by positivity : (n : ℝ) ≠ 0) (by positivity : (7*(n:ℝ)) ≠ 0),
    ← Real.log_mul (by positivity : (7*(l:ℝ)) ≠ 0) (by positivity : (7*((n : ℝ)-l)) ≠ 0)]
  apply Real.log_le_log (by positivity)
  nlinarith [sq_nonneg (n : ℝ)]

theorem intervalEnvelope37 (k : ℕ) (positiveK : 1 ≤ k) {B : ℝ}
    (base : ∀ m, k ≤ m → m ≤ 4*k → logRate37 m ≤ B)
    (split : ∀ n, 4*k < n → ∃ l : ℕ, n ≤ 4*l+1 ∧ 2*l ≤ n ∧
      Real.log (fixedN37 n) ≤ 3*Real.log (n:ℝ) +
        Real.log (fixedN37 l) + Real.log (fixedN37 (n-l))) :
    ∀ n, k ≤ n → Real.log (fixedN37 n) ≤
      (n : ℝ)*(B+error37 k) - 3*Real.log (7*(n : ℝ)) := by
  have kPos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      have nPos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      by_cases short : n ≤ 4*k
      · have baseBound := (div_le_iff₀ nPos).mp (base n hn short)
        have castLe : (k : ℝ) ≤ n := by exact_mod_cast hn
        have scaleLe : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast short
        have logCompare := Real.log_le_log (show 0 < 7*(n : ℝ) by positivity)
          (show 7*(n : ℝ) ≤ 28*(k : ℝ) by linarith)
        have logPos : 0 ≤ Real.log (28*(k : ℝ)) := by
          apply Real.log_nonneg
          have one : (1 : ℝ) ≤ k := by exact_mod_cast positiveK
          linarith
        have errorPos : 0 ≤ error37 k := by
          unfold error37
          positivity
        have errorEval : (k : ℝ) * error37 k = 3*Real.log (28*(k : ℝ)) := by
          unfold error37
          field_simp
        have mulCompare := mul_le_mul_of_nonneg_right castLe errorPos
        change Real.log (fixedN37 n) ≤ B * (n : ℝ) at baseBound
        nlinarith
      · have long : 4*k < n := Nat.lt_of_not_ge short
        obtain ⟨l, lo, hi, recurrence⟩ := split n long
        have left := ih l (by omega) (by omega)
        have right := ih (n-l) (by omega) (by omega)
        have rCast : ((n-l : ℕ) : ℝ) = (n : ℝ) - l := Nat.cast_sub (by omega)
        have logBound := logSplitDominates37 (by omega : 5 ≤ n) lo hi
        rw [rCast] at right
        nlinarith

private theorem rootFromLogLimit37 (a : ℕ → ℝ) (positive : ∀ n, 0 < a n) {L : ℝ}
    (lim : Tendsto (fun n : ℕ => Real.log (a n) / n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => a n ^ (n : ℝ)⁻¹) atTop (𝓝 (Real.exp L)) := by
  refine (Real.continuous_exp.continuousAt.tendsto.comp lim).congr ?_
  intro n
  simp only [Function.comp_apply, Real.rpow_def_of_pos (positive n), div_eq_mul_inv]

theorem rootLimitFromBoundedFibres37 (a c : ℕ → ℝ)
    (aPos : ∀ n, 0 < a n) (cPos : ∀ n, 0 < c n)
    {M L : ℝ} (MPos : 0 < M)
    (counts : ∀ n, a n / M ≤ c n ∧ c n ≤ a n)
    (asymptotic : Tendsto (fun n : ℕ => Real.log (a n) / n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => c n ^ (n : ℝ)⁻¹) atTop (𝓝 (Real.exp L)) := by
  apply rootFromLogLimit37 c cPos
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have inv := tendsto_inv_atTop_zero.comp cast
  have correction : Tendsto (fun n : ℕ => Real.log M / n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using inv.const_mul (Real.log M)
  have boundBelow : Tendsto (fun n : ℕ => Real.log (a n) / n - Real.log M / n) atTop (𝓝 L) := by
    simpa only [sub_zero] using asymptotic.sub correction
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' boundBelow asymptotic ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← sub_div, ← Real.log_div (aPos n).ne' MPos.ne']
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos (aPos n) MPos) (counts n).1) pos.le
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right (Real.log_le_log (cPos n) (counts n).2) pos.le

theorem exactIntervalsFromShapeInequalities37
    (positive : ∀ n, 0 < fixedN37 n)
    (super : ∀ m n, fixedN37 m * fixedN37 n ≤ fixedN37 (m+n))
    (split : ∀ n, 5 ≤ n → ∃ l : ℕ, n ≤ 4*l+1 ∧ 2*l ≤ n ∧
      Real.log (fixedN37 n) ≤ 3*Real.log (n:ℝ) +
        Real.log (fixedN37 l) + Real.log (fixedN37 (n-l)))
    (rotations : ∀ n, fixedN37 n / 4 ≤ orbitN37 spins37 n ∧ orbitN37 spins37 n ≤ fixedN37 n)
    (dihedral : ∀ n, fixedN37 n / 8 ≤ orbitN37 full37 n ∧ orbitN37 full37 n ≤ fixedN37 n) :
    wishpool_target_prop := by
  have maximum {k : ℕ} (hk : 1 ≤ k) : ∃ i, k ≤ i ∧ i ≤ 4*k ∧
      ∀ m, k ≤ m → m ≤ 4*k → logRate37 m ≤ logRate37 i := by
    let candidates := Finset.Icc k (4*k)
    have nonempty : candidates.Nonempty := ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨i, hi, largest⟩ := candidates.exists_max_image logRate37 nonempty
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hi
    exact ⟨i, lo, hi, fun m low high => largest m (Finset.mem_Icc.mpr ⟨low, high⟩)⟩
  let negLog (n : ℕ) := -Real.log (fixedN37 n)
  have subadditive : Subadditive negLog := by
    intro m n
    have b := Real.log_le_log (mul_pos (positive m) (positive n)) (super m n)
    rw [Real.log_mul (positive m).ne' (positive n).ne'] at b
    unfold negLog
    linarith
  have envelope {k : ℕ} (hk : 1 ≤ k) {i : ℕ}
      (upper : ∀ m, k ≤ m → m ≤ 4*k → logRate37 m ≤ logRate37 i) :
      ∀ n, k ≤ n → logRate37 n ≤ logRate37 i + error37 k := by
    intro n hn
    have nPos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    apply (div_le_iff₀ nPos).2
    have estimate := intervalEnvelope37 k hk upper (fun m hm => split m (by omega)) n hn
    have logGe : 0 ≤ Real.log (7*(n : ℝ)) := by
      apply Real.log_nonneg
      have one : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    nlinarith
  obtain ⟨iOne, _, _, biggestOne⟩ := maximum (by decide : 1 ≤ 1)
  have bounded : BddBelow (Set.range (fun n : ℕ => negLog n / n)) := by
    refine ⟨min 0 (-(logRate37 iOne + error37 1)), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · subst n
      simp
    · have h := envelope (by decide : 1 ≤ 1) biggestOne n (by omega)
      simp only [negLog, neg_div]
      exact (min_le_right _ _).trans (neg_le_neg h)
  let L := -subadditive.lim
  have logs : Tendsto logRate37 atTop (𝓝 L) := by
    have := (subadditive.tendsto_lim bounded).neg
    convert this using 1
    funext n
    simp only [negLog, logRate37, neg_div, neg_neg]
  have orbitPos (code : Shape37 → Finset Shape37) {M : ℝ} (MPos : 0 < M)
      (count : ∀ n, fixedN37 n / M ≤ orbitN37 code n ∧ orbitN37 code n ≤ fixedN37 n) :
      ∀ n, 0 < orbitN37 code n := fun n => (div_pos (positive n) MPos).trans_le (count n).1
  refine ⟨intervalErrorTendsToZero37, L, rootFromLogLimit37 _ positive logs,
    rootLimitFromBoundedFibres37 _ _ positive (orbitPos _ (by norm_num) rotations) (by norm_num) rotations logs,
    rootLimitFromBoundedFibres37 _ _ positive (orbitPos _ (by norm_num) dihedral) (by norm_num) dihedral logs, ?_⟩
  intro k hk
  obtain ⟨i, lo, hi, largest⟩ := maximum hk
  refine ⟨i, lo, hi, largest, ?_, ?_⟩
  · have bound := subadditive.lim_le_div bounded (n := i) (by omega)
    simpa only [negLog, neg_div, neg_neg, logRate37, L] using neg_le_neg bound
  · apply le_of_tendsto logs
    filter_upwards [eventually_ge_atTop k] with n hn
    exact envelope hk largest n hn

private theorem normalizedFirst37 (s : Shape37) (nonempty : s.Nonempty) :
    low37 Prod.fst (norm37 s) = 0 := by
  classical
  have hn : (norm37 s).Nonempty := nonempty.image (move37 (offset37 s))
  rw [low37, dite_eq_left hn]
  refine (Finset.min'_eq_iff _ _ _).2 ⟨?_, ?_⟩
  · obtain ⟨p, hp, hpLow⟩ := Finset.mem_image.mp ((s.image Prod.fst).min'_mem (nonempty.image Prod.fst))
    have : (move37 (offset37 s) p).1 = 0 := by
      change p.1 - low37 Prod.fst s = 0
      rw [low37, dite_eq_left nonempty, hpLow, sub_self]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ hp, this⟩
  · intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    change 0 ≤ p.1 - low37 Prod.fst s
    rw [low37, dite_eq_left nonempty, sub_nonneg]
    exact (s.image Prod.fst).min'_le _ (Finset.mem_image_of_mem _ hp)

private theorem normalizedSecond37 (s : Shape37) (nonempty : s.Nonempty) :
    low37 Prod.snd (norm37 s) = 0 := by
  classical
  have hn : (norm37 s).Nonempty := nonempty.image (move37 (offset37 s))
  rw [low37, dite_eq_left hn]
  refine (Finset.min'_eq_iff _ _ _).2 ⟨?_, ?_⟩
  · obtain ⟨p, hp, hpLow⟩ := Finset.mem_image.mp ((s.image Prod.snd).min'_mem (nonempty.image Prod.snd))
    have : (move37 (offset37 s) p).2 = 0 := by
      change p.2 - low37 Prod.snd s = 0
      rw [low37, dite_eq_left nonempty, hpLow, sub_self]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ hp, this⟩
  · intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    change 0 ≤ p.2 - low37 Prod.snd s
    rw [low37, dite_eq_left nonempty, sub_nonneg]
    exact (s.image Prod.snd).min'_le _ (Finset.mem_image_of_mem _ hp)

private theorem normalizeIdempotent37 (s : Shape37) : norm37 (norm37 s) = norm37 s := by
  classical
  by_cases nonempty : s.Nonempty
  · have zero : offset37 (norm37 s) = (0,0) := by
      simp [offset37, normalizedFirst37 s nonempty, normalizedSecond37 s nonempty]
    rw [show norm37 (norm37 s) = translate37 (offset37 (norm37 s)) (norm37 s) from rfl, zero]
    change (norm37 s).image (move37 (0,0)) = norm37 s
    have identity : move37 (0,0) = id := by funext p; simp [move37]
    simp [identity]
  · have empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    subst s
    simp [norm37, translate37]

theorem fixedNormalized37 (k : ℕ) {s : Shape37} (member : s ∈ fixed37 k) : norm37 s = s := by
  cases k with
  | zero =>
      have eq : s = {(0,0)} := Finset.mem_singleton.mp member
      subst s
      decide
  | succ k =>
      obtain ⟨_, _, added⟩ := Finset.mem_biUnion.mp member
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp added
      exact normalizeIdempotent37 v

private theorem imageFibresBound37 {α : Type} [DecidableEq α] (s : Finset α) (f : α → Finset α)
    (inside : ∀ x ∈ s, x ∈ f x) (cardBound : ∀ x ∈ s, (f x).card ≤ M) :
    s.card ≤ M * (s.image f).card := by
  classical
  have partition : s.card = ∑ t ∈ s.image f, (s.filter (fun x => f x = t)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x h => Finset.mem_image_of_mem f h)
  rw [partition, Nat.mul_comm]
  simpa using Finset.sum_le_sum (s := s.image f) (g := fun _ => M) (fun t h => by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    refine (Finset.card_le_card ?_).trans (cardBound x hx)
    intro y hy
    obtain ⟨hsy,eq⟩ := Finset.mem_filter.mp hy
    exact eq ▸ inside y hsy)

private theorem cardSpinsLe37 (s : Shape37) : (spins37 s).card ≤ 4 := by
  unfold spins37
  calc
    _ ≤ ({norm37 (R37 s),norm37 (R37 (R37 s)),norm37 (R37 (R37 (R37 s)))} : Finset Shape37).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ (({norm37 (R37 (R37 s)),norm37 (R37 (R37 (R37 s)))} : Finset Shape37).card + 1) + 1 :=
      Nat.add_le_add_right (Finset.card_insert_le _ _) _
    _ ≤ 4 := by
      have h := Finset.card_insert_le (s := ({norm37 (R37 (R37 (R37 s)))} : Finset Shape37))
        (a := norm37 (R37 (R37 s)))
      rw [Finset.card_singleton] at h
      omega

theorem orbitComparison37 (n : ℕ) :
    (fixedN37 n / 4 ≤ orbitN37 spins37 n ∧ orbitN37 spins37 n ≤ fixedN37 n) ∧
    (fixedN37 n / 8 ≤ orbitN37 full37 n ∧ orbitN37 full37 n ≤ fixedN37 n) := by
  have member (s : Shape37) (h : s ∈ fixed37 (n-1)) : s ∈ spins37 s := by
    unfold spins37
    rw [fixedNormalized37 _ h]
    simp
  have spins := imageFibresBound37 (fixed37 (n-1)) spins37 member (fun s _ => cardSpinsLe37 s)
  have full := imageFibresBound37 (fixed37 (n-1)) full37
    (fun s hs => Finset.mem_union_left _ (member s hs)) (fun s _ =>
      (Finset.card_union_le _ _).trans (Nat.add_le_add (cardSpinsLe37 s) (cardSpinsLe37 (F37 s))))
  unfold fixedN37 orbitN37
  constructor
  · refine ⟨(div_le_iff₀ (by norm_num)).2 ?_, by exact_mod_cast Finset.card_image_le⟩
    rw [mul_comm]
    exact_mod_cast spins
  · refine ⟨(div_le_iff₀ (by norm_num)).2 ?_, by exact_mod_cast Finset.card_image_le⟩
    rw [mul_comm]
    exact_mod_cast full

theorem fixedNonemptyPositive37 (n : ℕ) : 0 < fixedN37 n := by
  have h : ∀ k : ℕ, ∃ s ∈ fixed37 k, s.Nonempty := by
    intro k
    induction k with
    | zero =>
        exact ⟨{(0,0)}, Finset.mem_singleton.mpr rfl, Finset.singleton_nonempty _⟩
    | succ k ih =>
        obtain ⟨s, sMem, sNonempty⟩ := ih
        let xmax := (s.image Prod.fst).max' (sNonempty.image Prod.fst)
        have maxMem : xmax ∈ s.image Prod.fst := Finset.max'_mem _ _
        obtain ⟨p, pMem, pMax⟩ := Finset.mem_image.mp maxMem
        let q : Cell37 := (p.1+1,p.2)
        have notMember : q ∉ s := by
          intro member
          have le : q.1 ≤ xmax := Finset.le_max' _ _ (Finset.mem_image_of_mem _ member)
          change p.1+1 ≤ xmax at le
          omega
        have near : q ∈ near37 p := by simp [q, near37]
        have step : insert q s ∈ step37 s := by
          refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨?_,notMember⟩,rfl⟩
          exact Finset.mem_biUnion.mpr ⟨p,pMem,near⟩
        have result : norm37 (insert q s) ∈ fixed37 (k+1) :=
          Finset.mem_biUnion.mpr ⟨s,sMem,Finset.mem_image_of_mem _ step⟩
        exact ⟨_, result, (Finset.insert_nonempty q s).image _⟩
  obtain ⟨s, hs, _⟩ := h (n-1)
  unfold fixedN37
  exact_mod_cast Finset.card_pos.mpr ⟨s,hs⟩

theorem exactIntervalsFromBalancedSplitAndConcatenation37
    (super : ∀ m n, fixedN37 m * fixedN37 n ≤ fixedN37 (m+n))
    (split : ∀ n, 5 ≤ n → ∃ l : ℕ, n ≤ 4*l+1 ∧ 2*l ≤ n ∧
      Real.log (fixedN37 n) ≤ 3*Real.log (n:ℝ) +
        Real.log (fixedN37 l) + Real.log (fixedN37 (n-l))) :
    wishpool_target_prop :=
  exactIntervalsFromShapeInequalities37 fixedNonemptyPositive37 super split
    (fun n => (orbitComparison37 n).1) (fun n => (orbitComparison37 n).2)

private theorem fixedN37_super (m n : ℕ) : fixedN37 m * fixedN37 n ≤ fixedN37 (m+n) := by
  have zero : fixedN37 0 = 1 := by norm_num [fixedN37, fixed37]
  by_cases hm : m = 0
  · subst m
    simp [zero]
  by_cases hn : n = 0
  · subst n
    simp [zero]
  have lower := fixedConcatenationBound37 (m-1) (n-1)
  have i : m-1+(n-1)+1 = m+n-1 := by omega
  rw [i] at lower
  unfold fixedN37
  exact_mod_cast lower

theorem wishpool_solution : wishpool_target_prop := by
  refine exactIntervalsFromBalancedSplitAndConcatenation37 fixedN37_super ?_
  intro n large
  obtain ⟨l,lPos,lo,hi,bound⟩ := fixedBalancedCompositionBound37 large
  refine ⟨l,lo,hi,?_⟩
  have boundR : fixedN37 n ≤ (n:ℝ)^3 * (fixedN37 l * fixedN37 (n-l)) := by
    unfold fixedN37
    exact_mod_cast bound
  have castPos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have positive := Real.log_le_log (fixedNonemptyPositive37 n) boundR
  rw [Real.log_mul (pow_pos castPos _).ne'
    (mul_pos (fixedNonemptyPositive37 l) (fixedNonemptyPositive37 (n-l))).ne',
    Real.log_pow, Real.log_mul (fixedNonemptyPositive37 l).ne'
      (fixedNonemptyPositive37 (n-l)).ne'] at positive
  norm_num at positive
  linarith
