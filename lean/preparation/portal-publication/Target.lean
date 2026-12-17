import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

abbrev Cell37 := ℤ × ℤ
abbrev Shape37 := Finset Cell37

def near37 (p : Cell37) : Shape37 :=
  {(p.1+1,p.2), (p.1-1,p.2), (p.1,p.2+1), (p.1,p.2-1)}

def step37 (S : Shape37) : Finset Shape37 :=
  ((S.biUnion near37).filter (fun y => y ∉ S)).image (fun y => insert y S)

def move37 (d p : Cell37) : Cell37 := (p.1 + d.1, p.2 + d.2)

def translate37 (d : Cell37) (s : Shape37) := s.image (move37 d)

def low37 (f : Cell37 → ℤ) (s : Shape37) : ℤ :=
  if h : s.Nonempty then (s.image f).min' (h.image f) else 0

def offset37 (s : Shape37) : Cell37 := (-low37 Prod.fst s, -low37 Prod.snd s)

def norm37 (s : Shape37) := translate37 (offset37 s) s

def fixed37 : ℕ → Finset Shape37
  | 0 => {{(0,0)}}
  | k+1 => (fixed37 k).biUnion (fun s => (step37 s).image norm37)

def turn37 (p : Cell37) : Cell37 := (-p.2,p.1)
def reflect37 (p : Cell37) : Cell37 := (-p.1,p.2)
def R37 (s : Shape37) := s.image turn37
def F37 (s : Shape37) := s.image reflect37

def spins37 (s : Shape37) : Finset Shape37 :=
  {norm37 s,norm37 (R37 s),norm37 (R37 (R37 s)),norm37 (R37 (R37 (R37 s)))}

def full37 (s : Shape37) : Finset Shape37 := spins37 s ∪ spins37 (F37 s)

noncomputable def fixedN37 (n : ℕ) : ℝ := ((fixed37 (n-1)).card : ℝ)

noncomputable def orbitN37 (code : Shape37 → Finset Shape37) (n : ℕ) : ℝ :=
  (((fixed37 (n-1)).image code).card : ℝ)

noncomputable def logRate37 (n : ℕ) : ℝ := Real.log (fixedN37 n) / n

noncomputable def error37 (k : ℕ) : ℝ := 3 * Real.log (28 * (k : ℝ)) / (k : ℝ)

open Filter Topology

def wishpool_target_prop : Prop :=
  Tendsto error37 atTop (𝓝 0) ∧
  ∃ L : ℝ,
    Tendsto (fun n : ℕ => fixedN37 n ^ (n : ℝ)⁻¹) atTop (𝓝 (Real.exp L)) ∧
    Tendsto (fun n : ℕ => orbitN37 spins37 n ^ (n : ℝ)⁻¹) atTop (𝓝 (Real.exp L)) ∧
    Tendsto (fun n : ℕ => orbitN37 full37 n ^ (n : ℝ)⁻¹) atTop (𝓝 (Real.exp L)) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ i, k ≤ i ∧ i ≤ 4*k ∧
      (∀ m, k ≤ m → m ≤ 4*k → logRate37 m ≤ logRate37 i) ∧
      logRate37 i ≤ L ∧ L ≤ logRate37 i + error37 k