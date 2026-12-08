import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique

/-- A blow-up has nonempty independent fibers and exactly the complete bipartite
edge sets prescribed by its simple base graph. -/
def LPR54.IsBlowUp {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ q : V → W, Function.Surjective q ∧ ∀ u v, G.Adj u v ↔ H.Adj (q u) (q v)

/-- With labels 0 through 3i−2, the cyclic difference condition is equivalent
to the ordinary absolute difference lying between i and 2i−1. -/
def LPR54.andrasfaiEdge (i u v : ℕ) : Prop :=
  (i ≤ u - v ∧ u - v < 2 * i) ∨ (i ≤ v - u ∧ v - u < 2 * i)

/-- The Andrásfai graph Γᵢ of §1.1 for i ≥ 1. -/
def LPR54.andrasfai (i : ℕ) : SimpleGraph (Fin (3 * i - 1)) where
  Adj u v := andrasfaiEdge i u.val v.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by
    intro v
    simp only [andrasfaiEdge, Nat.sub_self]
    omega⟩

/-- For ν = 1 skip inner label 2i−1. For μ = 1 omit the last outer label y. -/
abbrev LPR54.VegaVertex (i mu nu : ℕ) := Fin (3 * i - 1 - nu) ⊕ Fin (8 - mu)

def LPR54.innerLabel (i nu t : ℕ) : ℕ :=
  if nu = 1 ∧ 2 * i - 1 ≤ t then t + 1 else t

/-- The outer labels 0,…,7 stand for a,v,c,u,b,w,x,y in that order. -/
def LPR54.outerForward (u v : ℕ) : Prop :=
  (u < 6 ∧ v < 6 ∧ v = (u + 1) % 6) ∨
  (u = 6 ∧ (v = 7 ∨ v = 0 ∨ v = 2 ∨ v = 4)) ∨
  (u = 7 ∧ (v = 1 ∨ v = 3 ∨ v = 5))

/-- The red, green and blue classes attach to {a,u}, {b,v} and {c,w}. -/
def LPR54.attachment (i inner outer : ℕ) : Prop :=
  (inner < i ∧ (outer = 0 ∨ outer = 3)) ∨
  (i ≤ inner ∧ inner < 2 * i ∧ (outer = 4 ∨ outer = 1)) ∨
  (2 * i ≤ inner ∧ (outer = 2 ∨ outer = 5))

/-- The Vega graph Υᵢ^{μν} of §4 for i ≥ 2 and μ,ν ∈ {0,1}. -/
def LPR54.vega (i mu nu : ℕ) : SimpleGraph (VegaVertex i mu nu) where
  Adj u v :=
    match u, v with
    | .inl t, .inl s => andrasfaiEdge i (innerLabel i nu t.val) (innerLabel i nu s.val)
    | .inl t, .inr a | .inr a, .inl t => attachment i (innerLabel i nu t.val) a.val
    | .inr a, .inr b => outerForward a.val b.val ∨ outerForward b.val a.val
  symm := ⟨by
    intro u v h
    cases u <;> cases v
    · exact Or.symm h
    · exact h
    · exact h
    · exact Or.symm h⟩
  loopless := ⟨by
    rintro (t | a)
    · change ¬ andrasfaiEdge i (innerLabel i nu t.val) (innerLabel i nu t.val)
      simp only [andrasfaiEdge, Nat.sub_self]
      omega
    · change ¬ (outerForward a.val a.val ∨ outerForward a.val a.val)
      unfold outerForward
      omega⟩

/-- Łuczak–Polcyn–Reiher, arXiv:2406.10745v1, §5.1, Question 5.4. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Maximal (fun H : SimpleGraph (Fin n) => H.CliqueFree 3) G →
    3 * G.minDegree ≥ n →
    (∃ v, 3 * G.degree v > n) →
    (∃ i : ℕ, 1 ≤ i ∧ LPR54.IsBlowUp G (LPR54.andrasfai i)) ∨
      (∃ i mu nu : ℕ, 2 ≤ i ∧ mu ≤ 1 ∧ nu ≤ 1 ∧ LPR54.IsBlowUp G (LPR54.vega i mu nu))
