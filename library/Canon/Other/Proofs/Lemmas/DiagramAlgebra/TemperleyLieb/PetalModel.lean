import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StrandCrossing

/-!
# Rows of petals in an algebra with a shift

A row starts with the `j` strands of a handle, followed by two bundles of `a m` strands for the
petal over each hole `m`. A petal model assigns a vector to the elements from no strands to such
a row so that a cup or cap slides over a hole. Carrying the handle along a loop round a hole adds
`j` strands to that petal.

## Main definitions

* `Canon.StrandShift.PetalModel`: vectors for rows of petals;
* `Canon.StrandShift.HandleLetter`, `Canon.StrandShift.letterMove`: the moves of the handle.
-/

noncomputable section

namespace Canon.StrandShift

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)

/-- The number of points of the petals before petal `i`, `2 * a m` for the petal `m`. -/
def rowOffset {g : ℕ} (a : Fin g → ℕ) (i : ℕ) : ℕ :=
  ∑ m ∈ Finset.univ.filter fun m : Fin g => (m : ℕ) < i, 2 * a m

/-- Vectors for rows of petals in which generators slide over the holes. -/
structure PetalModel (j g : ℕ) (V : Type*) [AddCommGroup V] [Module K V] where
  /-- The vector of an element from no strands to the row with the given petals. -/
  v : (Fin g → ℕ) → R →ₗ[K] V
  /-- A cup on a left bundle slides over the hole to a cap on the right one. -/
  slideLeft : ∀ (a : Fin g → ℕ) (i : Fin g) (c k : ℕ) (x : R), a i = c + 2 → k ≤ c →
    S.IsHom 0 (j + rowOffset a g - 2) x →
      v a (S.sh (j + rowOffset a i + k) S.cup * x) =
        v (Function.update a i c) (S.sh (j + rowOffset a i + c + (c - k)) S.cap * x)
  /-- A cup on a right bundle slides over the hole to a cap on the left one. -/
  slideRight : ∀ (a : Fin g → ℕ) (i : Fin g) (c k : ℕ) (x : R), a i = c + 2 → k ≤ c →
    S.IsHom 0 (j + rowOffset a g - 2) x →
      v a (S.sh (j + rowOffset a i + (c + 2) + k) S.cup * x) =
        v (Function.update a i c) (S.sh (j + rowOffset a i + (c - k)) S.cap * x)

/-- The letters along which the handle is carried. -/
inductive HandleLetter (g : ℕ)
  /-- Round hole `i` on the upper sheet, one way or the other. -/
  | upper (i : Fin g) (pos : Bool)
  /-- Round the bundles up to bundle `t`, one way or the other. -/
  | lower (t : Fin (2 * g)) (pos : Bool)

/-- The end of bundle `t` of the row, the handle not counted. -/
def bundleEnd {g : ℕ} (a : Fin g → ℕ) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, if h : s / 2 < g then a ⟨s / 2, h⟩ else 0

/-- The colours after carrying the handle along a letter. -/
def HandleLetter.colours {g : ℕ} (j : ℕ) : HandleLetter g → (Fin g → ℕ) → Fin g → ℕ
  | .upper i _, a => Function.update a i (a i + j)
  | .lower _ _, a => a

/-- Carrying a block of `j` strands at the start of the row along a letter. -/
def letterMove {g : ℕ} (A : Kˣ) (j : ℕ) (a : Fin g → ℕ) : HandleLetter g → R
  | .upper i true => S.blockBack A⁻¹ 0 j (rowOffset a i + 2 * a i + 2 * j) *
      S.sh (rowOffset a i + j + 2 * a i) (S.arcCup j) * S.blockOver A 0 j (rowOffset a i)
  | .upper i false => S.blockBack A⁻¹ 0 j (rowOffset a i) *
      S.sh (rowOffset a i) (S.arcCup j) * S.blockOver A 0 j (rowOffset a i + 2 * a i)
  | .lower t true => S.blockBack A 0 j (bundleEnd a (t + 1)) *
      S.blockOver A 0 j (bundleEnd a (t + 1))
  | .lower t false => S.blockBack A⁻¹ 0 j (bundleEnd a (t + 1)) *
      S.blockOver A⁻¹ 0 j (bundleEnd a (t + 1))

end Canon.StrandShift

end
