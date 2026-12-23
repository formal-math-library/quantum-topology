import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Ranks of the linking matrices of the smallest closed braids

The linking matrix of the closure of a braid word is an integer matrix.  When it is invertible
over the integers, its rank over the rational numbers is the number of components.  This
holds for the unknots with framings `1` and `-1`, the closures of `σ₁` and `σ₁⁻¹` on two
strands, and for the Hopf link with framings `0`, the closure of `σ₁ σ₁`.
-/

namespace ReshetikhinTuraev

/-- If the linking matrix of the closure of a braid word is invertible over the integers, its
rank over the rational numbers is the number of components. -/
theorem rank_linkingMatrix_of_isUnit {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (h : IsUnit (linkingMatrix w)) :
    ((linkingMatrix w).map (Int.cast : ℤ → ℚ)).rank = Fintype.card (Component w) :=
  Matrix.rank_of_isUnit _ (h.map (Int.castRingHom ℚ).mapMatrix)

/-- The linking matrix `(1)` of the unknot with framing `1` is invertible. -/
theorem isUnit_linkingMatrix_pos_kink :
    IsUnit (linkingMatrix ([(0, true)] : List (Fin (2 - 1) × Bool))) :=
  IsUnit.of_mul_eq_one _ (by decide : _ * linkingMatrix _ = 1)

/-- The linking matrix `(-1)` of the unknot with framing `-1` is invertible. -/
theorem isUnit_linkingMatrix_neg_kink :
    IsUnit (linkingMatrix ([(0, false)] : List (Fin (2 - 1) × Bool))) :=
  IsUnit.of_mul_eq_one _ (by decide : _ * linkingMatrix _ = 1)

/-- The linking matrix of the Hopf link with framings `0`, with `0` on the diagonal and `1`
off it, is invertible. -/
theorem isUnit_linkingMatrix_hopf :
    IsUnit (linkingMatrix ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))) :=
  IsUnit.of_mul_eq_one _ (by decide : _ * linkingMatrix _ = 1)

/-- The closure of the trivial braid on two strands has two components. -/
theorem card_component_nil_two :
    Fintype.card (Component ([] : List (Fin (2 - 1) × Bool))) = 2 := by
  decide

end ReshetikhinTuraev
