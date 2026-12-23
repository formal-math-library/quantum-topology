import Canon.NumberTheory.ModularForms.ModularCurve.Isogeny
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open MvPolynomial

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.ModularCurve.Isogeny

/-- The Weierstrass cubic `F = y²z - x³ + xz²` (`X 0 = x`, `X 1 = y`, `X 2 = z`). -/
def cubicEq : MvPolynomial (Fin 3) ℚ :=
  X 1 ^ 2 * X 2 - X 0 ^ 3 + X 0 * X 2 ^ 2

/-- `F` is homogeneous of degree `3`. -/
theorem cubicEq_isHomogeneous : cubicEq.IsHomogeneous 3 := by
  unfold cubicEq
  refine ((((isHomogeneous_X ℚ 1).pow 2).mul (isHomogeneous_X ℚ 2)).sub
    ((isHomogeneous_X ℚ 0).pow 3)).add ((isHomogeneous_X ℚ 0).mul ((isHomogeneous_X ℚ 2).pow 2))

/-- The homogeneous coordinate ring `ℚ[x, y, z] / (F)`. -/
abbrev cubicRing := MvPolynomial (Fin 3) ℚ ⧸ Ideal.span {cubicEq}

/-- The grading of `ℚ[x, y, z] / (F)` induced by total degree. -/
def cubicGrading (n : ℕ) : Submodule ℚ cubicRing :=
  (homogeneousSubmodule (Fin 3) ℚ n).map (Ideal.Quotient.mkₐ ℚ _).toLinearMap

end NT.Witnesses.NumberTheory.ModularForms.ModularCurve.Isogeny
