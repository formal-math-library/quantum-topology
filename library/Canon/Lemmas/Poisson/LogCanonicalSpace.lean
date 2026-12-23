import Canon.Lemmas.Poisson.CommutingDerivations
import Canon.Lemmas.Poisson.PlaneBracket
import Canon.Lemmas.Poisson.RationalPlane
import Canon.Lemmas.RingTheory.Derivation.FractionRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Log-canonical brackets on rational functions in two and three variables

The field `ℂ(X₀, X₁, X₂)` carries the Poisson bracket `{f, g} = X₀ X₁ (∂₀f ∂₁g − ∂₁f ∂₀g)`, for
which `{X₀, X₁} = X₀ X₁` and `X₂` is central.  It is computed on the element `(X₀ + 1) / X₂`,
whose bracket with `X₁` is not a constant multiple of the product.  On a field, the bracket with
a quotient of two elements is computed from that with the dividend.

## Main definitions

* `RationalSpace.coord`: the three coordinates.
* `RationalSpace.poisson`: the Poisson bracket.
-/

noncomputable section

open MvPolynomial

namespace PoissonAlgebra

variable {k F : Type*} [CommRing k] [Field F] [Algebra k F] (P : PoissonAlgebra k F)

/-- The bracket with `1` vanishes. -/
theorem bracket_one_eq_zero (a : F) : P.bracket a 1 = 0 := by
  have h := P.leibniz a 1 1
  simpa using h

/-- The bracket of a quotient: if `{c, b} = 0` then `{c / a, b} = -(c / a ^ 2) {a, b}`. -/
theorem bracket_div_left {a b c : F} (ha : a ≠ 0) (hc : P.bracket c b = 0) :
    P.bracket (c / a) b = -(c / a ^ 2) * P.bracket a b := by
  have h := PoissonPlane.bracket_mul_left P (c / a) a b
  rw [div_mul_cancel₀ _ ha, hc] at h
  field_simp at h ⊢
  linear_combination -h

end PoissonAlgebra

namespace RationalSpace

/-- The field `ℂ(X₀, X₁, X₂)`. -/
abbrev FunctionField : Type :=
  FractionRing (MvPolynomial (Fin 3) ℂ)

/-- The coordinates of the space, as rational functions. -/
def coord : Fin 3 → FunctionField :=
  fun i => algebraMap (MvPolynomial (Fin 3) ℂ) FunctionField (X i)

/-- The partial derivatives of polynomials commute. -/
theorem pderiv_comm (i j : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p n hp =>
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, hp, Pi.single_apply]
    split_ifs <;> simp <;> ring

/-- The partial derivative of rational functions in the direction of a coordinate. -/
def pd (i : Fin 3) : Derivation ℂ FunctionField FunctionField :=
  Derivation.fractionRing FunctionField (pderiv i)

/-- The partial derivatives of the coordinates. -/
theorem pd_coord (i j : Fin 3) : pd i (coord j) = if i = j then 1 else 0 := by
  rw [pd, coord, Derivation.fractionRing_algebraMap, pderiv_X, Pi.single_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- The bracket `{f, g} = X₀ X₁ (∂₀f ∂₁g − ∂₁f ∂₀g)` on `ℂ(X₀, X₁, X₂)`. -/
def poisson : PoissonAlgebra ℂ FunctionField :=
  PoissonAlgebra.ofCommutingDerivations (pd 0) (pd 1)
    (Derivation.fractionRing_comm FunctionField _ _ (pderiv_comm 0 1)) (coord 0 * coord 1)

/-- The brackets of the coordinates. -/
theorem poisson_bracket_coord (i j : Fin 3) :
    poisson.bracket (coord i) (coord j) =
      (!![0, 1, 0; -1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) i j • (coord i * coord j) := by
  change coord 0 * coord 1 * (pd 0 (coord i) * pd 1 (coord j) -
    pd 1 (coord i) * pd 0 (coord j)) = _
  fin_cases i <;> fin_cases j <;> simp [pd_coord, Algebra.smul_def]
  all_goals ring

/-- The coordinates are not zero. -/
theorem coord_ne_zero (i : Fin 3) : coord i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 3) ℂ) FunctionField)).2
    (MvPolynomial.X_ne_zero i)

/-- The bracket of `X₁` and `(X₀ + 1) / X₂` is no constant multiple of their product. -/
theorem bracket_exchange_ne (c : ℂ) :
    poisson.bracket (coord 1) ((coord 0 + 1) / coord 2) ≠
      c • (coord 1 * ((coord 0 + 1) / coord 2)) := by
  intro h
  have h2 := coord_ne_zero 2
  have hP := poisson.leibniz (coord 1) ((coord 0 + 1) / coord 2) (coord 2)
  rw [div_mul_cancel₀ _ h2, map_add, PoissonAlgebra.bracket_one_eq_zero, h,
    poisson_bracket_coord 1 0, poisson_bracket_coord 1 2] at hP
  simp [Algebra.smul_def] at hP
  field_simp at hP
  have h1 := coord_ne_zero 1
  have hpoly : algebraMap (MvPolynomial (Fin 3) ℂ) FunctionField (-(X 1 * X 0)) =
      algebraMap (MvPolynomial (Fin 3) ℂ) FunctionField (C c * (X 1 * (X 0 + 1))) := by
    have hc : algebraMap (MvPolynomial (Fin 3) ℂ) FunctionField (C c) =
        algebraMap ℂ FunctionField c :=
      (IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 3) ℂ) FunctionField c).symm
    simp only [map_mul, map_neg, map_add, map_one, hc]
    show -(coord 1 * coord 0) = algebraMap ℂ FunctionField c * (coord 1 * (coord 0 + 1))
    
    linear_combination hP
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 3) ℂ) FunctionField hpoly
  have hz := congrArg (MvPolynomial.eval ![0, 1, 1]) hinj
  have ho := congrArg (MvPolynomial.eval ![1, 1, 1]) hinj
  simp at hz ho
  rw [← hz, zero_mul] at ho
  exact neg_ne_zero.2 one_ne_zero ho

end RationalSpace

namespace RationalPlane

/-- The brackets of the coordinates of the plane, with complex coefficients. -/
theorem poisson_bracket_coord_smul (i j : Fin 2) :
    (poisson ℂ).bracket (coord ℂ i) (coord ℂ j) =
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j • (coord ℂ i * coord ℂ j) := by
  rw [poisson_bracket_coord]
  fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def]

/-- The coordinates of the plane are not zero. -/
theorem coord_ne_zero (i : Fin 2) : coord ℂ i ≠ 0 :=
  (algebraicIndependent_coord ℂ).ne_zero i

/-- The element `X₁ ^ b + 1` of the plane is not zero. -/
theorem coord_pow_add_one_ne_zero (b : ℕ) : coord ℂ 1 ^ b + 1 ≠ 0 := by
  intro h
  have hp := (algebraicIndependent_coord ℂ)
    (a₁ := (X 1 ^ b + 1 : MvPolynomial (Fin 2) ℂ)) (a₂ := 0) (by simpa using h)
  have := congrArg (MvPolynomial.eval fun _ => (1 : ℂ)) hp
  simp at this

/-- The bracket of `X₀` and `X₀ + X₁` is no constant multiple of their product. -/
theorem bracket_coord_add_ne (c : ℂ) :
    (poisson ℂ).bracket (coord ℂ 0) (coord ℂ 0 + coord ℂ 1) ≠
      c • (coord ℂ 0 * (coord ℂ 0 + coord ℂ 1)) := by
  intro h
  rw [map_add, poisson_bracket_coord_smul, poisson_bracket_coord_smul] at h
  simp [Algebra.smul_def] at h
  have hp := (algebraicIndependent_coord ℂ) (a₁ := (X 0 * X 1 : MvPolynomial (Fin 2) ℂ))
    (a₂ := C c * (X 0 * (X 0 + X 1))) (by simpa using h)
  have h1 := congrArg (MvPolynomial.eval ![1, 0]) hp
  have h2 := congrArg (MvPolynomial.eval ![1, 1]) hp
  simp at h1 h2
  rw [← h1, zero_mul] at h2
  exact one_ne_zero h2

end RationalPlane

end
