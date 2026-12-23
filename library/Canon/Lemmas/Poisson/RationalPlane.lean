import Canon.Lemmas.FieldTheory.RationalCoordinates
import Canon.Lemmas.Poisson.CommutingDerivations
import Canon.Lemmas.RingTheory.Derivation.FractionRing
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The log-canonical Poisson bracket on the field of rational functions of the plane

The field `F(X₀, X₁)` of rational functions in two variables carries the Poisson bracket
`{f, g} = X₀ X₁ (∂₀f ∂₁g − ∂₁f ∂₀g)`, for which `{X₀, X₁} = X₀ X₁`.  The partial derivatives
are the extensions to the fraction field of those of the polynomial ring.

## Main definitions

* `RationalPlane.FunctionField F`: the field of rational functions in two variables over `F`.
* `RationalPlane.coord F`: its two coordinates.
* `RationalPlane.poisson F`: the log-canonical Poisson bracket.
-/

noncomputable section

open MvPolynomial

namespace RationalPlane

variable (F : Type*) [Field F]

/-- The field of rational functions in two variables over the field `F`. -/
abbrev FunctionField : Type _ :=
  FractionRing (MvPolynomial (Fin 2) F)

/-- The two coordinates of the plane, as rational functions. -/
def coord : Fin 2 → FunctionField F :=
  fun i => algebraMap (MvPolynomial (Fin 2) F) (FunctionField F) (X i)

/-- The coordinates are algebraically independent. -/
theorem algebraicIndependent_coord : AlgebraicIndependent F (coord F) :=
  (algebraicIndependent_X (Fin 2) F).map'
    (f := IsScalarTower.toAlgHom F (MvPolynomial (Fin 2) F) (FunctionField F))
    (IsFractionRing.injective (MvPolynomial (Fin 2) F) (FunctionField F))

/-- The coordinates generate the field of rational functions. -/
theorem adjoin_range_coord : IntermediateField.adjoin F (Set.range (coord F)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hpoly : ∀ p : MvPolynomial (Fin 2) F,
      algebraMap (MvPolynomial (Fin 2) F) (FunctionField F) p ∈
        IntermediateField.adjoin F (Set.range (coord F)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact mul_mem hp (IntermediateField.subset_adjoin F _ (Set.mem_range_self i))
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) F) z
  exact div_mem (hpoly a) (hpoly b)

/-- Partial derivatives of polynomials commute. -/
theorem pderiv_comm (i j : Fin 2) (p : MvPolynomial (Fin 2) F) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p n hp =>
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, hp, Pi.single_apply]
    split_ifs <;> simp <;> ring

/-- The partial derivative of rational functions in the direction of a coordinate. -/
def pd (i : Fin 2) : Derivation F (FunctionField F) (FunctionField F) :=
  Derivation.fractionRing (FunctionField F) (pderiv i)

/-- The partial derivative of a coordinate in the direction of a coordinate is `1` for the same
coordinate and `0` for the other one. -/
theorem pd_coord (i j : Fin 2) : pd F i (coord F j) = if i = j then 1 else 0 := by
  rw [pd, coord, Derivation.fractionRing_algebraMap, pderiv_X, Pi.single_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- The log-canonical Poisson bracket `{f, g} = X₀ X₁ (∂₀f ∂₁g − ∂₁f ∂₀g)` on the field of
rational functions of the plane. -/
def poisson : PoissonAlgebra F (FunctionField F) :=
  PoissonAlgebra.ofCommutingDerivations (pd F 0) (pd F 1)
    (Derivation.fractionRing_comm (FunctionField F) _ _ (pderiv_comm F 0 1))
    (coord F 0 * coord F 1)

/-- The brackets of the coordinates: `{X₀, X₁} = X₀ X₁`, and so on. -/
theorem poisson_bracket_coord (i j : Fin 2) :
    (poisson F).bracket (coord F i) (coord F j) =
      ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j : FunctionField F) *
        (coord F i * coord F j) := by
  change coord F 0 * coord F 1 * (pd F 0 (coord F i) * pd F 1 (coord F j) -
    pd F 1 (coord F i) * pd F 0 (coord F j)) = _
  fin_cases i <;> fin_cases j <;> simp [pd_coord, mul_comm]

end RationalPlane
