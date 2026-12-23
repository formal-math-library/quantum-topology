/-
Elements of a free algebra of degree one and two.
-/
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Elements of degree one and two of a free algebra

A combination of generators of a free algebra determines its coefficients and is no product of two
generators, no unit and no other combination; a product of two generators determines them in
order.

## Main results

* `FreeAlgebra.linearCombination_ι_injective`: combinations of generators.
* `FreeAlgebra.ι_mul_ι_inj`: products of two generators.
-/

noncomputable section

namespace FreeAlgebra

variable {R : Type*} [CommRing R] {X : Type*}

/-- The homomorphism that records the part of degree one. -/
def degreeOne : FreeAlgebra R X →ₐ[R] TrivSqZeroExt R (X →₀ R) :=
  lift R fun x => TrivSqZeroExt.inr (Finsupp.single x 1)

/-- The part of degree one of a combination of generators is the combination. -/
theorem degreeOne_linearCombination (c : X →₀ R) :
    degreeOne (Finsupp.linearCombination R (ι R) c) = TrivSqZeroExt.inr c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single x r => simp [degreeOne, ← TrivSqZeroExt.inr_smul]

/-- A combination of generators determines its coefficients. -/
theorem linearCombination_ι_injective :
    Function.Injective (Finsupp.linearCombination R (ι R : X → FreeAlgebra R X)) := fun c d h =>
  TrivSqZeroExt.inr_injective (by
    rw [← degreeOne_linearCombination, h, degreeOne_linearCombination])

/-- The part of degree one of a generator. -/
theorem degreeOne_ι (x : X) : degreeOne (ι R x) = TrivSqZeroExt.inr (Finsupp.single x 1) :=
  lift_ι_apply _ _

/-- A product of two generators has no part of degree one. -/
theorem degreeOne_ι_mul_ι (x y : X) : degreeOne (ι R x * ι R y) = 0 := by
  rw [map_mul, degreeOne_ι, degreeOne_ι, TrivSqZeroExt.inr_mul_inr]

/-- A product of two generators determines them in order. -/
theorem ι_mul_ι_inj [Nontrivial R] {a b x y : X} (h : ι R a * ι R b = ι R x * ι R y) :
    a = x ∧ b = y := by
  have h' := congrArg (equivMonoidAlgebraFreeMonoid (R := R) (X := X)) h
  simp only [map_mul, equivMonoidAlgebraFreeMonoid, AlgEquiv.ofAlgHom_apply, lift_ι_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one] at h'
  have h'' := congrArg FreeMonoid.toList (MonoidAlgebra.single_left_inj (one_ne_zero (α := R)) |>.1 h')
  simpa using h''

end FreeAlgebra

end
