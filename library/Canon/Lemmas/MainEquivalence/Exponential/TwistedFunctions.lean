import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Derivations
import Canon.Lemmas.LanglandsStatement.Whittaker.AffineSpaceCrystalsWeyl
import Canon.Lemmas.MainEquivalence.Coefficients.ExponentialTwist
import Mathlib.Algebra.Algebra.Rat

/-!
# The functions with a twisted connection

For a function `ψ` on a smooth affine scheme the functions with the connection `d + dψ` are a module
over the differential operators. A module with a basis on which each vector field `D` acts as `D ψ`
is isomorphic to it, since vector fields generate the operators.

## Main definitions and results

* `DerivedGeometry.twistedFunctions`: the module.
* `DerivedGeometry.nonempty_twistedFunctions_iso`: modules with a basis of this kind.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]

/-- The functions with the connection `d + dψ`. -/
abbrev twistedFunctions (ψ : R) : ModuleCat.{u} (differentialOperators k R) :=
  (ModuleCat.restrictScalars (expTwist ψ).toRingEquiv.toRingHom).obj (functionsAsOperatorModule k R)

variable (k) in
/-- Operators that act alike on a frame. -/
def frameOperators {N : Type*} [AddCommGroup N] [Module (differentialOperators k R) N] (ψ : R)
    (m : N) : Subalgebra k (differentialOperators k R) where
  carrier := {P | ∀ r : R, (mulOperator ((expTwist ψ P : Module.End k R) r) :
    differentialOperators k R) • m = P • (mulOperator r : differentialOperators k R) • m}
  mul_mem' {P P'} hP hP' r := by
    rw [mul_smul, ← hP' r, ← hP, map_mul]
    rfl
  add_mem' {P P'} hP hP' r := by
    rw [add_smul, ← hP r, ← hP' r, ← add_smul, ← map_add, map_add (expTwist ψ)]
    rfl
  algebraMap_mem' c r := by
    rw [AlgEquiv.commutes, ← mul_smul]
    refine congrArg (· • m) ?_
    refine Subtype.ext (LinearMap.ext fun a => ?_)
    exact smul_mul_assoc c r a

/-- All operators act alike on a frame where derivations act by the twisted connection. -/
theorem frameOperators_eq_top [Algebra.Smooth k R] {N : Type*} [AddCommGroup N]
    [Module (differentialOperators k R) N] {ψ : R} {m : N}
    (h : ∀ (D : Derivation k R R) (T : differentialOperators k R),
      (∀ r, (T : Module.End k R) r = D r) →
        T • m = (mulOperator (D ψ) : differentialOperators k R) • m) :
    frameOperators k ψ m = ⊤ := by
  have := DivisionRing.toRatAlgebra (R := k)
  refine eq_top_iff.2 fun P _ => ?_
  have hP : (P : Module.End k R) ∈ (frameOperators k ψ m).map (differentialOperators k R).val := by
    refine Algebra.adjoin_le ?_
      ((SmoothCrystals.adjoin_derivations_eq_of_smooth (k := k) (R := R)).ge P.2)
    rintro _ (⟨r, rfl⟩ | ⟨D, rfl⟩)
    · refine ⟨mulOperator r, fun a => ?_, rfl⟩
      rw [expTwist_mulOperator, ← mul_smul, ← map_mul]
      rfl
    · let T : differentialOperators k R := ⟨_, 1, Derivation.isDifferentialOperatorLE_one D⟩
      have hT (a : R) : T * mulOperator a = mulOperator a * T + mulOperator (D a) :=
        Subtype.ext (LinearMap.ext fun b =>
          (D.leibniz a b).trans (congrArg (a * D b + ·) (mul_comm b (D a))))
      refine ⟨T, fun a => ?_, rfl⟩
      rw [expTwist_derivation ψ (P := T) fun _ => rfl, ← mul_smul, hT, add_smul, mul_smul,
        h D T fun _ => rfl, ← mul_smul, ← map_mul, ← add_smul, ← map_add]
      refine congrArg (fun r : R => (mulOperator r : differentialOperators k R) • m) ?_
      exact (add_comm _ _).trans (congrArg (· + D a) (mul_comm _ _))
  obtain ⟨P', hP', e⟩ := hP
  exact Subtype.ext e ▸ hP'

/-- A module with a frame on which derivations act as derivatives of `ψ`. -/
theorem nonempty_twistedFunctions_iso [Algebra.Smooth k R]
    {N : ModuleCat.{u} (differentialOperators k R)} {ψ : R} {m : N}
    (hm : Function.Bijective fun r : R => (mulOperator r : differentialOperators k R) • m)
    (h : ∀ (D : Derivation k R R) (T : differentialOperators k R),
      (∀ r, (T : Module.End k R) r = D r) →
        T • m = (mulOperator (D ψ) : differentialOperators k R) • m) :
    Nonempty (twistedFunctions (k := k) ψ ≅ N) := by
  have hP (P : differentialOperators k R) : P ∈ frameOperators k ψ m :=
    frameOperators_eq_top h ▸ trivial
  let f : twistedFunctions (k := k) ψ →ₗ[differentialOperators k R] N :=
    { toFun := fun r : R => (mulOperator r : differentialOperators k R) • m
      map_add' := fun r s => (congrArg (· • m) (map_add mulOperator (show R from r) s)).trans
        (add_smul _ _ m)
      map_smul' := fun P r => hP P r }
  exact ⟨(LinearEquiv.ofBijective f hm).toModuleIso⟩

end DerivedGeometry

end
