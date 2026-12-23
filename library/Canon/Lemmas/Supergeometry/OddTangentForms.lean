/-
The functions on the odd tangent bundle as forms, and the universal odd path.
-/
import Canon.Lemmas.Supergeometry.OddTangentUniversal
import Canon.Supergeometry.PiTangent

/-!
# The universal odd path over `ΠTX`

The functions on `ΠTX` are linearly the forms of all degrees on `X`; with this identification the
universal family over `ΠTX` is a `Supermanifold.UniversalOddPath`.

## Main definitions

* `Supermanifold.OddTangent.formsLinearEquiv I X`: the functions as forms.
* `Supermanifold.OddTangent.universalOddPath I X`: the universal family.

## Main results

* `Supermanifold.OddTangent.formsLinearEquiv_one`,
  `Supermanifold.OddTangent.formsLinearEquiv_const_mul`,
  `Supermanifold.OddTangent.formsLinearEquiv_coeff_mul_zero`,
  `Supermanifold.OddTangent.formsLinearEquiv_coeff_mul_succ`: the compatibilities.
-/

open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open Manifold.SuperPoint

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Supermanifold.OddTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (X : Type u) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

/-- **The functions on `ΠTX` are the forms of all degrees.** -/
def formsLinearEquiv : (base I X).functions ⊤ ≃ₗ[ℝ] allForms I X :=
  (unflattenEquiv I X).trans ((oddTangentFormsEquiv I X).trans
    { toFun := fun η => ⟨fun q => (η q).1, fun q => (η q).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun η q => ⟨η.1 q, η.2 q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

variable {I X}

/-- The value at a point of a function on `ΠTX`. -/
def globalValue (a : (base I X).functions ⊤) : X → CotangentExterior E :=
  fun x => (unflatten (I := I) (X := X) (V := (⊤ : Opens X)) a).1 ⟨x, trivial⟩

/-- The forms of a function on `ΠTX`. -/
theorem formsLinearEquiv_apply (a : (base I X).functions ⊤) (q : ℕ) :
    (formsLinearEquiv I X a).1 q =
      familyForm I (globalValue a) q := rfl

/-- The forms of the unit. -/
theorem formsLinearEquiv_one :
    (formsLinearEquiv I X 1).1 0 = zeroForm 1 ∧
      ∀ q, (formsLinearEquiv I X 1).1 (q + 1) = 0 := by
  have h : globalValue (I := I) (X := X) 1 = 1 :=
    funext fun _ => map_one (modelExterior E).symm
  refine ⟨?_, fun q => ?_⟩
  · rw [formsLinearEquiv_apply]
    refine (congrArg (familyForm I · 0) h).trans (funext fun x => ?_)
    exact familyForm_one_zero x
  · rw [formsLinearEquiv_apply]
    exact (congrArg (familyForm I · (q + 1)) h).trans (familyForm_one_succ q)

/-- Multiplying by the function part of the pull-back of `f` multiplies the forms by `f`. -/
theorem formsLinearEquiv_const_mul (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (a : (base I X).functions ⊤) (q : ℕ)
    (x : X) :
    (formsLinearEquiv I X (((eval I X).onGlobal f).const * a)).1 q x =
      f x • (formsLinearEquiv I X a).1 q x := by
  have h : globalValue (((eval I X).onGlobal f).const * a) =
      scalarFamily (E := E) (⇑f) * globalValue a := by
    funext y
    refine (map_mul (modelExterior E).symm _ _).trans ?_
    exact congrArg (· * _) (AlgEquiv.symm_apply_apply (modelExterior E) _)
  rw [formsLinearEquiv_apply, formsLinearEquiv_apply]
  exact (congrArg (fun w => familyForm I w q x) h).trans
    (familyForm_scalarFamily_mul (⇑f) _ q x)

/-- The differential part of the pull-back of `f`, at a point, times a function. -/
theorem unflatten_coeff_mul (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (a : (base I X).functions ⊤) :
    globalValue (((eval I X).onGlobal f).coeff * a) =
      covectorFamily I (⇑f) * globalValue a := by
  funext y
  refine (map_mul (modelExterior E).symm _ _).trans ?_
  refine congrArg (· * _) ((AlgEquiv.symm_apply_apply (modelExterior E) _).trans ?_)
  exact congrArg (ExteriorAlgebra.ι ℝ)
    (covector_comp_val ⊤ (f.contMDiff.mdifferentiableAt (by simp)))

/-- Multiplying by the differential part gives no component in degree zero. -/
theorem formsLinearEquiv_coeff_mul_zero (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (a : (base I X).functions ⊤) :
    (formsLinearEquiv I X (((eval I X).onGlobal f).coeff * a)).1 0 = 0 := by
  rw [formsLinearEquiv_apply]
  exact (congrArg (familyForm I · 0) (unflatten_coeff_mul f a)).trans
    (familyForm_covectorFamily_mul_zero (⇑f) _)

/-- Multiplying by the differential part of the pull-back of `f` wedges the forms with `df`. -/
theorem formsLinearEquiv_coeff_mul_succ (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (a : (base I X).functions ⊤) (q : ℕ) :
    (formsLinearEquiv I X (((eval I X).onGlobal f).coeff * a)).1 (q + 1) =
      Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (Manifold.extDeriv I (zeroForm f))
        ((formsLinearEquiv I X a).1 q) := by
  rw [formsLinearEquiv_apply, formsLinearEquiv_apply]
  exact (congrArg (familyForm I · (q + 1)) (unflatten_coeff_mul f a)).trans
    (familyForm_covectorFamily_mul (f.contMDiff.mdifferentiable (by simp)) _ q)

variable (I X) in
/-- The universal family over `ΠTX`. -/
def universalOddPath : UniversalOddPath I X where
  base := base I X
  eval := eval I X
  existsUnique_classify := existsUnique_classify
  forms := formsLinearEquiv I X
  forms_one := formsLinearEquiv_one
  forms_const_mul := formsLinearEquiv_const_mul
  forms_coeff_mul f a := ⟨formsLinearEquiv_coeff_mul_zero f a, formsLinearEquiv_coeff_mul_succ f a⟩

variable (I X) in
/-- A universal family exists. -/
theorem nonempty_universalOddPath : Nonempty (UniversalOddPath I X) :=
  ⟨universalOddPath I X⟩

end Supermanifold.OddTangent
