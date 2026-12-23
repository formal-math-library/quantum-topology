/-
Matrix coefficients of functions with values.
-/
import Canon.Lemmas.Hopf.RadfordFourth
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Translates of functions with values

A function on a group with values in a vector space has translates; a linear form on the functions
with values turns them into a function on the group.  If the form comes from a map of modules that
is injective on constants, these matrix coefficients determine the function.

## Main definitions

* `HopfAlgebra.valuesTranslate`: the images of the translates under a linear map.
* `HopfAlgebra.valuesCoefficient`: the matrix coefficient of a linear form.

## Main result

* `HopfAlgebra.valuesTranslate_injective`
-/

noncomputable section

open Coalgebra TensorProduct

namespace HopfAlgebra

variable {k H V P : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [AddCommGroup P] [Module k P]

/-- The translates of the functions with values in `V` and their images under a map to `P`. -/
def valuesTranslate (m : H ⊗[k] V →ₗ[k] P) : H ⊗[k] V →ₗ[k] P ⊗[k] H :=
  m.rTensor H ∘ₗ (TensorProduct.rightComm k H H V).toLinearMap ∘ₗ comul.rTensor V

theorem valuesTranslate_tmul (m : H ⊗[k] V →ₗ[k] P) (a : H) (v : V) :
    valuesTranslate m (a ⊗ₜ v) = (m ∘ₗ (TensorProduct.mk k H V).flip v).rTensor H (comul a) := by
  simp only [valuesTranslate, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
  induction comul (R := k) a with
  | zero => simp
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | tmul x y => simp

/-- The contraction of the translates with a linear form. -/
def valuesCoefficient (η : H ⊗[k] V →ₗ[k] k) : H ⊗[k] V →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ valuesTranslate η

theorem valuesCoefficient_tmul (η : H ⊗[k] V →ₗ[k] k) (a : H) (v : V) :
    valuesCoefficient η (a ⊗ₜ v) =
      TensorProduct.lid k H ((η ∘ₗ (TensorProduct.mk k H V).flip v).rTensor H (comul a)) :=
  congrArg _ (valuesTranslate_tmul η a v)

theorem counit_valuesCoefficient (η : H ⊗[k] V →ₗ[k] k) (x : H ⊗[k] V) :
    counit (R := k) (valuesCoefficient η x) = η x := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    rw [valuesCoefficient_tmul]
    have h (t : H ⊗[k] H) : counit (R := k)
        (TensorProduct.lid k H ((η ∘ₗ (TensorProduct.mk k H V).flip v).rTensor H t)) =
          η (TensorProduct.rid k H (counit.lTensor H t) ⊗ₜ v) := by
      induction t with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
      | tmul x y => simp [mul_comm, ← smul_tmul']
    rw [h, lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

/-- Matrix coefficients respect left-invariant operators. -/
theorem valuesCoefficient_leftInvariant (η : H ⊗[k] V →ₗ[k] k) (ξ : H →ₗ[k] k) (x : H ⊗[k] V) :
    valuesCoefficient η
        (((TensorProduct.rid k H).toLinearMap ∘ₗ ξ.lTensor H ∘ₗ comul).rTensor V x) =
      TensorProduct.rid k H (ξ.lTensor H (comul (valuesCoefficient η x))) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    rw [LinearMap.rTensor_tmul, valuesCoefficient_tmul, valuesCoefficient_tmul,
      ← Hopf.lid_rTensor_comul_rid_lTensor_comul]
    rfl

theorem valuesCoefficient_comp (m : H ⊗[k] V →ₗ[k] P) (η : P →ₗ[k] k) (x : H ⊗[k] V) :
    valuesCoefficient (η ∘ₗ m) x = TensorProduct.lid k H (η.rTensor H (valuesTranslate m x)) := by
  simp [valuesCoefficient, valuesTranslate, LinearMap.rTensor_comp]

omit [HopfAlgebra k H] in
/-- Linear forms on one factor separate the elements of a tensor product. -/
theorem _root_.TensorProduct.eq_zero_of_forall_lid_rTensor [Algebra k H] {z : P ⊗[k] H}
    (hz : ∀ η : P →ₗ[k] k, TensorProduct.lid k H (η.rTensor H z) = 0) : z = 0 := by
  classical
  let c := Module.Basis.ofVectorSpace k H
  refine (TensorProduct.equivFinsuppOfBasisRight c).injective (Finsupp.ext fun i => ?_)
  rw [map_zero, Finsupp.zero_apply]
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun η => ?_
  rw [← map_zero (c.coord i), ← hz η]
  clear hz
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul p a =>
    simp [TensorProduct.equivFinsuppOfBasisRight_apply_tmul, Finsupp.mapRange_apply, mul_comm]

variable [Module H P] [IsScalarTower k H P]

/-- A map that recovers a tensor from its translates. -/
theorem exists_untranslate : ∃ g : P ⊗[k] H →ₗ[k] P ⊗[k] H, ∀ p a,
    g (((LinearMap.toSpanSingleton H P p).restrictScalars k).rTensor H (comul a)) = p ⊗ₜ a := by
  let act : P ⊗[k] H →ₗ[k] P := TensorProduct.lift ((Algebra.lsmul k k P).toLinearMap.flip)
  let g : P ⊗[k] H →ₗ[k] P ⊗[k] H := act.rTensor H ∘ₗ (TensorProduct.assoc k P H H).symm ∘ₗ
    (((antipode k).rTensor H) ∘ₗ comul).lTensor P
  refine ⟨g, fun p a => ?_⟩
  set q : H →ₗ[k] P := (LinearMap.toSpanSingleton H P p).restrictScalars k
  let f : (H ⊗[k] H) ⊗[k] H →ₗ[k] P ⊗[k] H :=
    (q ∘ₗ LinearMap.mul' k H ∘ₗ (antipode k).lTensor H).rTensor H
  have h1 (t : H ⊗[k] H) : g (q.rTensor H t) =
      f ((TensorProduct.assoc k H H H).symm (comul.lTensor H t)) := by
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [g, f, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearEquiv.coe_coe]
      induction comul (R := k) y with
      | zero => simp
      | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
      | tmul y z =>
        change (antipode k y • x • p) ⊗ₜ z = ((x * antipode k y) • p) ⊗ₜ z
        rw [smul_smul, mul_comm]
  have h2 (t : H ⊗[k] H) : f (comul.rTensor H t) =
      (LinearMap.toSpanSingleton k P p).rTensor H (counit.rTensor H t) := by
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [f, q, HopfAlgebra.mul_antipode_lTensor_comul_apply]
  rw [h1, ← coassoc_apply, LinearEquiv.symm_apply_apply, h2, rTensor_counit_comul]
  simp

/-- **A map of modules is determined by its translates** if it is injective on constants. -/
theorem valuesTranslate_injective {m : H ⊗[k] V →ₗ[k] P} (hm : ∀ (a : H) x, m (a • x) = a • m x)
    (hinj : ∀ v, m (1 ⊗ₜ v) = 0 → v = 0) : Function.Injective (valuesTranslate m) := by
  obtain ⟨g, hg⟩ := exists_untranslate (k := k) (H := H) (P := P)
  let j : V →ₗ[k] P := m ∘ₗ TensorProduct.mk k H V 1
  have h1 (x : H ⊗[k] V) : g (valuesTranslate m x) = j.rTensor H (TensorProduct.comm k H V x) := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a v =>
      rw [valuesTranslate_tmul, TensorProduct.comm_tmul, LinearMap.rTensor_tmul, ← hg]
      congr 2
      refine congrArg (LinearMap.rTensor H) (LinearMap.ext fun c => ?_)
      change m (c ⊗ₜ v) = c • m (1 ⊗ₜ v)
      rw [← hm, smul_tmul', smul_eq_mul, mul_one]
  have h2 : Function.Injective (j.rTensor H) :=
    Module.Flat.rTensor_preserves_injective_linearMap j ((injective_iff_map_eq_zero j).2 hinj)
  exact (injective_iff_map_eq_zero _).2 fun x hx => (TensorProduct.comm k H V).injective
    (h2 (by rw [← h1, hx, map_zero, map_zero, map_zero]))

end HopfAlgebra
