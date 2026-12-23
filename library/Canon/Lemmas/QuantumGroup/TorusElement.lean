/-
Elements of `End W ⊗ X` that are diagonal in the weights of a module of type one, and the action
of such tensors on `W ⊗ X`.
-/
import Canon.Lemmas.QuantumGroup.TypeOneModules
import Mathlib.LinearAlgebra.Contraction

/-!
# Diagonal elements of `End W ⊗ X`

For a finite-dimensional module `W` of type one and an algebra `X`, a function `g` on the weights
with values in `X` gives the element `∑ P_x ⊗ g x` of `End W ⊗ X`, where `P_x` is the projection
to the weight `x`. An element of `End W ⊗ X` is determined by its action on the tensors `v ⊗ u`
with `v` a weight vector, the second factor acting by multiplication.

## Main definitions

* `Uq.legEval`: the action of `End W ⊗ X` on `W ⊗ X`.
* `Uq.torusElement`: the element `∑ P_x ⊗ g x`.

## Main results

* `Uq.ext_legEval`: elements are equal if they agree on weight vectors.
* `Uq.legEval_torusElement`, `Uq.isUnit_torusElement`, `Uq.map_torusElement`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {C : CartanDatum I}
  {q : kˣ} {R : LatticeDatum C Λ} {χ : Λ → Λ → kˣ} {W : Type*} [AddCommGroup W] [Module k W]
  {π : Uq k q R →ₐ[k] Module.End k W} {X : Type*} [Ring X] [Algebra k X]

/-- The action of `End W ⊗ X` on `W ⊗ X`, the second factor acting by left multiplication. -/
noncomputable def legEval (k : Type*) [CommRing k] (W : Type*) [AddCommGroup W] [Module k W]
    (X : Type*) [Ring X] [Algebra k X] :
    Module.End k W ⊗[k] X →ₐ[k] Module.End k (W ⊗[k] X) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W)) (Algebra.lmul k X))

/-- The action of a pure tensor. -/
@[simp]
theorem legEval_tmul (f : Module.End k W) (c : X) (v : W) (u : X) :
    legEval k W X (f ⊗ₜ c) (v ⊗ₜ u) = f v ⊗ₜ[k] (c * u) :=
  rfl

/-- The action on `v ⊗ 1` is the value at `v` of the corresponding map `W → W ⊗ X`. -/
theorem legEval_apply_tmul_one (z : Module.End k W ⊗[k] X) (v : W) :
    legEval k W X z (v ⊗ₜ 1) = TensorProduct.rTensorHomToHomRTensor (.id k) W W X z v := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f c => simp
  | add a b ha hb => simp [ha, hb]

/-- The action commutes with the right multiplications of `X`. -/
theorem legEval_apply_tmul (z : Module.End k W ⊗[k] X) (v : W) (u : X) :
    legEval k W X z (v ⊗ₜ u) =
      (LinearMap.mulRight k u).lTensor W (legEval k W X z (v ⊗ₜ 1)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f c => simp
  | add a b ha hb => simp [ha, hb]

/-- The action of `End W ⊗ X` on `W ⊗ X` is faithful for finite-dimensional `W`. -/
theorem legEval_injective [FiniteDimensional k W] : Function.Injective (legEval k W X) := by
  intro a b h
  refine (rTensorHomEquivHomRTensor k W W X).injective (LinearMap.ext fun v => ?_)
  rw [rTensorHomEquivHomRTensor_apply, rTensorHomEquivHomRTensor_apply,
    ← legEval_apply_tmul_one, ← legEval_apply_tmul_one, h]

section weights

variable [DecidableEq Λ] [FiniteDimensional k W] (hχ : IsTorusForm q R χ) (hπ : IsTypeOne χ π)
include hχ hπ

omit [DecidableEq Λ] in
/-- Elements of `End W ⊗ X` that agree on the tensors of weight vectors with elements of `X` are
equal. -/
theorem ext_legEval {a b : Module.End k W ⊗[k] X}
    (h : ∀ x, ∀ v ∈ torusWeightSpace χ π x, ∀ u,
      legEval k W X a (v ⊗ₜ u) = legEval k W X b (v ⊗ₜ u)) : a = b := by
  classical
  refine legEval_injective (TensorProduct.ext ((hπ.isInternal hχ).linearMap_ext fun x v hv => ?_))
  exact LinearMap.ext fun u => h x v hv u

/-- The element `∑ P_x ⊗ g x` of `End W ⊗ X`. -/
noncomputable def torusElement (g : Λ → X) : Module.End k W ⊗[k] X :=
  (rTensorHomEquivHomRTensor k W W X).symm ((hπ.isInternal hχ).lsum fun x =>
    ((TensorProduct.mk k W X).flip (g x)) ∘ₗ (torusWeightSpace χ π x).subtype)

/-- `∑ P_x ⊗ g x` sends `v ⊗ u` to `v ⊗ g x u` for `v` of weight `x`. -/
theorem legEval_torusElement (g : Λ → X) {x : Λ} {v : W} (hv : v ∈ torusWeightSpace χ π x)
    (u : X) : legEval k W X (torusElement hχ hπ g) (v ⊗ₜ u) = v ⊗ₜ[k] (g x * u) := by
  rw [legEval_apply_tmul, legEval_apply_tmul_one, ← rTensorHomEquivHomRTensor_apply,
    torusElement, LinearEquiv.apply_symm_apply, DirectSum.IsInternal.lsum_apply_of_mem _ _ hv]
  simp

/-- The diagonal elements multiply pointwise. -/
theorem torusElement_mul (g g' : Λ → X) :
    torusElement hχ hπ g * torusElement hχ hπ g' = torusElement hχ hπ fun x => g x * g' x :=
  ext_legEval hχ hπ fun x v hv u => by
    rw [map_mul, Module.End.mul_apply, legEval_torusElement hχ hπ _ hv,
      legEval_torusElement hχ hπ _ hv, legEval_torusElement hχ hπ _ hv, mul_assoc]

/-- The diagonal element of the constant function one is one. -/
theorem torusElement_one : torusElement hχ hπ (fun _ => (1 : X)) = 1 :=
  ext_legEval hχ hπ fun x v hv u => by
    rw [legEval_torusElement hχ hπ _ hv, map_one, Module.End.one_apply, one_mul]

/-- A diagonal element with invertible values is invertible. -/
theorem isUnit_torusElement {g : Λ → X} (hg : ∀ x, IsUnit (g x)) :
    IsUnit (torusElement hχ hπ g) :=
  isUnit_iff_exists.mpr ⟨torusElement hχ hπ fun x => Ring.inverse (g x), by
    simp only [torusElement_mul, fun x => Ring.mul_inverse_cancel _ (hg x), torusElement_one], by
    simp only [torusElement_mul, fun x => Ring.inverse_mul_cancel _ (hg x), torusElement_one]⟩

/-- Algebra maps of the second factor act on the values. -/
theorem map_torusElement {X' : Type*} [Ring X'] [Algebra k X'] (φ : X →ₐ[k] X') (g : Λ → X) :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k W)) φ (torusElement hχ hπ g) =
      torusElement hχ hπ fun x => φ (g x) :=
  ext_legEval hχ hπ fun x v hv u => by
    have h : ∀ z : Module.End k W ⊗[k] X,
        legEval k W X' (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W)) φ z) (v ⊗ₜ 1) =
          φ.toLinearMap.lTensor W (legEval k W X z (v ⊗ₜ 1)) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul f c => simp
      | add a b ha hb => simp [ha, hb]
    rw [legEval_apply_tmul, h, legEval_torusElement hχ hπ g hv,
      legEval_torusElement hχ hπ _ hv]
    simp

/-- `∑ P_x ⊗ g x` evaluated in a module `M` through `α` sends `v ⊗ m` to `v ⊗ α (g x) m` for `v`
of weight `x`. -/
theorem endTensor_map_torusElement {M : Type*} [AddCommGroup M] [Module k M]
    (α : X →ₐ[k] Module.End k M) (g : Λ → X) {x : Λ} {v : W} (hv : v ∈ torusWeightSpace χ π x)
    (m : M) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W)) α (torusElement hχ hπ g))
        (v ⊗ₜ m) = v ⊗ₜ[k] α (g x) m := by
  have h : ∀ z : Module.End k W ⊗[k] X,
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W)) α z) (v ⊗ₜ m) =
        ((LinearMap.applyₗ m).comp α.toLinearMap).lTensor W (legEval k W X z (v ⊗ₜ 1)) :=
    fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul f c => simp [Module.endTensorEndAlgHom_apply]
      | add a b ha hb => simp [ha, hb]
  rw [h, legEval_torusElement hχ hπ g hv]
  simp

end weights

section placement

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- An element of `End V ⊗ X` placed on the first factor of `V ⊗ W`. -/
theorem legEval_map_includeLeft (a : Module.End k V ⊗[k] X) (v : V) (w : W) (u : X) :
    legEval k (V ⊗[k] W) X
        (Algebra.TensorProduct.map ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
          (Algebra.TensorProduct.includeLeft (S := k))) (AlgHom.id k X) a) ((v ⊗ₜ w) ⊗ₜ u) =
      ((TensorProduct.mk k V W).flip w).rTensor X (legEval k V X a (v ⊗ₜ u)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul f c => simp [Module.endTensorEndAlgHom_apply]
  | add a b ha hb => simp [ha, hb]

/-- An element of `End W ⊗ X` placed on the second factor of `V ⊗ W`. -/
theorem legEval_map_includeRight (a : Module.End k W ⊗[k] X) (v : V) (w : W) (u : X) :
    legEval k (V ⊗[k] W) X
        (Algebra.TensorProduct.map ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
          Algebra.TensorProduct.includeRight) (AlgHom.id k X) a) ((v ⊗ₜ w) ⊗ₜ u) =
      (TensorProduct.mk k V W v).rTensor X (legEval k W X a (w ⊗ₜ u)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul f c => simp [Module.endTensorEndAlgHom_apply]
  | add a b ha hb => simp [ha, hb]

end placement

end Uq

end QuantumGroup
