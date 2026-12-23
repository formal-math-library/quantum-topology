import Canon.RingTheory.HopfAlgebra.Topological.Basic.Core
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Hopf algebras over `k⟦h⟧` after completion

The maps `map`, `extend`, `tensor` and `tensorMap` of the completed tensor product, computed on
the image of the uncompleted modules, and the laws of a Hopf algebra `H` over `k⟦h⟧` (in the
algebraic sense) read in the completed tensor powers of `H`: for the comultiplication followed by
the completion map `H ⊗ H → H ⊗̂ H` they are the laws that a topological Hopf algebra asks for.
For the group algebra `k⟦h⟧[G]` the antipode is an involution.
-/

open TensorProduct

noncomputable section

/-- A linear map from the `I`-adic completion of `M` into a separated module is determined by
its values on the image of `M`, when `I` is finitely generated: every element of the completion
is congruent to an element of `M` modulo `Iⁿ`, for every `n`. -/
theorem AdicCompletion.linearMap_ext_of {R : Type*} [CommRing R] {I : Ideal R} (hI : I.FG)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [IsHausdorff I N]
    {f g : AdicCompletion I M →ₗ[R] N}
    (h : ∀ x, f (AdicCompletion.of I M x) = g (AdicCompletion.of I M x)) : f = g := by
  refine LinearMap.ext fun z => sub_eq_zero.1 (IsHausdorff.haus ‹_› _ fun n => ?_)
  obtain ⟨x, hx⟩ : ∃ x, AdicCompletion.eval I M n (AdicCompletion.of I M x) =
      AdicCompletion.eval I M n z :=
    Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I M n z)
  have hz : z - AdicCompletion.of I M x ∈ (I ^ n • ⊤ : Submodule R (AdicCompletion I M)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub, hx, sub_self]
  have hmem := Submodule.mem_map_of_mem (f := f - g) hz
  rw [Submodule.map_smul'', LinearMap.sub_apply, map_sub, map_sub, h x, sub_sub_sub_cancel_right]
    at hmem
  exact SModEq.zero.2 (Submodule.smul_mono le_rfl le_top hmem)

namespace CompletedTensorProduct

variable {k : Type*} [Field k]

section Representatives

variable {M N P Q : Type*} [AddCommGroup M] [Module (PowerSeries k) M] [AddCommGroup N]
  [Module (PowerSeries k) N] [AddCommGroup P] [Module (PowerSeries k) P] [AddCommGroup Q]
  [Module (PowerSeries k) Q]

/-- The map of completions induced by `f` sends the image of `x` to the image of `f x`. -/
theorem map_of (f : M →ₗ[PowerSeries k] N) (x : M) :
    map f (AdicCompletion.of _ M x) = AdicCompletion.of _ N (f x) := rfl

/-- The extension of `f : M → N̂` to `M̂` restricts to `f` on `M`. -/
theorem extend_of
    (f : M →ₗ[PowerSeries k] AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) N)
    (x : M) : extend f (AdicCompletion.of _ M x) = f x := by
  have := AdicCompletion.isAdicComplete (M := N)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k))
  exact AdicCompletion.ofLinearEquiv_symm_of _ (f x)

/-- The completed tensor of the images of `x` and `y` is the image of `x ⊗ y`. -/
theorem tensor_of_tmul_of (x : M) (y : N) :
    tensor (k := k) M N (AdicCompletion.of _ M x ⊗ₜ AdicCompletion.of _ N y) =
      AdicCompletion.of _ _ (x ⊗ₜ y) := by
  rw [tensor, LinearMap.comp_apply]
  change extend (tensorLeft M N) (AdicCompletion.of _ _ (x ⊗ₜ AdicCompletion.of _ N y)) = _
  rw [extend_of]
  rfl

/-- `f ⊗̂ g` on the image of a pure tensor. -/
theorem tensorMap_of_tmul
    (f : M →ₗ[PowerSeries k] AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) P)
    (g : N →ₗ[PowerSeries k] AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) Q)
    (x : M) (y : N) :
    tensorMap f g (AdicCompletion.of _ _ (x ⊗ₜ y)) = tensor P Q (f x ⊗ₜ g y) := by
  rw [tensorMap, extend_of, LinearMap.comp_apply, TensorProduct.map_tmul]

/-- The completed tensor of two maps into the uncompleted modules is `f ⊗ g` on the image of
`M ⊗ N`. -/
theorem tensorMap_of (f : M →ₗ[PowerSeries k] P) (g : N →ₗ[PowerSeries k] Q)
    (z : M ⊗[PowerSeries k] N) :
    tensorMap (AdicCompletion.of _ P ∘ₗ f) (AdicCompletion.of _ Q ∘ₗ g)
      (AdicCompletion.of _ _ z) = AdicCompletion.of _ _ (TensorProduct.map f g z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    rw [tensorMap_of_tmul, LinearMap.comp_apply, LinearMap.comp_apply, tensor_of_tmul_of,
      TensorProduct.map_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The completed tensor of the completion map with a map into an uncompleted module is `id ⊗ g`
on the image of `M ⊗ N`. -/
theorem tensorMap_of_left (g : N →ₗ[PowerSeries k] Q) (z : M ⊗[PowerSeries k] N) :
    tensorMap (AdicCompletion.of _ M) (AdicCompletion.of _ Q ∘ₗ g) (AdicCompletion.of _ _ z) =
      AdicCompletion.of _ _ (TensorProduct.map LinearMap.id g z) :=
  tensorMap_of LinearMap.id g z

/-- The completed tensor of a map into an uncompleted module with the completion map is `f ⊗ id`
on the image of `M ⊗ N`. -/
theorem tensorMap_of_right (f : M →ₗ[PowerSeries k] P) (z : M ⊗[PowerSeries k] N) :
    tensorMap (AdicCompletion.of _ P ∘ₗ f) (AdicCompletion.of _ N) (AdicCompletion.of _ _ z) =
      AdicCompletion.of _ _ (TensorProduct.map f LinearMap.id z) :=
  tensorMap_of f LinearMap.id z

end Representatives

section Hopf

open Coalgebra

variable {H : Type*} [Ring H] [HopfAlgebra (PowerSeries k) H]

/-- Coassociativity, read in the completed tensor cube. -/
theorem completed_coassoc (x : H) :
    map (TensorProduct.assoc _ H H H).toLinearMap
      (tensorMap (AdicCompletion.of _ _ ∘ₗ (comul : H →ₗ[PowerSeries k] H ⊗[PowerSeries k] H))
        (AdicCompletion.of _ H) ((AdicCompletion.of _ _ ∘ₗ comul) x)) =
      tensorMap (AdicCompletion.of _ H)
        (AdicCompletion.of _ _ ∘ₗ (comul : H →ₗ[PowerSeries k] H ⊗[PowerSeries k] H))
        ((AdicCompletion.of _ _ ∘ₗ comul) x) := by
  rw [LinearMap.comp_apply, tensorMap_of_right, tensorMap_of_left, map_of, LinearEquiv.coe_coe]
  exact congrArg _ (coassoc_apply x)

/-- The completed comultiplication of the unit. -/
theorem completed_comul_one :
    (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _ ∘ₗ
      (comul : H →ₗ[PowerSeries k] H ⊗[PowerSeries k] H)) 1 =
      AdicCompletion.of _ _ ((1 : H) ⊗ₜ[PowerSeries k] (1 : H)) := by
  rw [LinearMap.comp_apply, Bialgebra.comul_one]
  rfl

/-- The completed comultiplication is multiplicative. -/
theorem completed_comul_mul (x y : H) :
    (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _ ∘ₗ
      (comul : H →ₗ[PowerSeries k] H ⊗[PowerSeries k] H)) (x * y) =
      map (LinearMap.mul' (PowerSeries k) (H ⊗[PowerSeries k] H))
        (tensor _ _
          ((AdicCompletion.of _ _ ∘ₗ comul) x ⊗ₜ (AdicCompletion.of _ _ ∘ₗ comul) y)) := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, tensor_of_tmul_of,
    map_of, LinearMap.mul'_apply, Bialgebra.comul_mul]

/-- The left counit law, read in the completion. -/
theorem completed_counit_left (x : H) :
    map (TensorProduct.lid _ H).toLinearMap
      (tensorMap (AdicCompletion.of _ _ ∘ₗ (Bialgebra.counitAlgHom (PowerSeries k) H).toLinearMap)
        (AdicCompletion.of _ H) ((AdicCompletion.of _ _ ∘ₗ comul) x)) =
      AdicCompletion.of _ H x := by
  rw [LinearMap.comp_apply, tensorMap_of_right, map_of, LinearEquiv.coe_coe]
  refine congrArg _ ?_
  have h := rTensor_counit_comul (R := PowerSeries k) x
  rw [LinearMap.rTensor] at h
  erw [h]
  rw [TensorProduct.lid_tmul, one_smul]

/-- The right counit law, read in the completion. -/
theorem completed_counit_right (x : H) :
    map (TensorProduct.rid _ H).toLinearMap
      (tensorMap (AdicCompletion.of _ H)
        (AdicCompletion.of _ _ ∘ₗ (Bialgebra.counitAlgHom (PowerSeries k) H).toLinearMap)
        ((AdicCompletion.of _ _ ∘ₗ comul) x)) = AdicCompletion.of _ H x := by
  rw [LinearMap.comp_apply, tensorMap_of_left, map_of, LinearEquiv.coe_coe]
  refine congrArg _ ?_
  have h := lTensor_counit_comul (R := PowerSeries k) x
  rw [LinearMap.lTensor] at h
  erw [h]
  rw [TensorProduct.rid_tmul, one_smul]

/-- The antipode identity `μ (S ⊗ id) Δ = η ε`, read in the completion. -/
theorem completed_antipode_left (x : H) :
    map (LinearMap.mul' _ H)
      (tensorMap (k := k) (AdicCompletion.of _ H ∘ₗ HopfAlgebra.antipode (PowerSeries k))
        (AdicCompletion.of _ H) ((AdicCompletion.of _ _ ∘ₗ comul) x)) =
      AdicCompletion.of _ H (algebraMap _ H (Bialgebra.counitAlgHom (PowerSeries k) H x)) := by
  rw [LinearMap.comp_apply, tensorMap_of_right, map_of]
  exact congrArg _ (HopfAlgebra.mul_antipode_rTensor_comul_apply x)

/-- The antipode identity `μ (id ⊗ S) Δ = η ε`, read in the completion. -/
theorem completed_antipode_right (x : H) :
    map (LinearMap.mul' _ H)
      (tensorMap (k := k) (AdicCompletion.of _ H)
        (AdicCompletion.of _ H ∘ₗ HopfAlgebra.antipode (PowerSeries k))
        ((AdicCompletion.of _ _ ∘ₗ comul) x)) =
      AdicCompletion.of _ H (algebraMap _ H (Bialgebra.counitAlgHom (PowerSeries k) H x)) := by
  rw [LinearMap.comp_apply, tensorMap_of_left, map_of]
  exact congrArg _ (HopfAlgebra.mul_antipode_lTensor_comul_apply x)

end Hopf

section GroupAlgebra

variable (k) (G : Type*) [Group G]

/-- The antipode `g ↦ g⁻¹` of the group algebra `k⟦h⟧[G]` is an involution. -/
theorem antipode_antipode_monoidAlgebra (x : MonoidAlgebra (PowerSeries k) G) :
    HopfAlgebra.antipode (PowerSeries k) (HopfAlgebra.antipode (PowerSeries k) x) = x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.antipode_single, MonoidAlgebra.antipode_single,
      inv_inv]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, hx]

/-- The antipode of the group algebra `k⟦h⟧[G]` is bijective. -/
theorem antipode_bijective_monoidAlgebra :
    Function.Bijective (HopfAlgebra.antipode (PowerSeries k)
      (A := MonoidAlgebra (PowerSeries k) G)) :=
  Function.Involutive.bijective (antipode_antipode_monoidAlgebra k G)

end GroupAlgebra

end CompletedTensorProduct
