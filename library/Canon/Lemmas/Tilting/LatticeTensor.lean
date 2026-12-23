/-
The tensor product of two lattices in vector spaces over the field of fractions of a Dedekind
domain.
-/
import Canon.Lemmas.Hopf.SubalgebraHopf

/-!
# Tensor products of lattices

Let `A` be a Dedekind domain with field of fractions `k`, and let `P`, `Q` be `A`-submodules of
vector spaces `V`, `W` over `k`.  The tensor product `P ⊗[A] Q` is the `A`-span of the tensors
`x ⊗ y`, `x` in `P`, `y` in `Q`, in `V ⊗[k] W`.

* `Tilting.latticeTensorMap P Q`: the canonical map `P ⊗[A] Q → V ⊗[k] W`.
* `Tilting.range_latticeTensorMap`: its image is the span of the tensors `x ⊗ y`.
* `Tilting.latticeTensorMap_injective`: it is injective (submodules of vector spaces over `k`
  are torsion-free, hence flat over `A`).
* `Tilting.latticeTensorEquiv P Q`: the resulting identification.
-/

namespace Tilting

open TensorProduct

section LatticeTensor

variable {A k : Type*} [CommRing A] [Field k] [Algebra A k]
  {V W : Type*} [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower A k V]
  [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower A k W]
  (P : Submodule A V) (Q : Submodule A W)

/-- The canonical map from the tensor product over `A` of two `A`-submodules of vector spaces
over a field `k` containing the image of `A` to the tensor product of the vector spaces over
`k`: `x ⊗ y ↦ x ⊗ y`. -/
noncomputable def latticeTensorMap : P ⊗[A] Q →ₗ[A] V ⊗[k] W :=
  (TensorProduct.mapOfCompatibleSMul k A A V W).comp (TensorProduct.map P.subtype Q.subtype)

/-- The image of the canonical map is the span of the tensors of a vector of the first
submodule with a vector of the second. -/
theorem range_latticeTensorMap :
    LinearMap.range (latticeTensorMap (k := k) P Q) =
      Submodule.span A (Set.image2 (fun x y => x ⊗ₜ[k] y) (P : Set V) (Q : Set W)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | tmul x y => exact Submodule.subset_span ⟨x, x.2, y, y.2, rfl⟩
    | add s t hs ht =>
      rw [map_add]
      exact add_mem hs ht
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨(⟨x, hx⟩ : P) ⊗ₜ[A] (⟨y, hy⟩ : Q), rfl⟩

variable [IsFractionRing A k] [IsDedekindDomain A]

/-- Over a Dedekind domain `A` with field of fractions `k`, the tensor product over `A` of two
`A`-submodules of vector spaces over `k` embeds in the tensor product of the vector spaces. -/
theorem latticeTensorMap_injective : Function.Injective (latticeTensorMap (k := k) P Q) := by
  have : Module.IsTorsionFree A V := Subalgebra.isTorsionFree_of_module_fractionRing (K := k) V
  have : Module.Flat A P := inferInstance
  have : Module.Flat A W := Subalgebra.flat_of_module_fractionRing (K := k) W
  have h1 : Function.Injective (LinearMap.lTensor P Q.subtype) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have h2 : Function.Injective (LinearMap.rTensor W P.subtype) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  have h3 := Subalgebra.mapOfCompatibleSMul_injective_of_fractionRing (A := A) (K := k) V W
  have h : (latticeTensorMap (k := k) P Q : P ⊗[A] Q → V ⊗[k] W) =
      (TensorProduct.mapOfCompatibleSMul k A A V W) ∘ (LinearMap.rTensor W P.subtype) ∘
        (LinearMap.lTensor P Q.subtype) := by
    ext t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy, Function.comp_apply]
  rw [h]
  exact h3.comp (h2.comp h1)

/-- Over a Dedekind domain `A` with field of fractions `k`, the tensor product over `A` of two
`A`-submodules `P`, `Q` of vector spaces over `k` is the span of the tensors `x ⊗ y`, `x` in
`P`, `y` in `Q`, in the tensor product of the vector spaces. -/
noncomputable def latticeTensorEquiv :
    P ⊗[A] Q ≃ₗ[A]
      ↥(Submodule.span A (Set.image2 (fun x y => x ⊗ₜ[k] y) (P : Set V) (Q : Set W))) :=
  (LinearEquiv.ofInjective (latticeTensorMap (k := k) P Q)
    (latticeTensorMap_injective P Q)).trans (LinearEquiv.ofEq _ _ (range_latticeTensorMap P Q))

end LatticeTensor

end Tilting
