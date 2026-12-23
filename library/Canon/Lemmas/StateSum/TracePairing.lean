/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.SphericalTrace
import Canon.Lemmas.TensorCat.PointedCharacter
import Canon.Lemmas.TensorCat.SphericalExamples
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Trace pairings and their products

Two linear maps `T₁ : V₁ → W₁*` and `T₂ : V₂ → W₂*` into dual spaces, that is, two pairings,
give the product pairing `V₁ ⊗ V₂ → (W₁ ⊗ W₂)*`, which multiplies the values of the two
pairings.  Over a field and for finite-dimensional `W₁` and `W₂`, the product pairing is
bijective when `T₁` and `T₂` are, and conversely when `V₁ ⊗ V₂` is not zero.  In a linear
category with a family of linear forms on endomorphisms, the pairings in question are the trace
pairings `(x, y) ↦ tr (x ≫ y)`.

The second part gives two general properties of the trace of an additive spherical category: it
vanishes exactly when the left trace does, and it is cyclic.

The third part is about the pointed category of an abelian group over a field.  There a space
of morphisms is spanned by the morphism of scalar one when the degrees of the two objects agree,
and is zero otherwise.  A pairing between `x ⟶ y` and `y ⟶ x` that multiplies the scalars of the
two morphisms and a nonzero constant is therefore perfect, and the inverse of a product of two
such pairings is computed by one value of the linear form.  The trace of an additive spherical
pivotal structure is of this kind: it multiplies the scalar of an endomorphism by the scalar of
the inverse pivotal isomorphism.
-/

open scoped TensorProduct

universe w v u

namespace StateSum

variable {k : Type*} [Field k] {V₁ V₂ W₁ W₂ : Type*} [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂] [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
  (T₁ : V₁ →ₗ[k] Module.Dual k W₁) (T₂ : V₂ →ₗ[k] Module.Dual k W₂)

/-- The product of two pairings on a sum of pure tensors, evaluated on a pure tensor, is the sum
of the products of the values of the two pairings. -/
theorem dualDistrib_map_sum_tmul {ι : Type*} (s : Finset ι) (v : ι → V₁) (w : ι → V₂) (x : W₁)
    (y : W₂) :
    (TensorProduct.dualDistrib k W₁ W₂ ∘ₗ TensorProduct.map T₁ T₂) (∑ i ∈ s, v i ⊗ₜ[k] w i)
        (x ⊗ₜ[k] y) = ∑ i ∈ s, T₁ (v i) x * T₂ (w i) y := by
  simp [TensorProduct.dualDistrib_apply]

/-- A linear form on a tensor product is the image of a sum of pure tensors under the product
of two pairings exactly when its values on pure tensors are the sums of the products of the
values of the two pairings. -/
theorem dualDistrib_map_sum_tmul_eq_iff {ι : Type*} (s : Finset ι) (v : ι → V₁) (w : ι → V₂)
    (φ : Module.Dual k (W₁ ⊗[k] W₂)) :
    (TensorProduct.dualDistrib k W₁ W₂ ∘ₗ TensorProduct.map T₁ T₂) (∑ i ∈ s, v i ⊗ₜ[k] w i) = φ ↔
      ∀ (x : W₁) (y : W₂), ∑ i ∈ s, T₁ (v i) x * T₂ (w i) y = φ (x ⊗ₜ[k] y) := by
  constructor
  · intro h x y
    rw [← h, dualDistrib_map_sum_tmul]
  · intro h
    refine TensorProduct.ext' fun x y => ?_
    rw [dualDistrib_map_sum_tmul, h]

/-- The product of two bijective pairings of finite-dimensional spaces is bijective. -/
theorem dualDistrib_map_bijective [Module.Finite k W₁] [Module.Finite k W₂]
    (h₁ : Function.Bijective T₁) (h₂ : Function.Bijective T₂) :
    Function.Bijective (TensorProduct.dualDistrib k W₁ W₂ ∘ₗ TensorProduct.map T₁ T₂) :=
  ((TensorProduct.congr (LinearEquiv.ofBijective T₁ h₁) (LinearEquiv.ofBijective T₂ h₂)).trans
    (TensorProduct.dualDistribEquiv k W₁ W₂)).bijective

/-- Over a field, a pure tensor `v ⊗ w` with `w ≠ 0` vanishes only if `v = 0`. -/
theorem eq_zero_of_tmul_eq_zero_left {v : V₁} {w : V₂} (hw : w ≠ 0) (h : v ⊗ₜ[k] w = 0) :
    v = 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k V₂, φ w ≠ 0 := by
    by_contra hcon
    exact hw ((Module.forall_dual_apply_eq_zero_iff k w).1 fun φ => by
      by_contra hφ
      exact hcon ⟨φ, hφ⟩)
  have h1 := congrArg (fun z => TensorProduct.rid k V₁ (LinearMap.lTensor V₁ φ z)) h
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at h1
  exact (smul_eq_zero.1 h1).resolve_left hφ

/-- Over a field, a pure tensor `v ⊗ w` with `v ≠ 0` vanishes only if `w = 0`. -/
theorem eq_zero_of_tmul_eq_zero_right {v : V₁} {w : V₂} (hv : v ≠ 0) (h : v ⊗ₜ[k] w = 0) :
    w = 0 := by
  refine eq_zero_of_tmul_eq_zero_left (k := k) hv ?_
  have h1 := congrArg (TensorProduct.comm k V₁ V₂) h
  simpa using h1

/-- If the product of two pairings of finite-dimensional spaces is bijective and the tensor
product of their sources is not zero, then both pairings are bijective. -/
theorem bijective_of_dualDistrib_map_bijective [Module.Finite k V₁] [Module.Finite k V₂]
    [Module.Finite k W₁] [Module.Finite k W₂] [Nontrivial (V₁ ⊗[k] V₂)]
    (h : Function.Bijective (TensorProduct.dualDistrib k W₁ W₂ ∘ₗ TensorProduct.map T₁ T₂)) :
    Function.Bijective T₁ ∧ Function.Bijective T₂ := by
  have hmap : Function.Bijective (TensorProduct.map T₁ T₂) := by
    have h2 : Function.Bijective
        ((TensorProduct.dualDistribEquiv k W₁ W₂) ∘ (TensorProduct.map T₁ T₂)) := h
    exact (Function.Bijective.of_comp_iff' (TensorProduct.dualDistribEquiv k W₁ W₂).bijective
      _).1 h2
  have hV₁ : Nontrivial V₁ := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    exact not_subsingleton (V₁ ⊗[k] V₂) inferInstance
  have hV₂ : Nontrivial V₂ := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    exact not_subsingleton (V₁ ⊗[k] V₂) inferInstance
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V₁)
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : V₂)
  have hi₁ : Function.Injective T₁ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    refine eq_zero_of_tmul_eq_zero_left hw₀ (hmap.1 ?_)
    rw [TensorProduct.map_tmul, hv, TensorProduct.zero_tmul, map_zero]
  have hi₂ : Function.Injective T₂ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    refine eq_zero_of_tmul_eq_zero_right hv₀ (hmap.1 ?_)
    rw [TensorProduct.map_tmul, hw, TensorProduct.tmul_zero, map_zero]
  have hle₁ : Module.finrank k V₁ ≤ Module.finrank k W₁ :=
    (LinearMap.finrank_le_finrank_of_injective hi₁).trans_eq Subspace.dual_finrank_eq
  have hle₂ : Module.finrank k V₂ ≤ Module.finrank k W₂ :=
    (LinearMap.finrank_le_finrank_of_injective hi₂).trans_eq Subspace.dual_finrank_eq
  have hpos₁ : 0 < Module.finrank k V₁ := Module.finrank_pos
  have hpos₂ : 0 < Module.finrank k V₂ := Module.finrank_pos
  have hmul : Module.finrank k V₁ * Module.finrank k V₂ =
      Module.finrank k W₁ * Module.finrank k W₂ := by
    have h3 := (LinearEquiv.ofBijective _ hmap).finrank_eq
    rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Subspace.dual_finrank_eq,
      Subspace.dual_finrank_eq] at h3
    exact h3
  have he₁ : Module.finrank k V₁ = Module.finrank k W₁ := by nlinarith
  have he₂ : Module.finrank k V₂ = Module.finrank k W₂ := by nlinarith
  refine ⟨⟨hi₁, ?_⟩, ⟨hi₂, ?_⟩⟩
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (he₁.trans Subspace.dual_finrank_eq.symm)).1 hi₁
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (he₂.trans Subspace.dual_finrank_eq.symm)).1 hi₂

/-- In a linear category with a family `tr` of linear forms on endomorphisms, the pairing
`(x, y) ↦ tr (x ≫ y)` of the morphisms `X ⟶ Y` with the morphisms `Y ⟶ X` is bijective, as a map
into the dual space, exactly when every linear form on `Y ⟶ X` is `y ↦ tr (x ≫ y)` for a unique
morphism `x : X ⟶ Y`. -/
theorem bijective_compr₂_comp_iff {C : Type*} [CategoryTheory.Category C]
    [CategoryTheory.Preadditive C] [CategoryTheory.Linear k C]
    (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) (X Y : C) :
    Function.Bijective ((CategoryTheory.Linear.comp X Y X).compr₂ (tr X)) ↔
      ∀ φ : Module.Dual k (Y ⟶ X), ∃! x : X ⟶ Y, ∀ y : Y ⟶ X,
        tr X (CategoryTheory.CategoryStruct.comp x y) = φ y := by
  rw [Function.bijective_iff_existsUnique]
  refine forall_congr' fun φ => ?_
  have h : ∀ x : X ⟶ Y, (CategoryTheory.Linear.comp X Y X).compr₂ (tr X) x = φ ↔
      ∀ y : Y ⟶ X, tr X (CategoryTheory.CategoryStruct.comp x y) = φ y := fun x =>
    ⟨fun h y => by rw [← h]; rfl, fun h => LinearMap.ext h⟩
  exact existsUnique_congr h

end StateSum

namespace StateSum

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- The trace of an endomorphism in an additive spherical category vanishes exactly when its
left trace does. -/
theorem sphericalTrace_eq_zero_iff {X : C} (f : X ⟶ X) :
    sphericalTrace k X f = 0 ↔ PivotalCategoryB.leftTrace f = 0 :=
  (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
    (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C))).symm.map_eq_zero_iff

/-- The trace of an additive spherical category is cyclic: the traces of `f ≫ g` and of
`g ≫ f` agree. -/
theorem sphericalTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    sphericalTrace k X (f ≫ g) = sphericalTrace k Y (g ≫ f) :=
  congrArg (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
    (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C))).symm
    (PivotalCategoryB.leftTrace_comp_comm f g)

end StateSum

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory
open scoped TensorProduct

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {c : Bicharacter G k}

/-- A morphism between objects of the same degree is its scalar times the morphism of scalar
one. -/
theorem eq_scalar_smul_ofScalar {x y : Pointed c} (h : x.deg = y.deg) (f : x ⟶ y) :
    f = scalar f • ofScalar 1 h :=
  hom_ext (by simp)

/-- A pure tensor of two morphisms between objects of the same degrees is the product of their
scalars times the tensor of the two morphisms of scalar one. -/
theorem tmul_eq_smul_ofScalar_tmul {x y z w : Pointed c} (h : x.deg = y.deg) (h' : z.deg = w.deg)
    (f : x ⟶ y) (g : z ⟶ w) :
    f ⊗ₜ[k] g = (scalar f * scalar g) • (ofScalar 1 h ⊗ₜ[k] ofScalar 1 h') := by
  conv_lhs => rw [eq_scalar_smul_ofScalar h f, eq_scalar_smul_ofScalar h' g]
  rw [TensorProduct.smul_tmul_smul]

/-- The tensor of two morphisms of scalar one is not zero. -/
theorem ofScalar_tmul_ofScalar_ne_zero {x y z w : Pointed c} (h : x.deg = y.deg)
    (h' : z.deg = w.deg) :
    (ofScalar 1 h ⊗ₜ[k] ofScalar 1 h' : (x ⟶ y) ⊗[k] (z ⟶ w)) ≠ 0 := by
  intro h0
  have h1 : (ofScalar 1 h : x ⟶ y) = 0 :=
    StateSum.eq_zero_of_tmul_eq_zero_left (k := k)
      (fun h2 => by simpa using congrArg scalar h2) h0
  simpa using congrArg scalar h1

/-- A pairing between `x ⟶ y` and `y ⟶ x` that multiplies the scalars of the two morphisms and
a nonzero constant is bijective, as a map into the dual space. -/
theorem bijective_of_apply_eq_mul_scalar {x y : Pointed c}
    (T : (x ⟶ y) →ₗ[k] Module.Dual k (y ⟶ x)) {r : k} (hr : r ≠ 0)
    (hT : ∀ (f : x ⟶ y) (g : y ⟶ x), T f g = r * scalar f * scalar g) :
    Function.Bijective T := by
  by_cases h : x.deg = y.deg
  · constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro f hf
      have h1 := congrArg (fun φ : Module.Dual k (y ⟶ x) => φ (ofScalar 1 h.symm)) hf
      simp only [hT, scalar_ofScalar, mul_one, LinearMap.zero_apply] at h1
      exact hom_ext ((mul_eq_zero.1 h1).resolve_left hr)
    · intro φ
      refine ⟨ofScalar (φ (ofScalar 1 h.symm) / r) h, LinearMap.ext fun g => ?_⟩
      rw [hT, scalar_ofScalar, mul_div_cancel₀ _ hr]
      conv_rhs => rw [eq_scalar_smul_ofScalar h.symm g, map_smul, smul_eq_mul, mul_comm]
  · have h1 : Subsingleton (x ⟶ y) :=
      ⟨fun f g => by rw [eq_zero_of_deg_ne f h, eq_zero_of_deg_ne g h]⟩
    have h2 : Subsingleton (y ⟶ x) :=
      ⟨fun f g => by rw [eq_zero_of_deg_ne f (Ne.symm h), eq_zero_of_deg_ne g (Ne.symm h)]⟩
    have h3 : Subsingleton (Module.Dual k (y ⟶ x)) :=
      ⟨fun φ ψ => LinearMap.ext fun g => by rw [Subsingleton.elim g 0, map_zero, map_zero]⟩
    exact ⟨fun f g _ => Subsingleton.elim f g, fun φ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- The inverse of the product of two pairings that multiply scalars and the nonzero constants
`r₁` and `r₂`: a linear form `φ` on the tensor product of `y ⟶ x` and `w ⟶ z` comes from the
tensor of the two morphisms of scalar one, times the value of `φ` on the tensor of the two
morphisms of scalar one in the other direction, divided by `r₁ * r₂`. -/
theorem symm_dualDistrib_map_apply {x y z w : Pointed c}
    (T₁ : (x ⟶ y) →ₗ[k] Module.Dual k (y ⟶ x)) (T₂ : (z ⟶ w) →ₗ[k] Module.Dual k (w ⟶ z))
    {r₁ r₂ : k} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hT₁ : ∀ (f : x ⟶ y) (g : y ⟶ x), T₁ f g = r₁ * scalar f * scalar g)
    (hT₂ : ∀ (f : z ⟶ w) (g : w ⟶ z), T₂ f g = r₂ * scalar f * scalar g)
    (h : x.deg = y.deg) (h' : z.deg = w.deg)
    (hΘ : Function.Bijective (TensorProduct.dualDistrib k (y ⟶ x) (w ⟶ z) ∘ₗ
      TensorProduct.map T₁ T₂))
    (φ : Module.Dual k ((y ⟶ x) ⊗[k] (w ⟶ z))) :
    (LinearEquiv.ofBijective _ hΘ).symm φ =
      (φ (ofScalar 1 h.symm ⊗ₜ[k] ofScalar 1 h'.symm) / (r₁ * r₂)) •
        (ofScalar 1 h ⊗ₜ[k] ofScalar 1 h') := by
  rw [LinearEquiv.symm_apply_eq]
  refine TensorProduct.ext' fun g g' => ?_
  rw [LinearEquiv.ofBijective_apply, map_smul, LinearMap.smul_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul, TensorProduct.dualDistrib_apply, hT₁, hT₂, scalar_ofScalar,
    scalar_ofScalar, tmul_eq_smul_ofScalar_tmul h.symm h'.symm g g', map_smul, smul_eq_mul,
    smul_eq_mul]
  field_simp

section Pivotal

variable [PivotalCategoryB (Pointed c)] [IsAdditiveSpherical k (Pointed c)]

/-- For an additive spherical pivotal structure on the pointed category, the trace multiplies
the scalar of an endomorphism of an object by the scalar of the inverse of the pivotal
isomorphism of the object. -/
theorem sphericalTrace_eq_scalar_mul (x : Pointed c) (f : x ⟶ x) :
    StateSum.sphericalTrace k x f =
      scalar (PivotalCategoryB.pivotalIso x).inv * scalar f := by
  have h : PivotalCategoryB.leftTrace f =
      (scalar (PivotalCategoryB.pivotalIso x).inv * scalar f) • 𝟙 (𝟙_ (Pointed c)) :=
    hom_ext (by simp [PivotalCategoryB.leftTrace])
  have h1 : StateSum.sphericalTrace k x f • 𝟙 (𝟙_ (Pointed c)) = PivotalCategoryB.leftTrace f :=
    (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ (Pointed c))))
      (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := Pointed c))).apply_symm_apply
        (PivotalCategoryB.leftTrace f)
  simpa using congrArg scalar (h1.trans h)

end Pivotal

end Pointed

end TensorCat
