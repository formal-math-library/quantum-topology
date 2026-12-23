/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.BimoduleTensor

/-!
# The tensor product of bimodules as an action

The tensor product `X ⊗_B Y` of an `A`-`B`-bimodule and a `B`-`C`-bimodule makes the
`A`-`A`-bimodules act on the `A`-`C`-bimodules.  Beside the pentagon and the triangle identity of
`Canon/Lemmas/Subfactor/BimoduleTensor.lean`, the laws of an action need the compatibility of the
left unit isomorphism with the associativity isomorphism and the two whiskering rules; they are
proved here on classes of pure tensors.

## Main results

* `Subfactor.bimodTensor.map_leftUnitorHom`: `λ_X ⊗ Y = α ≫ λ_{X ⊗ Y}`.
* `Subfactor.bimodTensor.map_map_id_right`, `Subfactor.bimodTensor.map_map_id_left`: a map
  tensored with identities on both sides passes through the associativity isomorphism.
* `Subfactor.algBimod.absorbIso`: `A_σ ⊗_A R ≅ R` for an automorphism `σ` of `A` that a unit of
  `R` implements.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe w u

namespace Subfactor

namespace bimodTensor

variable {k : Type w} [CommRing k] {A B C D : Type u} [Ring A] [Ring B] [Ring C] [Ring D]
  [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]

/-- The left unit map of `X`, tensored with `Y`, is the associativity map followed by the left
unit map of `X ⊗_B Y`. -/
theorem map_leftUnitorHom (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)) :
    map (leftUnitorHom X) (𝟙 Y) =
      assocHom (regularBimod k A) X Y ≫ leftUnitorHom (bimodTensor X Y) := by
  refine hom_ext₃ (regularBimod k A) X Y fun a x y => ?_
  simp [left_smul_tmul]

/-- A map in the middle factor, tensored with identities, passes through the associativity
isomorphisms. -/
theorem map_map_id_right (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) {Y Y' : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)}
    (f : Y ⟶ Y') (Z : ModuleCat.{u} (C ⊗[k] Dᵐᵒᵖ)) :
    map (map (𝟙 X) f) (𝟙 Z) =
      assocHom X Y Z ≫ map (𝟙 X) (map f (𝟙 Z)) ≫ assocInv X Y' Z := by
  rw [← Category.assoc, ← assocHom_naturality]
  exact ((Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) (assocIso X Y' Z).hom_inv_id.symm)).trans (Category.assoc _ _ _).symm |>.trans
    (Category.assoc _ _ _)

/-- A map in the first factor, tensored with identities, passes through the associativity
isomorphisms. -/
theorem map_map_id_left {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} (f : X ⟶ X')
    (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)) (Z : ModuleCat.{u} (C ⊗[k] Dᵐᵒᵖ)) :
    map (map f (𝟙 Y)) (𝟙 Z) =
      assocHom X Y Z ≫ map f (𝟙 (bimodTensor Y Z)) ≫ assocInv X' Y Z := by
  have h := assocHom_naturality f (𝟙 Y) (𝟙 Z)
  rw [map_id] at h
  rw [← Category.assoc, ← h]
  exact ((Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) (assocIso X' Y Z).hom_inv_id.symm)).trans (Category.assoc _ _ _).symm |>.trans
    (Category.assoc _ _ _)

end bimodTensor

section Absorb

variable {k : Type w} [CommRing k] {A R : Type u} [Ring A] [Ring R] [Algebra k A] [Algebra k R]

/-- In `A_σ ⊗_A R` a factor moves across the tensor sign through `σ`. Here `A_σ` is `A` as a
bimodule over itself with the right action twisted by the endomorphism `σ`, and `R` is an
`A`-`R`-bimodule along an algebra map `f : A → R`. -/
theorem algBimod.absorb_tmul (f : A →ₐ[k] R) (σ : A →ₐ[k] A) (w t : A) (s : R) :
    bimodTensor.tmul (algBimod.equiv (AlgHom.id k A) σ (w * σ t))
        (algBimod.equiv f (AlgHom.id k R) s) =
      bimodTensor.tmul (algBimod.equiv (AlgHom.id k A) σ w)
        (algBimod.equiv f (AlgHom.id k R) (f t * s)) := by
  have h1 : algBimod.equiv (AlgHom.id k A) σ (w * σ t) =
      ((1 : A) ⊗ₜ[k] op t) • algBimod.equiv (AlgHom.id k A) σ w := by
    rw [algBimod.smul_equiv, map_one (AlgHom.id k A), one_mul, MulOpposite.unop_op]
  have h2 : algBimod.equiv f (AlgHom.id k R) (f t * s) =
      (t ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • algBimod.equiv f (AlgHom.id k R) s := by
    rw [algBimod.smul_equiv, MulOpposite.unop_one, map_one (AlgHom.id k R), mul_one]
  rw [h1, h2, bimodTensor.tmul_balanced]

/-- The bilinear map `(x, y) ↦ f x * u * y` on `A_σ × R`. -/
noncomputable def algBimod.absorbAux (f : A →ₐ[k] R) (σ : A →ₐ[k] A) (u : R) :
    algBimod (AlgHom.id k A) σ →ₗ[k] algBimod f (AlgHom.id k R) →ₗ[k]
      algBimod f (AlgHom.id k R) :=
  LinearMap.mk₂ k
    (fun x y => algBimod.equiv f (AlgHom.id k R)
      (f ((algBimod.equiv (AlgHom.id k A) σ).symm x) * u *
        (algBimod.equiv f (AlgHom.id k R)).symm y))
    (fun x x' y => by rw [map_add, map_add, add_mul, add_mul, map_add])
    (fun c x y => by
      rw [algBimod.equiv_symm_base_smul, map_smul, smul_mul_assoc, smul_mul_assoc,
        algBimod.equiv_base_smul])
    (fun x y y' => by rw [map_add, mul_add, map_add])
    (fun c x y => by
      rw [algBimod.equiv_symm_base_smul, mul_smul_comm, algBimod.equiv_base_smul])

/-- The value of `algBimod.absorbAux f σ u x y`: the product of the image of `x` under `f`, the
element `u` and `y`. -/
@[simp] theorem algBimod.absorbAux_apply (f : A →ₐ[k] R) (σ : A →ₐ[k] A) (u : R)
    (x : algBimod (AlgHom.id k A) σ) (y : algBimod f (AlgHom.id k R)) :
    algBimod.absorbAux f σ u x y = algBimod.equiv f (AlgHom.id k R)
      (f ((algBimod.equiv (AlgHom.id k A) σ).symm x) * u *
        (algBimod.equiv f (AlgHom.id k R)).symm y) := rfl

/-- The map `A_σ ⊗_A R ⟶ R`, `[x ⊗ y] ↦ f x * u * y`, for an element `u` of `R` with
`u * f a = f (σ a) * u`. -/
noncomputable def algBimod.absorbHom (f : A →ₐ[k] R) (σ : A →ₐ[k] A) (u : R)
    (hu : ∀ a : A, u * f a = f (σ a) * u) :
    bimodTensor (algBimod (AlgHom.id k A) σ) (algBimod f (AlgHom.id k R)) ⟶
      algBimod f (AlgHom.id k R) :=
  bimodTensor.homMk (bimodTensor.liftK (algBimod.absorbAux f σ u) (fun x b y => by
      simp only [algBimod.absorbAux_apply, algBimod.equiv_symm_smul, one_mul,
        MulOpposite.unop_op, MulOpposite.unop_one, map_one, mul_one, map_mul]
      rw [mul_assoc (f _) (f (σ b)) u, ← hu b]
      simp only [mul_assoc]))
    (fun a c x y => by
      simp only [bimodTensor.liftK_tmul, algBimod.absorbAux_apply, algBimod.equiv_symm_smul,
        algBimod.smul_equiv, AlgHom.id_apply, one_mul, MulOpposite.unop_one, map_one, mul_one,
        map_mul, mul_assoc])

/-- On a pure tensor of `x` and `y`, the morphism `algBimod.absorbHom f σ u hu` is the product of
the image of `x` under `f`, the element `u` and `y`. -/
@[simp] theorem algBimod.absorbHom_tmul (f : A →ₐ[k] R) (σ : A →ₐ[k] A) (u : R)
    (hu : ∀ a : A, u * f a = f (σ a) * u) (x : algBimod (AlgHom.id k A) σ)
    (y : algBimod f (AlgHom.id k R)) :
    (algBimod.absorbHom f σ u hu).hom (bimodTensor.tmul x y) =
      algBimod.equiv f (AlgHom.id k R)
        (f ((algBimod.equiv (AlgHom.id k A) σ).symm x) * u *
          (algBimod.equiv f (AlgHom.id k R)).symm y) := by
  simp [algBimod.absorbHom]

/-- The map `R ⟶ A_σ ⊗_A R`, `z ↦ [1 ⊗ v z]`, for an automorphism `σ` of `A` and an element `v`
of `R` with `v * f (σ a) = f a * v`. -/
noncomputable def algBimod.absorbInv (f : A →ₐ[k] R) (σ : A ≃ₐ[k] A) (v : R)
    (hv : ∀ a : A, v * f (σ a) = f a * v) :
    algBimod f (AlgHom.id k R) ⟶
      bimodTensor (algBimod (AlgHom.id k A) (σ : A →ₐ[k] A)) (algBimod f (AlgHom.id k R)) :=
  bimodTensor.homOfPure
    (AddMonoidHom.mk' (fun z => bimodTensor.tmul
        (algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A) 1)
        (algBimod.equiv f (AlgHom.id k R) (v * (algBimod.equiv f (AlgHom.id k R)).symm z)))
      (fun z z' => by rw [map_add, mul_add, map_add, bimodTensor.tmul_add]))
    (fun a b z => by
      simp only [AddMonoidHom.mk'_apply]
      have h := algBimod.absorb_tmul f (σ : A →ₐ[k] A) 1 (σ.symm a)
        (v * (algBimod.equiv f (AlgHom.id k R)).symm z * b.unop)
      rw [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, one_mul] at h
      have h' := hv (σ.symm a)
      rw [AlgEquiv.apply_symm_apply] at h'
      have e : v * (f a * (algBimod.equiv f (AlgHom.id k R)).symm z * b.unop) =
          f (σ.symm a) * (v * (algBimod.equiv f (AlgHom.id k R)).symm z * b.unop) := by
        rw [← mul_assoc, ← mul_assoc, h']
        simp only [mul_assoc]
      rw [bimodTensor.smul_tmul, algBimod.equiv_symm_smul, algBimod.smul_equiv,
        algBimod.smul_equiv, MulOpposite.unop_one, map_one (σ : A →ₐ[k] A), mul_one,
        map_one f, one_mul, AlgHom.id_apply, AlgHom.id_apply, mul_one, h, e, ← mul_assoc])

/-- The morphism `algBimod.absorbInv f σ v hv` sends `z` to the pure tensor of the unit with `v *
z`. -/
@[simp] theorem algBimod.absorbInv_apply (f : A →ₐ[k] R) (σ : A ≃ₐ[k] A) (v : R)
    (hv : ∀ a : A, v * f (σ a) = f a * v) (z : algBimod f (AlgHom.id k R)) :
    (algBimod.absorbInv f σ v hv).hom z = bimodTensor.tmul
      (algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A) 1)
      (algBimod.equiv f (AlgHom.id k R) (v * (algBimod.equiv f (AlgHom.id k R)).symm z)) :=
  rfl

/-- A twist by an automorphism that a unit of `R` implements is absorbed by `R`. Let `σ` be an
automorphism of `A` and `u` a unit of `R` with `u * f a = f (σ a) * u` for all `a`. Then
`A_σ ⊗_A R` is isomorphic to `R` as an `A`-`R`-bimodule, by `[x ⊗ y] ↦ f x * u * y`. -/
noncomputable def algBimod.absorbIso (f : A →ₐ[k] R) (σ : A ≃ₐ[k] A) (u : Rˣ)
    (hu : ∀ a : A, (u : R) * f a = f ((σ : A →ₐ[k] A) a) * u) :
    bimodTensor (algBimod (AlgHom.id k A) (σ : A →ₐ[k] A)) (algBimod f (AlgHom.id k R)) ≅
      algBimod f (AlgHom.id k R) where
  hom := algBimod.absorbHom f (σ : A →ₐ[k] A) u hu
  inv := algBimod.absorbInv f σ (↑u⁻¹ : R) (fun a => by
    have h : (u : R) * f a = f (σ a) * u := hu a
    calc (↑u⁻¹ : R) * f (σ a) = ↑u⁻¹ * (f (σ a) * u) * ↑u⁻¹ := by
          rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      _ = f a * ↑u⁻¹ := by rw [← h, ← mul_assoc, Units.inv_mul, one_mul])
  hom_inv_id := bimodTensor.hom_ext fun x y => by
    obtain ⟨x, rfl⟩ := (algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A)).surjective x
    obtain ⟨y, rfl⟩ := (algBimod.equiv f (AlgHom.id k R)).surjective y
    have h := algBimod.absorb_tmul f (σ : A →ₐ[k] A) 1 (σ.symm x) y
    rw [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, one_mul] at h
    have h' : (↑u⁻¹ : R) * (f x * u * y) = f (σ.symm x) * y := by
      have h2 : (u : R) * f (σ.symm x) = f (σ (σ.symm x)) * u := hu (σ.symm x)
      rw [AlgEquiv.apply_symm_apply] at h2
      rw [← h2, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, algBimod.absorbHom_tmul,
      algBimod.absorbInv_apply, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply, h', ← h, ModuleCat.hom_id, LinearMap.id_apply]
  inv_hom_id := by
    ext z
    obtain ⟨z, rfl⟩ := (algBimod.equiv f (AlgHom.id k R)).surjective z
    simp

end Absorb

end Subfactor
