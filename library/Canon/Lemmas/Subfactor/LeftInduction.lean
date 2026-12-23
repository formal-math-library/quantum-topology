import Canon.Lemmas.Subfactor.BimoduleInduction

/-!
# Induction and restriction of bimodules on the left

Let `g : C → A` be a map of algebras over a commutative ring `k`. Tensoring a `C`-`B`-bimodule
`X` on the left with the algebra `A`, seen as an `A`-`C`-bimodule, induces the `A`-`B`-bimodule
`A ⊗_C X`; tensoring an `A`-`B`-bimodule `W` with `A`, seen as a `C`-`A`-bimodule, restricts
its left action to `C`. This file proves that induction is left adjoint to restriction.

## Main definitions

* `Subfactor.bimodTensor.restrictLeftIso`: `A ⊗_A W ≅ W` with the left action restricted
  along `g`.
* `Subfactor.bimodTensor.induceLeftEquiv`: the morphisms `A ⊗_C X ⟶ W` of `A`-`B`-bimodules
  correspond to the morphisms `X ⟶ W` of `C`-`B`-bimodules.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe w u

namespace Subfactor

variable {k : Type w} [CommRing k]

namespace bimodTensor

variable {A B C : Type u} [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B] [Algebra k C]

section RestrictLeft

variable (g : C →ₐ[k] A) (W : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ))

/-- The bilinear map `(a, w) ↦ a w` on `A × W`, with `A` a `C`-`A`-bimodule along `g`. -/
noncomputable def restrictLeftAux :
    algBimod g (AlgHom.id k A) →ₗ[k] W →ₗ[k] (restrictBimod g (AlgHom.id k B)).obj W :=
  LinearMap.mk₂ k
    (fun a w => restrictBimod.equiv g (AlgHom.id k B) W
      (((algBimod.equiv g (AlgHom.id k A)).symm a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • w))
    (fun a a' w => by rw [_root_.map_add, TensorProduct.add_tmul, add_smul, map_add])
    (fun c a w => by
      rw [algBimod.equiv_symm_base_smul, ← TensorProduct.smul_tmul', smul_assoc,
        restrictBimod.equiv_base_smul])
    (fun a w w' => by rw [smul_add, map_add])
    (fun c a w => by rw [smul_comm, restrictBimod.equiv_base_smul])

/-- The value of `restrictLeftAux g W a w`: the element `a` of the algebra bimodule acts on `w` from
the left. -/
@[simp] theorem restrictLeftAux_apply (a : algBimod g (AlgHom.id k A)) (w : W) :
    restrictLeftAux g W a w = restrictBimod.equiv g (AlgHom.id k B) W
      (((algBimod.equiv g (AlgHom.id k A)).symm a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • w) := rfl

/-- The map `A ⊗_A W ⟶ W`, `[a ⊗ w] ↦ a w`, where `A` is a `C`-`A`-bimodule along `g` and the
left action on the target is restricted along `g`. -/
noncomputable def restrictLeftHom :
    bimodTensor (algBimod g (AlgHom.id k A)) W ⟶ (restrictBimod g (AlgHom.id k B)).obj W :=
  homMk (liftK (restrictLeftAux g W) (fun a a' w => by
      rw [restrictLeftAux_apply, restrictLeftAux_apply, algBimod.equiv_symm_smul,
        map_one g, one_mul, MulOpposite.unop_op, AlgHom.id_apply, ← mul_smul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]))
    (fun c b a w => by
      rw [liftK_tmul, liftK_tmul, restrictLeftAux_apply, restrictLeftAux_apply,
        algBimod.equiv_symm_smul, MulOpposite.unop_one, map_one (AlgHom.id k A), mul_one,
        restrictBimod.smul_equiv, ← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, AlgHom.id_apply,
        MulOpposite.op_unop, mul_one])

/-- On a pure tensor, `restrictLeftHom g W` lets the first factor act on the second from the left.
-/
@[simp] theorem restrictLeftHom_tmul (a : algBimod g (AlgHom.id k A)) (w : W) :
    (restrictLeftHom g W).hom (tmul a w) = restrictBimod.equiv g (AlgHom.id k B) W
      (((algBimod.equiv g (AlgHom.id k A)).symm a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • w) := by
  simp [restrictLeftHom]

/-- In the tensor product with the algebra bimodule, an element `a` moves from the first factor to
the left action on the second. -/
theorem tmul_algBimod_left (a : A) (w : W) :
    tmul (algBimod.equiv g (AlgHom.id k A) a) w =
      tmul (algBimod.equiv g (AlgHom.id k A) 1) ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • w) := by
  rw [← tmul_balanced, algBimod.smul_equiv, map_one g, one_mul, one_mul, MulOpposite.unop_op,
    AlgHom.id_apply]

/-- The map `W ⟶ A ⊗_A W`, `w ↦ [1 ⊗ w]`. -/
noncomputable def restrictLeftInv :
    (restrictBimod g (AlgHom.id k B)).obj W ⟶ bimodTensor (algBimod g (AlgHom.id k A)) W :=
  homOfPure
    (AddMonoidHom.mk' (fun w => tmul (algBimod.equiv g (AlgHom.id k A) 1)
        ((restrictBimod.equiv g (AlgHom.id k B) W).symm w))
      (fun w w' => by rw [map_add, tmul_add]))
    (fun c b w => by
      simp only [AddMonoidHom.mk'_apply]
      rw [smul_tmul, algBimod.smul_equiv, MulOpposite.unop_one, map_one (AlgHom.id k A),
        mul_one, mul_one, tmul_algBimod_left g W (g c), ← mul_smul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, restrictBimod.equiv_symm_smul,
        AlgHom.id_apply, MulOpposite.op_unop])

/-- The morphism `restrictLeftInv g W` sends `w` to the pure tensor of the unit with `w`. -/
@[simp] theorem restrictLeftInv_apply (w : (restrictBimod g (AlgHom.id k B)).obj W) :
    (restrictLeftInv g W).hom w = tmul (algBimod.equiv g (AlgHom.id k A) 1)
      ((restrictBimod.equiv g (AlgHom.id k B) W).symm w) := rfl

/-- Tensoring with the algebra `A`, seen as a `C`-`A`-bimodule along `g : C → A`, restricts the
left action along `g`: `A ⊗_A W ≅ W`, `[a ⊗ w] ↦ a w`. -/
noncomputable def restrictLeftIso :
    bimodTensor (algBimod g (AlgHom.id k A)) W ≅ (restrictBimod g (AlgHom.id k B)).obj W where
  hom := restrictLeftHom g W
  inv := restrictLeftInv g W
  hom_inv_id := hom_ext fun a w => by
    obtain ⟨a, rfl⟩ := (algBimod.equiv g (AlgHom.id k A)).surjective a
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, restrictLeftHom_tmul, restrictLeftInv_apply,
      AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, ← tmul_algBimod_left,
      ModuleCat.hom_id, LinearMap.id_apply]
  inv_hom_id := by
    ext w
    obtain ⟨w, rfl⟩ := (restrictBimod.equiv g (AlgHom.id k B) W).surjective w
    simp [← Algebra.TensorProduct.one_def]

end RestrictLeft

section Induce

variable (g : C →ₐ[k] A) (X : ModuleCat.{u} (C ⊗[k] Bᵐᵒᵖ)) (W : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ))

/-- The morphism `X ⟶ W` of `C`-`B`-bimodules, `x ↦ φ [1 ⊗ x]`, that a morphism
`φ : A ⊗_C X ⟶ W` of `A`-`B`-bimodules induces. -/
noncomputable def induceLeftRestrict (φ : bimodTensor (algBimod (AlgHom.id k A) g) X ⟶ W) :
    X ⟶ (restrictBimod g (AlgHom.id k B)).obj W :=
  homOfPure
    (AddMonoidHom.mk' (fun x => restrictBimod.equiv g (AlgHom.id k B) W
        (φ.hom (tmul (algBimod.equiv (AlgHom.id k A) g 1) x)))
      (fun x x' => by rw [tmul_add, map_add, map_add]))
    (fun c b x => by
      simp only [AddMonoidHom.mk'_apply]
      have h1 : (c ⊗ₜ[k] b) • x = (c ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (((1 : C) ⊗ₜ[k] b) • x) := by
        rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [restrictBimod.smul_equiv, ← map_smul, smul_tmul, algBimod.smul_equiv, h1,
        ← tmul_balanced, algBimod.smul_equiv, MulOpposite.unop_one, map_one g, mul_one,
        mul_one, map_one (AlgHom.id k A), one_mul, MulOpposite.unop_op,
        AlgHom.id_apply, AlgHom.id_apply, MulOpposite.op_unop, mul_one])

/-- The morphism `induceLeftRestrict g X W φ` evaluates `φ` at the pure tensors whose first factor
is the unit. -/
theorem induceLeftRestrict_apply (φ : bimodTensor (algBimod (AlgHom.id k A) g) X ⟶ W) (x : X) :
    (induceLeftRestrict g X W φ).hom x = restrictBimod.equiv g (AlgHom.id k B) W
      (φ.hom (tmul (algBimod.equiv (AlgHom.id k A) g 1) x)) := rfl

/-- The bilinear map `(a, x) ↦ a ψ(x)` on `A × X`. -/
noncomputable def induceLeftAux (ψ : X ⟶ (restrictBimod g (AlgHom.id k B)).obj W) :
    algBimod (AlgHom.id k A) g →ₗ[k] X →ₗ[k] W :=
  LinearMap.mk₂ k
    (fun a x => ((algBimod.equiv (AlgHom.id k A) g).symm a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) •
      (restrictBimod.equiv g (AlgHom.id k B) W).symm (ψ.hom x))
    (fun a a' x => by rw [_root_.map_add, TensorProduct.add_tmul, add_smul])
    (fun c a x => by rw [algBimod.equiv_symm_base_smul, ← TensorProduct.smul_tmul', smul_assoc])
    (fun a x x' => by rw [map_add, map_add, smul_add])
    (fun c a x => by
      rw [LinearMap.map_smul_of_tower, restrictBimod.equiv_symm_base_smul, smul_comm])

/-- The value of `induceLeftAux g X W ψ a x`: the element `a` acts from the left on the image of `x`
under `ψ`. -/
@[simp] theorem induceLeftAux_apply (ψ : X ⟶ (restrictBimod g (AlgHom.id k B)).obj W)
    (a : algBimod (AlgHom.id k A) g) (x : X) :
    induceLeftAux g X W ψ a x = ((algBimod.equiv (AlgHom.id k A) g).symm a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) •
      (restrictBimod.equiv g (AlgHom.id k B) W).symm (ψ.hom x) := rfl

/-- The morphism `A ⊗_C X ⟶ W` of `A`-`B`-bimodules, `[a ⊗ x] ↦ a ψ(x)`, that a morphism
`ψ : X ⟶ W` of `C`-`B`-bimodules induces. -/
noncomputable def induceLeft (ψ : X ⟶ (restrictBimod g (AlgHom.id k B)).obj W) :
    bimodTensor (algBimod (AlgHom.id k A) g) X ⟶ W :=
  homMk (liftK (induceLeftAux g X W ψ) (fun a c x => by
      rw [induceLeftAux_apply, induceLeftAux_apply, algBimod.equiv_symm_smul,
        map_one (AlgHom.id k A), one_mul, MulOpposite.unop_op, map_smul,
        restrictBimod.equiv_symm_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        MulOpposite.unop_one, map_one (AlgHom.id k B), MulOpposite.op_one, mul_one]))
    (fun a b a' x => by
      rw [liftK_tmul, liftK_tmul, induceLeftAux_apply, induceLeftAux_apply,
        algBimod.equiv_symm_smul, MulOpposite.unop_one, map_one g, mul_one, map_smul,
        restrictBimod.equiv_symm_smul, ← mul_smul, ← mul_smul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, map_one g,
        mul_one, one_mul, mul_one, AlgHom.id_apply, AlgHom.id_apply, MulOpposite.op_unop])

/-- On a pure tensor of `a` and `x`, the morphism `induceLeft g X W ψ` lets `a` act from the left on
the image of `x` under `ψ`. -/
@[simp] theorem induceLeft_tmul (ψ : X ⟶ (restrictBimod g (AlgHom.id k B)).obj W)
    (a : algBimod (AlgHom.id k A) g) (x : X) :
    (induceLeft g X W ψ).hom (tmul a x) =
      ((algBimod.equiv (AlgHom.id k A) g).symm a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) •
        (restrictBimod.equiv g (AlgHom.id k B) W).symm (ψ.hom x) := by
  simp [induceLeft]

/-- **Induction is left adjoint to restriction.** For a map `g : C → A` of algebras, a
`C`-`B`-bimodule `X` and an `A`-`B`-bimodule `W`, the morphisms `A ⊗_C X ⟶ W` of
`A`-`B`-bimodules correspond to the morphisms `X ⟶ W` of `C`-`B`-bimodules: `φ` corresponds to
`x ↦ φ [1 ⊗ x]`. -/
noncomputable def induceLeftEquiv :
    (bimodTensor (algBimod (AlgHom.id k A) g) X ⟶ W) ≃ₗ[k]
      (X ⟶ (restrictBimod g (AlgHom.id k B)).obj W) where
  toFun := induceLeftRestrict g X W
  map_add' φ φ' := by
    ext x
    rfl
  map_smul' c φ := by
    ext x
    rw [RingHom.id_apply, ModuleCat.hom_smul, LinearMap.smul_apply, induceLeftRestrict_apply,
      induceLeftRestrict_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
      restrictBimod.equiv_base_smul]
  invFun := induceLeft g X W
  left_inv φ := hom_ext fun a x => by
    obtain ⟨a, rfl⟩ := (algBimod.equiv (AlgHom.id k A) g).surjective a
    rw [induceLeft_tmul, induceLeftRestrict_apply, AddEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply, ← map_smul, smul_tmul, algBimod.smul_equiv,
      MulOpposite.unop_one, map_one g, mul_one, mul_one, AlgHom.id_apply,
      ← Algebra.TensorProduct.one_def, one_smul]
  right_inv ψ := by
    ext x
    rw [induceLeftRestrict_apply, induceLeft_tmul, AddEquiv.symm_apply_apply,
      ← Algebra.TensorProduct.one_def, one_smul, AddEquiv.apply_symm_apply]

end Induce

end bimodTensor

end Subfactor
