import Canon.Lemmas.Subfactor.BimoduleTensor
import Mathlib.Algebra.Module.BigOperators

/-!
# Induction and restriction of bimodules

Let `g : C → B` be a map of algebras over a commutative ring `k`. Tensoring an `A`-`B`-bimodule
`V` with the algebra `B`, seen as a `B`-`C`-bimodule, restricts the right action of `V` to `C`;
tensoring an `A`-`C`-bimodule `W` with `B`, seen as a `C`-`B`-bimodule, induces a bimodule
`W ⊗_C B` over `A` and `B`. This file proves Frobenius reciprocity for these two operations when
`B` is a Frobenius extension of `C`: there are a map `E : B → C` of `C`-`C`-bimodules and finite
families `x`, `y` in `B` with `∑ i, x i * E (y i * b) = b = ∑ i, E (b * x i) * y i` for all `b`.

## Main definitions

* `Subfactor.bimodTensor.restrictRightIso`: `V ⊗_B B ≅ V` with the right action restricted
  along `g`.
* `Subfactor.bimodTensor.coinduceEquiv`: the morphisms `V ⟶ W` of `A`-`C`-bimodules correspond
  to the morphisms `V ⟶ W ⊗_C B` of `A`-`B`-bimodules.
* `Subfactor.bimodTensor.frobeniusEquiv`: Frobenius reciprocity,
  `Hom (V ⊗_B B, W) ≃ Hom (V, W ⊗_C B)`.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe w u

namespace Subfactor

variable {k : Type w} [CommRing k]

section Restrict

variable {A A' B B' : Type u} [Ring A] [Ring A'] [Ring B] [Ring B']
  [Algebra k A] [Algebra k A'] [Algebra k B] [Algebra k B']

/-- The identification of a bimodule with the underlying additive group of its restriction. -/
def restrictBimod.equiv (f : A →ₐ[k] A') (g : B →ₐ[k] B') (X : ModuleCat.{u} (A' ⊗[k] B'ᵐᵒᵖ)) :
    X ≃+ (restrictBimod f g).obj X :=
  AddEquiv.refl X

theorem restrictBimod.smul_equiv (f : A →ₐ[k] A') (g : B →ₐ[k] B')
    (X : ModuleCat.{u} (A' ⊗[k] B'ᵐᵒᵖ)) (a : A) (b : Bᵐᵒᵖ) (x : X) :
    (a ⊗ₜ[k] b) • restrictBimod.equiv f g X x =
      restrictBimod.equiv f g X ((f a ⊗ₜ[k] op (g b.unop)) • x) := rfl

theorem restrictBimod.equiv_symm_smul (f : A →ₐ[k] A') (g : B →ₐ[k] B')
    (X : ModuleCat.{u} (A' ⊗[k] B'ᵐᵒᵖ)) (a : A) (b : Bᵐᵒᵖ) (x : (restrictBimod f g).obj X) :
    (restrictBimod.equiv f g X).symm ((a ⊗ₜ[k] b) • x) =
      (f a ⊗ₜ[k] op (g b.unop)) • (restrictBimod.equiv f g X).symm x := rfl

theorem restrictBimod.equiv_base_smul (f : A →ₐ[k] A') (g : B →ₐ[k] B')
    (X : ModuleCat.{u} (A' ⊗[k] B'ᵐᵒᵖ)) (c : k) (x : X) :
    restrictBimod.equiv f g X (c • x) = c • restrictBimod.equiv f g X x := by
  rw [bimodTensor.base_smul_def (c := c) (x := restrictBimod.equiv f g X x),
    Algebra.TensorProduct.algebraMap_apply, restrictBimod.smul_equiv, AlgHom.commutes,
    MulOpposite.unop_one, map_one, MulOpposite.op_one, bimodTensor.base_smul_def (c := c) (x := x),
    Algebra.TensorProduct.algebraMap_apply]

theorem restrictBimod.equiv_symm_base_smul (f : A →ₐ[k] A') (g : B →ₐ[k] B')
    (X : ModuleCat.{u} (A' ⊗[k] B'ᵐᵒᵖ)) (c : k) (x : (restrictBimod f g).obj X) :
    (restrictBimod.equiv f g X).symm (c • x) = c • (restrictBimod.equiv f g X).symm x := by
  obtain ⟨x, rfl⟩ := (restrictBimod.equiv f g X).surjective x
  rw [← restrictBimod.equiv_base_smul, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

theorem restrictBimod.map_equiv (f : A →ₐ[k] A') (g : B →ₐ[k] B')
    {X Y : ModuleCat.{u} (A' ⊗[k] B'ᵐᵒᵖ)} (φ : X ⟶ Y) (x : X) :
    ((restrictBimod f g).map φ).hom (restrictBimod.equiv f g X x) =
      restrictBimod.equiv f g Y (φ.hom x) := rfl

end Restrict

namespace bimodTensor

variable {A B C : Type u} [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B] [Algebra k C]

section RestrictRight

variable (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (g : C →ₐ[k] B)

/-- The bilinear map `(x, b) ↦ x b` on `X × B`, with `B` a `B`-`C`-bimodule along `g`. -/
noncomputable def restrictRightAux :
    X →ₗ[k] algBimod (AlgHom.id k B) g →ₗ[k] (restrictBimod (AlgHom.id k A) g).obj X :=
  LinearMap.mk₂ k
    (fun x b => restrictBimod.equiv (AlgHom.id k A) g X
      (((1 : A) ⊗ₜ[k] op ((algBimod.equiv (AlgHom.id k B) g).symm b)) • x))
    (fun x x' b => by rw [smul_add, map_add])
    (fun c x b => by rw [smul_comm, restrictBimod.equiv_base_smul])
    (fun x b b' => by
      rw [_root_.map_add, MulOpposite.op_add, TensorProduct.tmul_add, add_smul, map_add])
    (fun c x b => by
      rw [algBimod.equiv_symm_base_smul, MulOpposite.op_smul, TensorProduct.tmul_smul,
        smul_assoc, restrictBimod.equiv_base_smul])

@[simp] theorem restrictRightAux_apply (x : X) (b : algBimod (AlgHom.id k B) g) :
    restrictRightAux X g x b = restrictBimod.equiv (AlgHom.id k A) g X
      (((1 : A) ⊗ₜ[k] op ((algBimod.equiv (AlgHom.id k B) g).symm b)) • x) := rfl

/-- The map `X ⊗_B B ⟶ X`, `[x ⊗ b] ↦ x b`, where `B` is a `B`-`C`-bimodule along `g` and the
right action on the target is restricted along `g`. -/
noncomputable def restrictRightHom :
    bimodTensor X (algBimod (AlgHom.id k B) g) ⟶ (restrictBimod (AlgHom.id k A) g).obj X :=
  homMk (liftK (restrictRightAux X g) (fun x b b' => by
      rw [restrictRightAux_apply, restrictRightAux_apply, algBimod.equiv_symm_smul,
        MulOpposite.unop_one, map_one g, mul_one, AlgHom.id_apply, ← mul_smul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← MulOpposite.op_mul]))
    (fun a c x b => by
      rw [liftK_tmul, liftK_tmul, restrictRightAux_apply, restrictRightAux_apply,
        algBimod.equiv_symm_smul, map_one (AlgHom.id k B), one_mul, restrictBimod.smul_equiv,
        ← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, AlgHom.id_apply,
        MulOpposite.op_mul, mul_one])

@[simp] theorem restrictRightHom_tmul (x : X) (b : algBimod (AlgHom.id k B) g) :
    (restrictRightHom X g).hom (tmul x b) = restrictBimod.equiv (AlgHom.id k A) g X
      (((1 : A) ⊗ₜ[k] op ((algBimod.equiv (AlgHom.id k B) g).symm b)) • x) := by
  simp [restrictRightHom]

theorem tmul_algBimod_right (x : X) (b : B) :
    tmul x (algBimod.equiv (AlgHom.id k B) g b) =
      tmul (((1 : A) ⊗ₜ[k] op b) • x) (algBimod.equiv (AlgHom.id k B) g 1) := by
  rw [tmul_balanced, algBimod.smul_equiv, mul_one, MulOpposite.unop_one, map_one g, mul_one,
    AlgHom.id_apply]

/-- The map `X ⟶ X ⊗_B B`, `x ↦ [x ⊗ 1]`. -/
noncomputable def restrictRightInv :
    (restrictBimod (AlgHom.id k A) g).obj X ⟶ bimodTensor X (algBimod (AlgHom.id k B) g) :=
  homOfPure
    (AddMonoidHom.mk' (fun x => tmul ((restrictBimod.equiv (AlgHom.id k A) g X).symm x)
        (algBimod.equiv (AlgHom.id k B) g 1))
      (fun x x' => by rw [map_add, add_tmul]))
    (fun a c x => by
      simp only [AddMonoidHom.mk'_apply]
      rw [smul_tmul, algBimod.smul_equiv, map_one (AlgHom.id k B), one_mul, one_mul,
        tmul_algBimod_right X g _ (g (unop c)), ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, restrictBimod.equiv_symm_smul, AlgHom.id_apply])

@[simp] theorem restrictRightInv_apply (x : (restrictBimod (AlgHom.id k A) g).obj X) :
    (restrictRightInv X g).hom x = tmul ((restrictBimod.equiv (AlgHom.id k A) g X).symm x)
      (algBimod.equiv (AlgHom.id k B) g 1) := rfl

/-- Tensoring with the algebra `B`, seen as a `B`-`C`-bimodule along `g : C → B`, restricts the
right action along `g`: `X ⊗_B B ≅ X`, `[x ⊗ b] ↦ x b`. -/
noncomputable def restrictRightIso :
    bimodTensor X (algBimod (AlgHom.id k B) g) ≅ (restrictBimod (AlgHom.id k A) g).obj X where
  hom := restrictRightHom X g
  inv := restrictRightInv X g
  hom_inv_id := hom_ext fun x b => by
    obtain ⟨b, rfl⟩ := (algBimod.equiv (AlgHom.id k B) g).surjective b
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, restrictRightHom_tmul, restrictRightInv_apply,
      AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, ← tmul_algBimod_right,
      ModuleCat.hom_id, LinearMap.id_apply]
  inv_hom_id := by
    ext x
    obtain ⟨x, rfl⟩ := (restrictBimod.equiv (AlgHom.id k A) g X).surjective x
    simp [← Algebra.TensorProduct.one_def]

end RestrictRight

section Frobenius

variable (g : C →ₐ[k] B) (E : B →ₗ[k] C) {ι : Type*} [Fintype ι] (x y : ι → B)

/-- The element `∑ i, x i ⊗ y i` of `B ⊗_C B` commutes with `B`, in the form of an identity for
biadditive maps `F` on `B × B` with `F (b (g c)) z = F b ((g c) z)`. -/
theorem sum_dualBasis_comm {P : Type*} [AddCommGroup P]
    (hx : ∀ b, ∑ i, x i * g (E (y i * b)) = b) (hy : ∀ b, ∑ i, g (E (b * x i)) * y i = b)
    (F : B →+ B →+ P) (hF : ∀ b c z, F (b * g c) z = F b (g c * z)) (b₀ : B) :
    ∑ i, F (b₀ * x i) (y i) = ∑ i, F (x i) (y i * b₀) := by
  calc ∑ i, F (b₀ * x i) (y i)
      = ∑ i, ∑ j, F (x j) (g (E (y j * b₀ * x i)) * y i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← hx (b₀ * x i)]
        rw [map_sum, AddMonoidHom.finsetSum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hF, mul_assoc]
    _ = ∑ j, F (x j) (∑ i, g (E (y j * b₀ * x i)) * y i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum]
    _ = ∑ i, F (x i) (y i * b₀) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hy]

variable (V : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (W : ModuleCat.{u} (A ⊗[k] Cᵐᵒᵖ))

/-- The bilinear map `(w, b) ↦ w E(b)` on `W × B`. -/
noncomputable def expectAux : W →ₗ[k] algBimod g (AlgHom.id k B) →ₗ[k] W :=
  LinearMap.mk₂ k
    (fun w b => ((1 : A) ⊗ₜ[k] op (E ((algBimod.equiv g (AlgHom.id k B)).symm b))) • w)
    (fun w w' b => by rw [smul_add])
    (fun c w b => by rw [smul_comm])
    (fun w b b' => by
      rw [_root_.map_add, _root_.map_add, MulOpposite.op_add, TensorProduct.tmul_add, add_smul])
    (fun c w b => by
      rw [algBimod.equiv_symm_base_smul, map_smul, MulOpposite.op_smul, TensorProduct.tmul_smul,
        smul_assoc])

@[simp] theorem expectAux_apply (w : W) (b : algBimod g (AlgHom.id k B)) :
    expectAux g E W w b =
      ((1 : A) ⊗ₜ[k] op (E ((algBimod.equiv g (AlgHom.id k B)).symm b))) • w := rfl

/-- The map `W ⊗_C B → W`, `[w ⊗ b] ↦ w E(b)`, for a map `E : B → C` that is linear over `C` on
the left. -/
noncomputable def expectK (hE₁ : ∀ c b, E (g c * b) = c * E b) :
    bimodTensor W (algBimod g (AlgHom.id k B)) →ₗ[k] W :=
  liftK (expectAux g E W) (fun w c b => by
    rw [expectAux_apply, expectAux_apply, algBimod.equiv_symm_smul, MulOpposite.unop_one,
      map_one (AlgHom.id k B), mul_one, hE₁, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, ← MulOpposite.op_mul])

@[simp] theorem expectK_tmul (hE₁ : ∀ c b, E (g c * b) = c * E b) (w : W) (b : B) :
    expectK g E W hE₁ (tmul w (algBimod.equiv g (AlgHom.id k B) b)) =
      ((1 : A) ⊗ₜ[k] op (E b)) • w := by
  rw [expectK, liftK_tmul, expectAux_apply, AddEquiv.symm_apply_apply]

/-- The morphism `W ⊗_C B ⟶ W`, `[w ⊗ b] ↦ w E(b)`, of `A`-`C`-bimodules, for a map
`E : B → C` of `C`-`C`-bimodules. -/
noncomputable def expectHom (hE₁ : ∀ c b, E (g c * b) = c * E b)
    (hE₂ : ∀ b c, E (b * g c) = E b * c) :
    (restrictBimod (AlgHom.id k A) g).obj (bimodTensor W (algBimod g (AlgHom.id k B))) ⟶ W :=
  homOfPure
    ((expectK g E W hE₁).toAddMonoidHom.comp
      (restrictBimod.equiv (AlgHom.id k A) g _).symm.toAddMonoidHom)
    (fun a c t => by
      obtain ⟨t, rfl⟩ := (restrictBimod.equiv (AlgHom.id k A) g _).surjective t
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        LinearMap.toAddMonoidHom_coe, restrictBimod.smul_equiv, AddEquiv.symm_apply_apply,
        AlgHom.id_apply]
      induction t using induction with
      | h w b =>
        obtain ⟨b, rfl⟩ := (algBimod.equiv g (AlgHom.id k B)).surjective b
        rw [smul_tmul, algBimod.smul_equiv, map_one g, one_mul, MulOpposite.unop_op,
          AlgHom.id_apply, expectK_tmul, expectK_tmul, hE₂, ← mul_smul, ← mul_smul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_one, mul_one, MulOpposite.op_mul, MulOpposite.op_unop]
      | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add])

/-- The biadditive map `(b, z) ↦ [φ (a v b) ⊗ z]` on `B × B`. -/
noncomputable def coinduceAux (a : A) (v : V)
    (φ : (restrictBimod (AlgHom.id k A) g).obj V ⟶ W) :
    B →+ B →+ bimodTensor W (algBimod g (AlgHom.id k B)) :=
  AddMonoidHom.mk' (fun b => AddMonoidHom.mk' (fun z =>
      tmul (φ.hom (restrictBimod.equiv (AlgHom.id k A) g V ((a ⊗ₜ[k] op b) • v)))
        (algBimod.equiv g (AlgHom.id k B) z))
      (fun z z' => by rw [map_add, tmul_add]))
    (fun b b' => by
      ext z
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      rw [MulOpposite.op_add, TensorProduct.tmul_add, add_smul, map_add, map_add, add_tmul])

theorem coinduceAux_apply (a : A) (v : V) (φ : (restrictBimod (AlgHom.id k A) g).obj V ⟶ W)
    (b z : B) : coinduceAux g V W a v φ b z =
      tmul (φ.hom (restrictBimod.equiv (AlgHom.id k A) g V ((a ⊗ₜ[k] op b) • v)))
        (algBimod.equiv g (AlgHom.id k B) z) := rfl

theorem coinduceAux_balanced (a : A) (v : V)
    (φ : (restrictBimod (AlgHom.id k A) g).obj V ⟶ W) (b : B) (c : C) (z : B) :
    coinduceAux g V W a v φ (b * g c) z = coinduceAux g V W a v φ b (g c * z) := by
  rw [coinduceAux_apply, coinduceAux_apply]
  have h1 : algBimod.equiv g (AlgHom.id k B) (g c * z) =
      (c ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • algBimod.equiv g (AlgHom.id k B) z := by
    rw [algBimod.smul_equiv, MulOpposite.unop_one, map_one (AlgHom.id k B), mul_one]
  have h2 : restrictBimod.equiv (AlgHom.id k A) g V ((a ⊗ₜ[k] op (b * g c)) • v) =
      ((1 : A) ⊗ₜ[k] op c) • restrictBimod.equiv (AlgHom.id k A) g V ((a ⊗ₜ[k] op b) • v) := by
    rw [restrictBimod.smul_equiv, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
      MulOpposite.unop_op, ← MulOpposite.op_mul, AlgHom.id_apply, one_mul]
  rw [h1, ← tmul_balanced, h2, map_smul]

/-- The morphism `V ⟶ W ⊗_C B`, `v ↦ ∑ i, [φ (v (x i)) ⊗ y i]`, of `A`-`B`-bimodules that a
morphism `φ : V ⟶ W` of `A`-`C`-bimodules induces. -/
noncomputable def coinduce (hx : ∀ b, ∑ i, x i * g (E (y i * b)) = b)
    (hy : ∀ b, ∑ i, g (E (b * x i)) * y i = b)
    (φ : (restrictBimod (AlgHom.id k A) g).obj V ⟶ W) :
    V ⟶ bimodTensor W (algBimod g (AlgHom.id k B)) :=
  homOfPure
    (AddMonoidHom.mk' (fun v => ∑ i, coinduceAux g V W 1 v φ (x i) (y i))
      (fun v v' => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [coinduceAux_apply, coinduceAux_apply, coinduceAux_apply, smul_add, map_add, map_add,
          add_tmul]))
    (fun a b v => by
      simp only [AddMonoidHom.mk'_apply]
      have key := sum_dualBasis_comm g E x y hx hy (coinduceAux g V W a v φ)
        (coinduceAux_balanced g V W a v φ) b.unop
      have hl : ∀ i, coinduceAux g V W 1 ((a ⊗ₜ[k] b) • v) φ (x i) (y i) =
          coinduceAux g V W a v φ (b.unop * x i) (y i) := fun i => by
        rw [coinduceAux_apply, coinduceAux_apply, ← mul_smul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, MulOpposite.op_mul, MulOpposite.op_unop]
      have hr : ∀ i, (a ⊗ₜ[k] b) • coinduceAux g V W 1 v φ (x i) (y i) =
          coinduceAux g V W a v φ (x i) (y i * b.unop) := fun i => by
        rw [coinduceAux_apply, coinduceAux_apply, smul_tmul, algBimod.smul_equiv, map_one g,
          one_mul, AlgHom.id_apply, ← map_smul, restrictBimod.smul_equiv, ← mul_smul,
          Algebra.TensorProduct.tmul_mul_tmul, AlgHom.id_apply, mul_one, MulOpposite.unop_one,
          map_one g, MulOpposite.op_one, one_mul]
      rw [Finset.smul_sum, Finset.sum_congr rfl fun i _ => hl i,
        Finset.sum_congr rfl fun i _ => hr i, key])

theorem coinduce_apply (hx : ∀ b, ∑ i, x i * g (E (y i * b)) = b)
    (hy : ∀ b, ∑ i, g (E (b * x i)) * y i = b)
    (φ : (restrictBimod (AlgHom.id k A) g).obj V ⟶ W) (v : V) :
    (coinduce g E x y V W hx hy φ).hom v =
      ∑ i, tmul (φ.hom (restrictBimod.equiv (AlgHom.id k A) g V (((1 : A) ⊗ₜ[k] op (x i)) • v)))
        (algBimod.equiv g (AlgHom.id k B) (y i)) := rfl

/-- The morphism `V ⟶ W` of `A`-`C`-bimodules, `v ↦ (id ⊗ E) (ψ v)`, that a morphism
`ψ : V ⟶ W ⊗_C B` of `A`-`B`-bimodules induces. -/
noncomputable def coinduceInv (hE₁ : ∀ c b, E (g c * b) = c * E b)
    (hE₂ : ∀ b c, E (b * g c) = E b * c) (ψ : V ⟶ bimodTensor W (algBimod g (AlgHom.id k B))) :
    (restrictBimod (AlgHom.id k A) g).obj V ⟶ W :=
  (restrictBimod (AlgHom.id k A) g).map ψ ≫ expectHom g E W hE₁ hE₂

theorem coinduceInv_equiv (hE₁ : ∀ c b, E (g c * b) = c * E b)
    (hE₂ : ∀ b c, E (b * g c) = E b * c) (ψ : V ⟶ bimodTensor W (algBimod g (AlgHom.id k B)))
    (v : V) : (coinduceInv g E V W hE₁ hE₂ ψ).hom (restrictBimod.equiv (AlgHom.id k A) g V v) =
      expectK g E W hE₁ (ψ.hom v) := rfl

theorem coinduceInv_coinduce (hE₁ : ∀ c b, E (g c * b) = c * E b)
    (hE₂ : ∀ b c, E (b * g c) = E b * c) (hx : ∀ b, ∑ i, x i * g (E (y i * b)) = b)
    (hy : ∀ b, ∑ i, g (E (b * x i)) * y i = b)
    (φ : (restrictBimod (AlgHom.id k A) g).obj V ⟶ W) :
    coinduceInv g E V W hE₁ hE₂ (coinduce g E x y V W hx hy φ) = φ := by
  ext v
  obtain ⟨v, rfl⟩ := (restrictBimod.equiv (AlgHom.id k A) g V).surjective v
  rw [coinduceInv_equiv, coinduce_apply, map_sum]
  have h : ∀ i, expectK g E W hE₁ (tmul (φ.hom (restrictBimod.equiv (AlgHom.id k A) g V
        (((1 : A) ⊗ₜ[k] op (x i)) • v))) (algBimod.equiv g (AlgHom.id k B) (y i))) =
      φ.hom (restrictBimod.equiv (AlgHom.id k A) g V
        (((1 : A) ⊗ₜ[k] op (x i * g (E (y i)))) • v)) := fun i => by
    rw [expectK_tmul, ← map_smul, restrictBimod.smul_equiv, ← mul_smul,
      Algebra.TensorProduct.tmul_mul_tmul, MulOpposite.unop_op, ← MulOpposite.op_mul,
      AlgHom.id_apply, one_mul]
  have h1 := hx 1
  simp only [mul_one] at h1
  rw [Finset.sum_congr rfl fun i _ => h i, ← map_sum, ← map_sum, ← Finset.sum_smul,
    ← TensorProduct.tmul_sum, ← Finset.op_sum, h1, MulOpposite.op_one,
    ← Algebra.TensorProduct.one_def, one_smul]

theorem sum_tmul_expectK (hE₁ : ∀ c b, E (g c * b) = c * E b)
    (hy : ∀ b, ∑ i, g (E (b * x i)) * y i = b)
    (t : bimodTensor W (algBimod g (AlgHom.id k B))) :
    ∑ i, tmul (expectK g E W hE₁ (((1 : A) ⊗ₜ[k] op (x i)) • t))
      (algBimod.equiv g (AlgHom.id k B) (y i)) = t := by
  induction t using induction with
  | h w b =>
    obtain ⟨b, rfl⟩ := (algBimod.equiv g (AlgHom.id k B)).surjective b
    have h : ∀ i, tmul (expectK g E W hE₁ (((1 : A) ⊗ₜ[k] op (x i)) •
          tmul w (algBimod.equiv g (AlgHom.id k B) b))) (algBimod.equiv g (AlgHom.id k B) (y i)) =
        tmulₗ W (algBimod g (AlgHom.id k B)) w
          (algBimod.equiv g (AlgHom.id k B) (g (E (b * x i)) * y i)) := fun i => by
      rw [right_smul_tmul, algBimod.smul_equiv, map_one g, one_mul, AlgHom.id_apply,
        MulOpposite.unop_op, expectK_tmul, tmul_balanced, algBimod.smul_equiv,
        MulOpposite.unop_one, map_one (AlgHom.id k B), mul_one, tmulₗ_apply]
    rw [Finset.sum_congr rfl fun i _ => h i, ← map_sum, ← map_sum, hy, tmulₗ_apply]
  | hadd s t hs ht =>
    conv_rhs => rw [← hs, ← ht]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_add, map_add, add_tmul]

theorem coinduce_coinduceInv (hE₁ : ∀ c b, E (g c * b) = c * E b)
    (hE₂ : ∀ b c, E (b * g c) = E b * c) (hx : ∀ b, ∑ i, x i * g (E (y i * b)) = b)
    (hy : ∀ b, ∑ i, g (E (b * x i)) * y i = b)
    (ψ : V ⟶ bimodTensor W (algBimod g (AlgHom.id k B))) :
    coinduce g E x y V W hx hy (coinduceInv g E V W hE₁ hE₂ ψ) = ψ := by
  ext v
  rw [coinduce_apply]
  have h : ∀ i, (coinduceInv g E V W hE₁ hE₂ ψ).hom (restrictBimod.equiv (AlgHom.id k A) g V
        (((1 : A) ⊗ₜ[k] op (x i)) • v)) =
      expectK g E W hE₁ (((1 : A) ⊗ₜ[k] op (x i)) • ψ.hom v) := fun i => by
    rw [coinduceInv_equiv, map_smul]
  rw [Finset.sum_congr rfl fun i _ => by rw [h i]]
  exact sum_tmul_expectK g E x y W hE₁ hy (ψ.hom v)

/-- Restriction is left adjoint to induction along a Frobenius extension. Let `g : C → B` be a
map of algebras, `E : B → C` a map of `C`-`C`-bimodules and `x`, `y` finite families in `B` with
`∑ i, x i * E (y i * b) = b = ∑ i, E (b * x i) * y i` for all `b`. Then the morphisms `V ⟶ W` of
`A`-`C`-bimodules, for an `A`-`B`-bimodule `V` restricted to `C`, correspond to the morphisms
`V ⟶ W ⊗_C B` of `A`-`B`-bimodules: `φ` corresponds to `v ↦ ∑ i, [φ (v (x i)) ⊗ y i]`. -/
noncomputable def coinduceEquiv (hE₁ : ∀ c b, E (g c * b) = c * E b)
    (hE₂ : ∀ b c, E (b * g c) = E b * c) (hx : ∀ b, ∑ i, x i * g (E (y i * b)) = b)
    (hy : ∀ b, ∑ i, g (E (b * x i)) * y i = b) :
    ((restrictBimod (AlgHom.id k A) g).obj V ⟶ W) ≃ₗ[k]
      (V ⟶ bimodTensor W (algBimod g (AlgHom.id k B))) where
  toFun := coinduce g E x y V W hx hy
  map_add' φ φ' := by
    ext v
    rw [ModuleCat.hom_add, LinearMap.add_apply, coinduce_apply, coinduce_apply, coinduce_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ModuleCat.hom_add, LinearMap.add_apply, add_tmul]
  map_smul' c φ := by
    ext v
    rw [RingHom.id_apply, ModuleCat.hom_smul, LinearMap.smul_apply, coinduce_apply,
      coinduce_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ModuleCat.hom_smul, LinearMap.smul_apply, base_smul_tmul]
  invFun := coinduceInv g E V W hE₁ hE₂
  left_inv := coinduceInv_coinduce g E x y V W hE₁ hE₂ hx hy
  right_inv := coinduce_coinduceInv g E x y V W hE₁ hE₂ hx hy

/-- Frobenius reciprocity for a Frobenius extension `g : C → B` with data `E`, `x`, `y`: for an
`A`-`B`-bimodule `V` and an `A`-`C`-bimodule `W`, the morphisms `V ⊗_B B ⟶ W` of
`A`-`C`-bimodules correspond to the morphisms `V ⟶ W ⊗_C B` of `A`-`B`-bimodules. -/
noncomputable def frobeniusEquiv (hE₁ : ∀ c b, E (g c * b) = c * E b)
    (hE₂ : ∀ b c, E (b * g c) = E b * c) (hx : ∀ b, ∑ i, x i * g (E (y i * b)) = b)
    (hy : ∀ b, ∑ i, g (E (b * x i)) * y i = b) :
    (bimodTensor V (algBimod (AlgHom.id k B) g) ⟶ W) ≃ₗ[k]
      (V ⟶ bimodTensor W (algBimod g (AlgHom.id k B))) :=
  (Linear.homCongr k (restrictRightIso V g) (Iso.refl W)).trans
    (coinduceEquiv g E x y V W hE₁ hE₂ hx hy)

theorem frobeniusEquiv_apply (hE₁ : ∀ c b, E (g c * b) = c * E b)
    (hE₂ : ∀ b c, E (b * g c) = E b * c) (hx : ∀ b, ∑ i, x i * g (E (y i * b)) = b)
    (hy : ∀ b, ∑ i, g (E (b * x i)) * y i = b)
    (φ : bimodTensor V (algBimod (AlgHom.id k B) g) ⟶ W) (v : V) :
    (frobeniusEquiv g E x y V W hE₁ hE₂ hx hy φ).hom v =
      ∑ i, tmul (φ.hom (tmul (((1 : A) ⊗ₜ[k] op (x i)) • v)
          (algBimod.equiv (AlgHom.id k B) g 1)))
        (algBimod.equiv g (AlgHom.id k B) (y i)) := by
  rw [frobeniusEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_hom,
    Category.comp_id]
  show (coinduce g E x y V W hx hy _).hom v = _
  rw [coinduce_apply]
  rfl

end Frobenius

end bimodTensor

end Subfactor
