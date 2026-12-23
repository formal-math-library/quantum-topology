/-
Right modules of a separable algebra as a module category, and its dual category.
-/
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.Lemmas.Bimod.Fusion
import Canon.Lemmas.Ostrik.Main
import Canon.Lemmas.TensorCat.GroupTheoretical.ModuleEndFusion

/-!
# Right modules of a separable algebra as a module category

For an algebra `B` of a monoidal category `C` the right `B`-modules form a left `C`-module
category, `c ⊙ₗ N = c ⊗ N`, in which the regular module has the underlying object of a module as
internal Hom.

* `TensorCat.GroupTheoretical.RightModuleDual.internalHom`: that internal Hom.
* `TensorCat.GroupTheoretical.RightModuleDual.exists_retract_free`: every module over a separable
  algebra is a retract of a free one.
* `TensorCat.GroupTheoretical.RightModuleDual.isFiniteAbelian`,
  `TensorCat.GroupTheoretical.RightModuleDual.isSemisimple`: for a separable algebra of a fusion
  category this module category is finite semisimple.
* `TensorCat.GroupTheoretical.isTensorEquivalent_bimodCatB_mop_moduleEnd`: when the algebra of
  internal endomorphisms of a generator is separable, the bimodules over it are the dual category
  with the reversed tensor product.
* `TensorCat.GroupTheoretical.RightModuleDual.isFusion_moduleEnd`: the dual category of the right
  modules of a connected separable algebra is a fusion category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

universe w v u v₂ u₂

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace TensorCat.GroupTheoretical

open scoped CategoryTheory.RightMod

namespace RightModuleDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (B : C) [MonObj B]

/-- The regular right module. -/
def regular : CategoryTheory.RightMod C B :=
  letI : ModObj (MonoidalOpposite.mop B) B :=
    { smul := (μ[B] : B ⊗ B ⟶ B)
      one_smul := MonObj.mul_one B
      mul_smul := by
        change B ◁ μ[B] ≫ μ[B] = (α_ B B B).inv ≫ μ[B] ▷ B ≫ μ[B]
        rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc] }
  ⟨B⟩

variable {B}

/-- The action of a right module. -/
def act (N : CategoryTheory.RightMod C B) : N.X ⊗ B ⟶ N.X :=
  ModObj.smul (M := MonoidalOpposite.mop B) (X := N.X)

/-- The unit of the algebra acts as the identity. -/
theorem one_act (N : CategoryTheory.RightMod C B) : N.X ◁ η[B] ≫ act N = (ρ_ N.X).hom :=
  ModObj.one_smul (M := MonoidalOpposite.mop B) N.X

/-- Acting by a product is acting twice. -/
theorem mul_act (N : CategoryTheory.RightMod C B) :
    N.X ◁ μ[B] ≫ act N = (α_ N.X B B).inv ≫ act N ▷ B ≫ act N :=
  ModObj.mul_smul (M := MonoidalOpposite.mop B) N.X

/-- A module map from a map of the underlying objects that commutes with the actions. -/
def homMk {N N' : CategoryTheory.RightMod C B} (f : N.X ⟶ N'.X)
    (h : act N ≫ f = f ▷ B ≫ act N') : N ⟶ N' :=
  Mod.Hom.mk' f h

/-- A module map commutes with the actions. -/
theorem act_hom {N N' : CategoryTheory.RightMod C B} (f : N ⟶ N') :
    act N ≫ f.hom = f.hom ▷ B ≫ act N' :=
  IsModHom.smul_hom

/-- The underlying object of a module is the internal Hom from the regular module to it. -/
def internalHom (N : CategoryTheory.RightMod C B) : InternalHom C (regular B) N where
  obj := N.X
  homEquiv Z :=
    { toFun := fun f => (ρ_ Z).inv ≫ Z ◁ η[B] ≫ f.hom
      invFun := fun g => homMk (g ▷ B ≫ act N) (by
        change ((α_ Z B B).hom ≫ Z ◁ μ[B]) ≫ g ▷ B ≫ act N = (g ▷ B ≫ act N) ▷ B ≫ act N
        rw [Category.assoc, whisker_exchange_assoc, mul_act N, comp_whiskerRight, Category.assoc]
        monoidal)
      left_inv := fun f => by
        apply Mod.hom_ext
        change ((ρ_ Z).inv ≫ Z ◁ η[B] ≫ f.hom) ▷ B ≫ act N = f.hom
        have key : ∀ g : Z ⊗ B ⟶ N.X, ((α_ Z B B).hom ≫ Z ◁ μ[B]) ≫ g = g ▷ B ≫ act N →
            ((ρ_ Z).inv ≫ Z ◁ η[B] ≫ g) ▷ B ≫ act N = g := by
          intro g h
          simp only [comp_whiskerRight, Category.assoc]
          rw [← h]
          simp only [Category.assoc, associator_naturality_middle_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc, MonObj.one_mul]
          monoidal
        exact key f.hom (act_hom f)
      right_inv := fun g => by
        change (ρ_ Z).inv ≫ Z ◁ η[B] ≫ g ▷ B ≫ act N = g
        rw [whisker_exchange_assoc, one_act N, rightUnitor_naturality, Iso.inv_hom_id_assoc] }
  homEquiv_naturality {Z Z'} f g := by
    change (ρ_ Z).inv ≫ Z ◁ η[B] ≫ f ▷ B ≫ g.hom = f ≫ (ρ_ Z').inv ≫ Z' ◁ η[B] ≫ g.hom
    have key : ∀ g : Z' ⊗ B ⟶ N.X,
        (ρ_ Z).inv ≫ Z ◁ η[B] ≫ f ▷ B ≫ g = f ≫ (ρ_ Z').inv ≫ Z' ◁ η[B] ≫ g := fun g => by
      rw [whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]
    exact key g.hom

/-- The evaluation of the internal Hom is the action. -/
theorem ev_hom (N : CategoryTheory.RightMod C B) : (internalHom N).ev.hom = act N := by
  change (𝟙 N.X) ▷ B ≫ act N = act N
  rw [id_whiskerRight, Category.id_comp]

/-- The multiplication of the internal endomorphisms of the regular module is that of `B`. -/
theorem endMon_mul : μ[(Ostrik.endMon (internalHom (B := B))).X] = μ[B] := by
  change (ρ_ (B ⊗ B)).inv ≫ (B ⊗ B) ◁ η[B] ≫ (α_ B B B).hom ≫
    B ◁ (internalHom (regular B)).ev.hom ≫ (internalHom (regular B)).ev.hom = μ[B]
  rw [ev_hom]
  change (ρ_ (B ⊗ B)).inv ≫ (B ⊗ B) ◁ η[B] ≫ (α_ B B B).hom ≫ B ◁ μ[B] ≫ μ[B] = μ[B]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    MonObj.mul_one]
  monoidal

/-- The internal endomorphisms of the regular module form a separable algebra when `B` is
separable. -/
theorem isSeparableAlgebra_endMon (hB : IsSeparableAlgebra B) :
    IsSeparableAlgebra (Ostrik.endMon (internalHom (B := B))).X := by
  obtain ⟨s, h1, h2, h3⟩ := hB
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [endMon_mul]; exact h1
  · rw [endMon_mul]; exact h2
  · rw [endMon_mul]; exact h3

/-- A module over a separable algebra is a retract of the free module on its object. -/
theorem exists_retract_free (hB : IsSeparableAlgebra B) (N : CategoryTheory.RightMod C B) :
    ∃ (X : C) (i : N ⟶ X ⊙ₗ regular B) (r : X ⊙ₗ regular B ⟶ N), i ≫ r = 𝟙 N := by
  obtain ⟨s, h1, hl, hr⟩ := hB
  let σ : N.X ⟶ N.X ⊗ B :=
    (ρ_ N.X).inv ≫ N.X ◁ (η[B] ≫ s) ≫ (α_ N.X B B).inv ≫ act N ▷ B
  have hσ : act N ≫ σ = σ ▷ B ≫ (α_ N.X B B).hom ≫ N.X ◁ μ[B] := by
    -- both sides are `n ⊗ b ↦ n b₁ ⊗ b₂` for the section `s b = b₁ ⊗ b₂`
    have e1 : (η[B] ≫ s) ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] = (λ_ B).hom ≫ s := by
      rw [comp_whiskerRight, Category.assoc, hr, MonObj.one_mul_assoc]
    have e2 : B ◁ (η[B] ≫ s) ≫ (α_ B B B).inv ≫ μ[B] ▷ B = (ρ_ B).hom ≫ s := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hl, MonObj.mul_one_assoc]
    have lhs : act N ≫ σ = N.X ◁ s ≫ (α_ N.X B B).inv ≫ act N ▷ B := by
      change act N ≫ (ρ_ N.X).inv ≫ N.X ◁ (η[B] ≫ s) ≫ (α_ N.X B B).inv ≫ act N ▷ B = _
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc, ← comp_whiskerRight]
      rw [show act N ▷ B ≫ act N = (α_ N.X B B).hom ≫ N.X ◁ μ[B] ≫ act N from by
        rw [mul_act N, Iso.hom_inv_id_assoc]]
      calc _ = N.X ◁ ((ρ_ B).inv ≫ B ◁ (η[B] ≫ s) ≫ (α_ B B B).inv ≫ μ[B] ▷ B) ≫
            (α_ N.X B B).inv ≫ act N ▷ B := by monoidal
        _ = _ := by rw [e2, Iso.inv_hom_id_assoc]
    rw [lhs]
    change _ = ((ρ_ N.X).inv ≫ N.X ◁ (η[B] ≫ s) ≫ (α_ N.X B B).inv ≫ act N ▷ B) ▷ B ≫
      (α_ N.X B B).hom ≫ N.X ◁ μ[B]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange]
    calc N.X ◁ s ≫ (α_ N.X B B).inv ≫ act N ▷ B
        = N.X ◁ ((λ_ B).inv ≫ (η[B] ≫ s) ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B]) ≫
            (α_ N.X B B).inv ≫ act N ▷ B := by rw [e1, Iso.inv_hom_id_assoc]
      _ = _ := by monoidal
  refine ⟨N.X, homMk σ (by exact hσ), (internalHom N).ev, ?_⟩
  apply Mod.hom_ext
  change σ ≫ (internalHom N).ev.hom = 𝟙 N.X
  rw [ev_hom]
  simp only [σ, Category.assoc]
  rw [show act N ▷ B ≫ act N = (α_ N.X B B).hom ≫ N.X ◁ μ[B] ≫ act N from by
    rw [mul_act N, Iso.hom_inv_id_assoc], Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, h1, Category.comp_id, one_act N,
    Iso.inv_hom_id]

/-- Idempotents split in right modules when they split in `C`. -/
theorem isIdempotentComplete [IsIdempotentComplete C] :
    IsIdempotentComplete (CategoryTheory.RightMod C B) := by
  refine ⟨fun N e he => ?_⟩
  obtain ⟨Y, i, p, h1, h2⟩ := IsIdempotentComplete.idempotents_split N.X e.hom
    (congrArg Mod.Hom.hom he)
  have he' : act N ≫ e.hom = e.hom ▷ B ≫ act N := act_hom e
  let _ : ModObj (MonoidalOpposite.mop B) Y :=
    { smul := (i ▷ B ≫ act N ≫ p : Y ⊗ B ⟶ Y)
      one_smul := by
        change Y ◁ η[B] ≫ i ▷ B ≫ act N ≫ p = (ρ_ Y).hom
        rw [whisker_exchange_assoc, ← Category.assoc (N.X ◁ η[B]), one_act N,
          rightUnitor_naturality_assoc, h1, Category.comp_id]
      mul_smul := by
        change Y ◁ μ[B] ≫ i ▷ B ≫ act N ≫ p =
          (α_ Y B B).inv ≫ (i ▷ B ≫ act N ≫ p) ▷ B ≫ i ▷ B ≫ act N ≫ p
        rw [whisker_exchange_assoc, ← Category.assoc (N.X ◁ μ[B]), mul_act N]
        simp only [Category.assoc, comp_whiskerRight]
        rw [associator_inv_naturality_left_assoc]
        refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
        rw [← comp_whiskerRight_assoc, h2, ← reassoc_of% he', ← h2, Category.assoc, h1,
          Category.comp_id] }
  refine ⟨⟨Y⟩, homMk i ?_, homMk p ?_,
    Mod.hom_ext _ _ h1, Mod.hom_ext _ _ h2⟩
  · change (i ▷ B ≫ act N ≫ p) ≫ i = i ▷ B ≫ act N
    rw [Category.assoc, Category.assoc, h2, he', ← comp_whiskerRight_assoc, ← h2,
      ← Category.assoc i p i, h1, Category.id_comp]
  · change act N ≫ p = p ▷ B ≫ i ▷ B ≫ act N ≫ p
    rw [← comp_whiskerRight_assoc, h2, ← reassoc_of% he', ← h2, Category.assoc, h1,
      Category.comp_id]

variable [Preadditive C] [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalLinear k C]

/-- The action on right modules is bilinear. -/
theorem actionLinear : ActionLinear k C (CategoryTheory.RightMod C B) where
  add_actionHomLeft f g _ := Mod.hom_ext _ _ (MonoidalPreadditive.add_whiskerRight f g)
  actionHomRight_add _ _ _ f g := Mod.hom_ext _ _ (MonoidalPreadditive.whiskerLeft_add f.hom g.hom)
  smul_actionHomLeft r _ _ f m := Mod.hom_ext _ _ (MonoidalLinear.smul_whiskerRight r f m.X)
  actionHomRight_smul r _ _ _ f := Mod.hom_ext _ _ (MonoidalLinear.whiskerLeft_smul _ r f.hom)

attribute [local instance] actionLinear

section Fusion

variable (k) [IsFusion k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include k in
/-- The functor to bimodules over the trivial algebra and the internal endomorphisms of the
regular module is an equivalence. -/
theorem toRightMod_isEquivalence (hB : IsSeparableAlgebra B) :
    (Ostrik.toRightMod (internalHom (B := B))).IsEquivalence := by
  have hic : IsIdempotentComplete C := by
    let _ := IsLocallyFinite.toAbelian k C
    infer_instance
  have := isIdempotentComplete (B := B)
  obtain ⟨hrigid⟩ := (inferInstance : IsMultitensor k C).rigid
  exact Ostrik.toRightMod_isEquivalence _ (fun X => Ostrik.isIso_tau _ X (Xᘁ) _)
    (exists_retract_free hB) (isSeparableAlgebra_endMon hB)

/-- The right modules of a separable algebra of a fusion category form a finite abelian
category. -/
theorem isFiniteAbelian (hB : IsSeparableAlgebra B) :
    IsFiniteAbelian k (CategoryTheory.RightMod C B) := by
  have hsep := isSeparableAlgebra_endMon hB
  have := Bimod.isFiniteAbelian_of_isSeparableAlgebra k isSeparableAlgebra_trivial hsep
    (B := Ostrik.endMon (internalHom (B := B)))
  have := toRightMod_isEquivalence k hB
  let F := Ostrik.toRightMod (internalHom (B := B))
  have : F.Additive := Ostrik.toRightMod_additive k _
  have : F.Linear k := Ostrik.toRightMod_linear k _
  have : F.asEquivalence.functor.Additive := ‹F.Additive›
  have : F.asEquivalence.functor.Linear k := ‹F.Linear k›
  have : F.asEquivalence.symm.functor.Additive := F.asEquivalence.inverse_additive
  have : F.asEquivalence.symm.functor.Linear k := F.asEquivalence.inverseLinear k
  exact IsFiniteAbelian.of_equivalence k F.asEquivalence.symm

include k in
/-- The right modules of a separable algebra of a fusion category form a semisimple category. -/
theorem isSemisimple (hB : IsSeparableAlgebra B) :
    IsSemisimple (CategoryTheory.RightMod C B) := by
  have hsep := isSeparableAlgebra_endMon hB
  have := Bimod.isSemisimple_of_isSeparableAlgebra k isSeparableAlgebra_trivial hsep
    (B := Ostrik.endMon (internalHom (B := B)))
  have := toRightMod_isEquivalence k hB
  exact IsSemisimple.of_isEquivalence (Ostrik.toRightMod (internalHom (B := B))).inv

end Fusion

end RightModuleDual

section Dual

variable (k : Type w) [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M] [IsIdempotentComplete M] {m : M} (ih : ∀ n : M, InternalHom C m n)

attribute [local instance] Bimod.rightModuleAction Bimod.rightModuleAction_actionLinear
  RestrictAlong.action RestrictAlong.actionLinear Ostrik.forgetTrivialMonoidal

/-- When the algebra of internal endomorphisms of a generator is separable, its bimodules form
the dual category with the reversed tensor product. -/
theorem isTensorEquivalent_bimodCatB_mop_moduleEnd
    (hgen : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n)
    (hsep : IsSeparableAlgebra (Ostrik.endMon ih).X) :
    IsTensorEquivalent k (BimodCatB (Ostrik.endMon ih)) (ModuleEnd k C M)ᴹᵒᵖ := by
  obtain ⟨hrigid⟩ := (inferInstance : IsMultitensor k C).rigid
  have hiso : ∀ (X : C) (n : M), IsIso (Ostrik.tau ih X n) := fun X n =>
    Ostrik.isIso_tau ih X (Xᘁ) n
  have hE : (BimodCatB.forget (Mon.trivial C)).IsEquivalence :=
    BimodCatB.isEquivalence_forget_trivial
  have hA : (BimodCatB.forget (Mon.trivial C)).Additive :=
    Bimod.forget_additive (A := Mon.trivial C) (B := Mon.trivial C)
  have hL : (BimodCatB.forget (Mon.trivial C)).Linear k :=
    Bimod.forget_linear (A := Mon.trivial C) (B := Mon.trivial C) k
  have h1 := BimodCatB.isTensorEquivalent_mop_moduleEnd_rightModule k (Ostrik.endMon ih) hsep
  have h2 : IsTensorEquivalent k (ModuleEnd k C M)ᴹᵒᵖ
      (ModuleEnd k (BimodCatB (Mon.trivial C))
        (RestrictAlong (BimodCatB.forget (Mon.trivial C)) M))ᴹᵒᵖ :=
    letI : (BimodCatB.forget (Mon.trivial C)).asEquivalence.functor.Monoidal :=
      Ostrik.forgetTrivialMonoidal
    haveI : (BimodCatB.forget (Mon.trivial C)).asEquivalence.functor.Additive := hA
    haveI : (BimodCatB.forget (Mon.trivial C)).asEquivalence.functor.Linear k := hL
    isTensorEquivalent_mop_moduleEnd_restrictAlong (k := k) (M := M)
      (BimodCatB.forget (Mon.trivial C)).asEquivalence
  have h3 : IsTensorEquivalent k
      (ModuleEnd k (BimodCatB (Mon.trivial C)) (Bimod (Mon.trivial C) (Ostrik.endMon ih)))ᴹᵒᵖ
      (ModuleEnd k (BimodCatB (Mon.trivial C))
        (RestrictAlong (BimodCatB.forget (Mon.trivial C)) M))ᴹᵒᵖ := by
    let _ : (Ostrik.toRightModRestrict ih).LeftLinear (BimodCatB (Mon.trivial C)) :=
      Ostrik.toRightModLeftLinear ih hiso
    have hadd : (Ostrik.toRightMod ih).Additive := Ostrik.toRightMod_additive k ih
    have : (Ostrik.toRightModRestrict ih).Additive := hadd
    have : (Ostrik.toRightModRestrict ih).Linear k := Ostrik.toRightMod_linear k ih
    have : (Ostrik.toRightModRestrict ih).IsEquivalence :=
      Ostrik.toRightMod_isEquivalence ih (fun X => hiso X m) hgen hsep
    exact isTensorEquivalent_mop_moduleEnd_of_equivalence (k := k)
      (C := BimodCatB (Mon.trivial C)) (Ostrik.toRightModRestrict ih)
  exact (h1.trans h3).trans h2.symm

end Dual

namespace RightModuleDual

variable (k : Type w) [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {B : C} [MonObj B]

attribute [local instance] actionLinear

/-- The dual category, with the reversed tensor product, of the right modules of a connected
separable algebra of a fusion category is tensor equivalent to a fusion category with morphisms
in the universe of those of the fusion category. -/
theorem exists_isFusion_isTensorEquivalent (hB : IsSeparableAlgebra B)
    (hconn : Module.finrank k (𝟙_ C ⟶ B) = 1) :
    ∃ (D : Type max u v) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
      (_ : MonoidalCategory D), IsFusion k D ∧
        IsTensorEquivalent k D (ModuleEnd k C (CategoryTheory.RightMod C B))ᴹᵒᵖ := by
  have hic : IsIdempotentComplete C := by
    let _ := IsLocallyFinite.toAbelian k C
    infer_instance
  have := isIdempotentComplete (B := B)
  have hsep := isSeparableAlgebra_endMon hB
  have hfrob := isSpecialFrobenius_of_isSeparableAlgebra k
    (Ostrik.endMon (internalHom (B := B))) hsep hconn
  exact ⟨BimodCatB (Ostrik.endMon (internalHom (B := B))), inferInstance, inferInstance,
    inferInstance, inferInstance,
    BimodCatB.isFusion k _ hfrob (BimodCatB.bijective_algebraMap_end_unit k _ hconn),
    isTensorEquivalent_bimodCatB_mop_moduleEnd k _ (exists_retract_free hB) hsep⟩

/-- The dual category of the right modules of a connected separable algebra of a fusion category
is a fusion category, and so is its monoidal opposite. -/
theorem isFusion_moduleEnd (hB : IsSeparableAlgebra B)
    (hconn : Module.finrank k (𝟙_ C ⟶ B) = 1) :
    IsFusion k (ModuleEnd k C (CategoryTheory.RightMod C B))ᴹᵒᵖ ∧
      IsFusion k (ModuleEnd k C (CategoryTheory.RightMod C B)) := by
  obtain ⟨D, _, _, _, _, hD, hDe⟩ := exists_isFusion_isTensorEquivalent k hB hconn
  have h : IsFusion k (ModuleEnd k C (CategoryTheory.RightMod C B))ᴹᵒᵖ := hDe.isFusion
  exact ⟨h, isFusion_moduleEnd_of_mop⟩

end RightModuleDual

end TensorCat.GroupTheoretical
