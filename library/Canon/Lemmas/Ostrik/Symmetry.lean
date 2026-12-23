/-
A fusion category is the dual category of the bimodules over a separable algebra, with respect
to the left modules of the algebra.
-/
import Canon.Lemmas.Bimod.ExactModule
import Canon.Lemmas.Bimod.Frobenius
import Canon.Lemmas.TensorCat.SimpleUnit

/-!
# Symmetry of the duality between a fusion category and bimodules

Let `B` be a separable algebra of a fusion category `C`. The bimodules over `B` are the dual
category of `C` with respect to the right `B`-modules
(`TensorCat.BimodCatB.isTensorEquivalent_mop_moduleEnd_rightModule`). Conversely `C` is the
dual category of the bimodules with respect to the left `B`-modules, when `B` is not zero:
this is the theorem of Eilenberg and Watts in the bicategory of algebras and bimodules
(`TensorCat.isTensorEquivalent_mop_moduleEnd_hom`) with the two algebras exchanged, and the
unit object of `C` is a retract of `B ⊗_B B = B` because the unit of a non-zero algebra of a
fusion category has a retraction.

* `Bimod.coregularTensor`, `Bimod.coregularSection`, `Bimod.coregularProj`: the tensor product
  over `A` of the right and the left regular module of `A`, and the unit object as a retract
  of it.
* `TensorCat.Bimod.leftModuleAction`: the action of bimodules on left modules.
* `TensorCat.BimodCatB.isTensorEquivalent_mop_moduleEnd_leftModule`: the objects of the
  category, as bimodules over the trivial algebra, are the module endofunctors of the left
  modules, with the reversed tensor product.
* `TensorCat.Bimod.leftModule_isExactModuleCategory`: the left modules form an exact module
  category over the bimodules.
* `TensorCat.BimodCatB.exists_isExactModuleCategory_symm`: for a connected special Frobenius
  algebra `B`, the category `C` is the dual category of the bimodules with respect to the left
  `B`-modules, an exact module category that is semisimple and finite.
-/

universe w' v' u'

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace Bimod

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] (A : Mon C)
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The tensor product over `A` of the right and the left regular module of `A`: a bimodule
over the trivial algebra, with underlying object `A ⊗_A A`. -/
noncomputable abbrev coregularTensor : Bimod (Mon.trivial C) (Mon.trivial C) :=
  (rightRegular A).tensorBimod (leftRegular A)

/-- The projection from `A ⊗ A` to the tensor product over `A` of the two regular one-sided
modules. -/
noncomputable def coregularπ : A.X ⊗ A.X ⟶ (coregularTensor A).X :=
  coequalizer.π ((rightRegular A).actRight ▷ (leftRegular A).X)
    ((α_ (rightRegular A).X A.X (leftRegular A).X).hom ≫
      (rightRegular A).X ◁ (leftRegular A).actLeft)

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The multiplication of `A` coequalizes the two actions of `A` on `A ⊗ A`. -/
theorem coregular_condition :
    (rightRegular A).actRight ▷ (leftRegular A).X ≫ μ[A.X] =
      ((α_ _ _ _).hom ≫ (rightRegular A).X ◁ (leftRegular A).actLeft) ≫ μ[A.X] := by
  change μ[A.X] ▷ A.X ≫ μ[A.X] = ((α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫ μ[A.X]
  rw [Category.assoc, MonObj.mul_assoc]

/-- The multiplication of `A`, on the tensor product over `A` of the two regular one-sided
modules. -/
noncomputable def coregularDesc : (coregularTensor A).X ⟶ A.X :=
  coequalizer.desc μ[A.X] (coregular_condition A)

/-- The multiplication of `A` factors through the tensor product over `A`. -/
@[reassoc (attr := simp)]
theorem coregularπ_coregularDesc : coregularπ A ≫ coregularDesc A = μ[A.X] :=
  coequalizer.π_desc _ _

/-- A morphism from `A` to the unit object, on the tensor product over `A` of the two regular
one-sided modules, as a morphism of bimodules over the trivial algebra. -/
noncomputable def coregularProj (r : A.X ⟶ 𝟙_ C) :
    coregularTensor A ⟶ regular (Mon.trivial C) :=
  Trivial.homOfHom (coregularDesc A ≫ r)

/-- The unit of `A`, as a morphism of bimodules over the trivial algebra from the unit object
to the tensor product over `A` of the two regular one-sided modules. -/
noncomputable def coregularSection : regular (Mon.trivial C) ⟶ coregularTensor A :=
  Trivial.homOfHom (η[A.X] ≫ (ρ_ A.X).inv ≫ A.X ◁ η[A.X] ≫ coregularπ A)

/-- A retraction of the unit of `A` makes the unit object a retract of the tensor product
over `A` of the two regular one-sided modules. -/
theorem coregularSection_coregularProj (r : A.X ⟶ 𝟙_ C) (hr : η[A.X] ≫ r = 𝟙 (𝟙_ C)) :
    coregularSection A ≫ coregularProj A r = 𝟙 (regular (Mon.trivial C)) := by
  ext
  change (η[A.X] ≫ (ρ_ A.X).inv ≫ A.X ◁ η[A.X] ≫ coregularπ A) ≫ coregularDesc A ≫ r =
    𝟙 (𝟙_ C)
  simp only [Category.assoc]
  rw [coregularπ_coregularDesc_assoc, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc, hr]

end Bimod

namespace TensorCat

open MonoidalLeftAction

section LeftModule

variable (k : Type w') [Field k] {C : Type u'} [Category.{v'} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] Bimod.monBicategory monHomPreadditive monHomLinear homLeftAction

/-- Bimodules over an algebra `A` act on the left modules of `A`, the bimodules over `A` and
the trivial algebra, by the tensor product over `A`. -/
@[instance_reducible]
noncomputable def Bimod.leftModuleAction (A : Mon C) :
    MonoidalLeftAction (BimodCatB A) (Bimod A (Mon.trivial C)) :=
  homLeftAction (B := Mon C) A (Mon.trivial C)

attribute [local instance] Bimod.leftModuleAction

/-- The action of bimodules on left modules is bilinear. -/
theorem Bimod.leftModuleAction_actionLinear (A : Mon C) :
    ActionLinear k (BimodCatB A) (Bimod A (Mon.trivial C)) :=
  monHom_actionLinear k _ _

attribute [local instance] Bimod.leftModuleAction_actionLinear

/-- The bimodules over the trivial algebra of a fusion category are the dual category, with
the reversed tensor product, of the category of left modules of a separable algebra `A` whose
unit has a retraction, on which the bimodules over `A` act. -/
theorem BimodCatB.isTensorEquivalent_mop_moduleEnd_leftModule [IsFusion k C] (A : Mon C)
    (hsep : IsSeparableAlgebra A.X) (r : A.X ⟶ 𝟙_ C) (hr : η[A.X] ≫ r = 𝟙 (𝟙_ C)) :
    IsTensorEquivalent k (BimodCatB (Mon.trivial C))
      (ModuleEnd k (BimodCatB A) (Bimod A (Mon.trivial C)))ᴹᵒᵖ := by
  have hss : IsSemisimple (Bimod A (Mon.trivial C)) :=
    Bimod.isSemisimple_of_isSeparableAlgebra k hsep isSeparableAlgebra_trivial
  have hfa : IsFiniteAbelian k (Bimod A (Mon.trivial C)) :=
    Bimod.isFiniteAbelian_of_isSeparableAlgebra k hsep isSeparableAlgebra_trivial
  have hic : IsIdempotentComplete C := by
    let _ := IsLocallyFinite.toAbelian k C
    infer_instance
  have h1 : ∀ P : Mon.trivial C ⟶ Mon.trivial C, (Bicategory.postcomp A P).Additive :=
    fun P => monHom_postcomp_additive _ P
  have h2 : ∀ P : Mon.trivial C ⟶ Mon.trivial C, (Bicategory.postcomp A P).Linear k :=
    fun P => monHom_postcomp_linear k _ P
  have h3 : ∀ P : Mon.trivial C ⟶ Mon.trivial C,
      PreservesFiniteColimits (Bicategory.postcomp A P) :=
    fun P => preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite
      (C := Bimod A (Mon.trivial C)) (D := Bimod A (Mon.trivial C)) k _
  have h4 : ∀ M : A ⟶ Mon.trivial C, (Bicategory.precomp (Mon.trivial C) M).Additive :=
    fun M => monHom_precomp_additive _ M
  have h5 : ∀ M : A ⟶ Mon.trivial C, (Bicategory.precomp (Mon.trivial C) M).Linear k :=
    fun M => monHom_precomp_linear k _ M
  have h6 : IsIdempotentComplete (Mon.trivial C ⟶ Mon.trivial C) := Bimod.isIdempotentComplete
  have h7 : ActionLinear k (A ⟶ A) (A ⟶ Mon.trivial C) := monHom_actionLinear k _ _
  exact isTensorEquivalent_mop_moduleEnd_hom k A (Mon.trivial C)
    (f := Bimod.leftRegular A) (g := Bimod.rightRegular A)
    (Bimod.coregularSection_coregularProj A r hr)

/-- The left modules of a separable algebra of a fusion category form an exact module
category over the bimodules. -/
theorem Bimod.leftModule_isExactModuleCategory [IsFusion k C] (A : Mon C)
    (hsep : IsSeparableAlgebra A.X) :
    IsExactModuleCategory k (BimodCatB A) (Bimod A (Mon.trivial C)) := by
  have hss : IsSemisimple (Bimod A (Mon.trivial C)) :=
    Bimod.isSemisimple_of_isSeparableAlgebra k hsep isSeparableAlgebra_trivial
  have hfa : IsFiniteAbelian k (Bimod A (Mon.trivial C)) :=
    Bimod.isFiniteAbelian_of_isSeparableAlgebra k hsep isSeparableAlgebra_trivial
  have hss' : IsSemisimple (BimodCatB A) :=
    Bimod.isSemisimple_of_isSeparableAlgebra k hsep hsep
  have hfa' : IsFiniteAbelian k (BimodCatB A) :=
    Bimod.isFiniteAbelian_of_isSeparableAlgebra k hsep hsep
  exact isExactModuleCategory_of_isSemisimple k _ _

end LeftModule

section Symmetry

variable (k : Type w') [Field k]

attribute [local instance] Bimod.leftModuleAction Bimod.leftModuleAction_actionLinear

open MonObj in
/-- The unit of a non-zero algebra of a fusion category has a retraction. -/
theorem exists_retraction_unit_of_isFusion {C : Type u'} [Category.{v'} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] (A : C) [MonObj A] (hA : ¬ IsZero A) :
    ∃ r : A ⟶ 𝟙_ C, η[A] ≫ r = 𝟙 (𝟙_ C) := by
  have hs : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hη : η[A] ≠ 0 := by
    intro h0
    refine hA ((IsZero.iff_id_eq_zero A).2 ?_)
    have h1 : 𝟙 A = (λ_ A).inv ≫ η[A] ▷ A ≫ μ[A] := by rw [MonObj.one_mul, Iso.inv_hom_id]
    have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
    rw [h1, h0, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k η[A]
  obtain ⟨t, ht⟩ := (IsFusion.unit_end (k := k) (C := C)).2 (η[A] ≫ g)
  rw [Algebra.algebraMap_eq_smul_one] at ht
  have ht' : η[A] ≫ g = t • 𝟙 (𝟙_ C) := ht.symm
  refine ⟨g, ?_⟩
  rw [← Category.assoc, ht', Linear.smul_comp, Category.id_comp] at hg
  have h2 : (t - 1) • η[A] = 0 := by rw [sub_smul, hg, one_smul, sub_self]
  rcases smul_eq_zero.1 h2 with h | h
  · rw [ht', sub_eq_zero.1 h, one_smul]
  · exact absurd h hη

/-- A fusion category `C` is the dual category, with the reversed tensor product, of the
fusion category of bimodules over a connected special Frobenius algebra `B` of `C`, with
respect to an exact module category (the left `B`-modules), which is semisimple and finite. -/
theorem BimodCatB.exists_isExactModuleCategory_symm {C : Type u'} [Category.{v'} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (B : Mon C)
    (hfrob : IsSpecialFrobenius B.X) (hconn : Module.finrank k (𝟙_ C ⟶ B.X) = 1)
    (_hfus : IsFusion k (BimodCatB B)) :
    ∃ (M : Type (max u' v')) (_ : Category.{v'} M) (_ : Preadditive M) (_ : Linear k M)
      (_ : MonoidalLeftAction (BimodCatB B) M) (_ : IsExactModuleCategory k (BimodCatB B) M),
      IsTensorEquivalent k C (ModuleEnd k (BimodCatB B) M)ᴹᵒᵖ ∧ IsSemisimple M ∧
        IsFiniteAbelian k M := by
  have hsep : IsSeparableAlgebra B.X := hfrob.isSeparableAlgebra
  have hB : ¬ IsZero B.X := by
    intro h0
    have : Subsingleton (𝟙_ C ⟶ B.X) := ⟨fun f g => h0.eq_of_tgt f g⟩
    rw [Module.finrank_zero_of_subsingleton] at hconn
    exact zero_ne_one hconn
  obtain ⟨r, hr⟩ := exists_retraction_unit_of_isFusion k B.X hB
  exact ⟨Bimod B (Mon.trivial C), inferInstance, inferInstance, inferInstance,
    Bimod.leftModuleAction B, Bimod.leftModule_isExactModuleCategory k B hsep,
    (BimodCatB.isTensorEquivalent_trivial k).symm.trans
      (BimodCatB.isTensorEquivalent_mop_moduleEnd_leftModule k B hsep r hr),
    Bimod.isSemisimple_of_isSeparableAlgebra k hsep isSeparableAlgebra_trivial,
    Bimod.isFiniteAbelian_of_isSeparableAlgebra k hsep isSeparableAlgebra_trivial⟩

end Symmetry

end TensorCat
