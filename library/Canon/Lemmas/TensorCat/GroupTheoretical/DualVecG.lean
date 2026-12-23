/-
Duals of twisted graded vector spaces: their centres, and that they are group-theoretical.
-/
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.DoubleCentralizer.Equivalence
import Canon.Lemmas.TensorCat.GroupTheoretical.LagrangianRecognition
import Canon.Lemmas.TensorCat.GroupTheoretical.LagrangianTransfer
import Canon.Lemmas.TensorCat.GroupTheoretical.RepLagrangian
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.WittRelation.CenterMop
import Canon.TensorCat.DualTensorCategory

/-!
# Duals of `Vec_G^ω` are group-theoretical

A fusion category that is tensor equivalent to the dual of `Vec_G^ω` with respect to a nonzero
semisimple module category is group-theoretical, whether the dual has composition or the
opposite of composition as tensor product.

* `FurtherNotions.exists_isLagrangianSubcategory_of_dual_vecG`: composition, the centre.
* `FurtherNotions.isGroupTheoretical_of_dual_vecG`: composition.
* `FurtherNotions.isGroupTheoretical_of_oppositeDual_vecG`: opposite composition.
* `FurtherNotions.isTensorEquivalent_dualTensorCat_of_mop`: the tensor products of a category and of a
  dual category that is tensor equivalent to it can be reversed together.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

namespace TensorCat

/-- Reversing the tensor product of a dual category reverses the braiding of its centre, for the
additive and linear structures that `TensorCat.ModuleEnd` puts on the monoidal opposite. -/
theorem isBraidedEquivalent_rev_center_moduleEnd_mop (k : Type w) [Field k] (A : Type u₁)
    [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A] (M : Type u₂)
    [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M] [ActionLinear k A M] :
    haveI := DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k A M
    haveI := DoubleCentralizer.monoidalLinear_moduleEnd_mop k A M
    IsBraidedEquivalent k (RevBraided (DrinfeldCenter (ModuleEnd k A M)))
      (DrinfeldCenter (ModuleEnd k A M)ᴹᵒᵖ) := by
  have := DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k A M
  have := DoubleCentralizer.monoidalLinear_moduleEnd_mop k A M
  have : (DrinfeldCenter.revToMop (ModuleEnd k A M)).IsEquivalence :=
    inferInstanceAs (DrinfeldCenter.mopEquivalence (ModuleEnd k A M)).functor.IsEquivalence
  have : (DrinfeldCenter.revToMop (ModuleEnd k A M)).Additive :=
    ⟨fun {X Y f g} => DrinfeldCenter.hom_ext rfl⟩
  have : (DrinfeldCenter.revToMop (ModuleEnd k A M)).Linear k :=
    ⟨fun {X Y} f r => DrinfeldCenter.hom_ext rfl⟩
  exact ⟨DrinfeldCenter.revToMop (ModuleEnd k A M), inferInstance,
    IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end TensorCat

namespace FurtherNotions

open TensorCat

section Mop

open MonoidalOpposite

universe v₃ u₃

/-- A functor between monoidal opposites, as a functor between the categories. -/
abbrev unmopMap {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ) : C ⥤ D :=
  mopFunctor C ⋙ F ⋙ unmopFunctor D

/-- It is monoidal when the given functor is. -/
@[instance_reducible]
def unmopMapMonoidal {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂}
    [Category.{v₂} D] [MonoidalCategory D] (F : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ) [F.Monoidal] :
    (unmopMap F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso F).unmop
      μIso X Y := (Functor.Monoidal.μIso F (mop Y) (mop X)).unmop
      μIso_hom_natural_left f X' := congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.μ_natural_right F (mop X') f.mop)
      μIso_hom_natural_right X' f := congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.μ_natural_left F f.mop (mop X'))
      associativity X Y Z := congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.associativity_inv F (mop Z) (mop Y) (mop X))
      left_unitality X := congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.right_unitality F (mop X))
      right_unitality X := congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.left_unitality F (mop X)) }

/-- If `C` with the reversed tensor product is tensor equivalent to a dual category with the
opposite of composition, then `C` is to the dual category with composition. -/
theorem isTensorEquivalent_dualTensorCat_of_mop {k : Type w} [Field k] {V : Type u₂}
    [Category.{v₂} V] [Preadditive V] [Linear k V] [MonoidalCategory V] {M : Type u₃}
    [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction V M] [ActionLinear k V M]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (e : IsTensorEquivalent k Cᴹᵒᵖ (oppositeDualCat k V M)) :
    IsTensorEquivalent k C (dualTensorCat k V M) := by
  obtain ⟨F, _, ⟨hA, hL, -⟩, hF⟩ : ∃ (F : Cᴹᵒᵖ ⥤ (ModuleEnd k V M)ᴹᵒᵖ) (_ : F.Monoidal),
    IsTensorFunctor k F ∧ F.IsEquivalence := e
  have h1 : (unmopFunctor (ModuleEnd k V M)).IsEquivalence :=
    inferInstanceAs (unmopEquiv (ModuleEnd k V M)).functor.IsEquivalence
  have h2 : (mopFunctor C).IsEquivalence := inferInstanceAs (mopEquiv C).functor.IsEquivalence
  have h3 : (unmopMap F).IsEquivalence := inferInstance
  have h4 : (unmopEquiv C).functor.Additive :=
    (unmopEquiv C).fullyFaithfulFunctor.additive_ofFullyFaithful
  have h5 : (mopFunctor C).Additive := (unmopEquiv C).inverse_additive
  have h6 : (unmopEquiv C).functor.Linear k := ⟨fun {X Y} f r =>
    (unmopEquiv C).fullyFaithfulFunctor.homEquiv.apply_symm_apply _⟩
  have h7 : (mopFunctor C).Linear k := inferInstanceAs ((unmopEquiv C).inverse.Linear k)
  have h8 : (unmopFunctor (ModuleEnd k V M)).Additive := ⟨rfl⟩
  have h9 : (unmopFunctor (ModuleEnd k V M)).Linear k := ⟨fun _ _ => rfl⟩
  let _ : (unmopMap F).Monoidal := unmopMapMonoidal F
  change ∃ (G : C ⥤ ModuleEnd k V M) (_ : G.Monoidal), IsTensorFunctor k G ∧ G.IsEquivalence
  exact ⟨unmopMap F, unmopMapMonoidal F, IsTensorFunctor.of_isEquivalence _, h3⟩

end Mop

variable {k : Type w} [Field k] [IsAlgClosed k] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {G : Type} [Group G] [Finite G] (ω : mulCocycles₃ G kˣ) (M : Type u₂) [Category.{v₂} M]
  [Preadditive M] [Linear k M] [MonoidalLeftAction (VecG k ω) M]
  [IsModuleCategory k (VecG k ω) M] [IsSemisimple M]

/-- The centre of a fusion category that is tensor equivalent to the dual of `Vec_G^ω` with
respect to a nonzero semisimple module category has a Lagrangian subcategory. -/
theorem exists_isLagrangianSubcategory_of_dual_vecG (hM : ¬ ∀ m : M, IsZero m)
    (e : IsTensorEquivalent k C (dualTensorCat k (VecG k ω) M)) :
    ∃ E : ObjectProperty (DrinfeldCenter C), IsLagrangianSubcategory k E := by
  obtain ⟨m, hm⟩ := not_forall.1 hM
  have := DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k (VecG k ω) M
  have := DoubleCentralizer.monoidalLinear_moduleEnd_mop k (VecG k ω) M
  refine exists_isLagrangianSubcategory_of_isBraidedEquivalent
    (DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent (DrinfeldCenter.isInherited k C)
      (DrinfeldCenter.isInherited k (ModuleEnd k (VecG k ω) M)) e) ?_
  refine exists_isLagrangianSubcategory_of_revBraided
    (exists_isLagrangianSubcategory_of_isBraidedEquivalent
      (isBraidedEquivalent_rev_center_moduleEnd_mop k (VecG k ω) M) ?_)
  exact exists_isLagrangianSubcategory_of_isBraidedEquivalent
    (DoubleCentralizer.isBraidedEquivalent_center_moduleEnd_mop k (VecG k ω) M m hm).symm
    ⟨_, VecG.isLagrangianSubcategory_centerDegreeOne⟩

variable [CharZero k] [IsFusion k C]

/-- A fusion category that is tensor equivalent to the dual of `Vec_G^ω` with respect to a nonzero
semisimple module category, with composition as tensor product, is group-theoretical. -/
theorem isGroupTheoretical_of_dual_vecG (hM : ¬ ∀ m : M, IsZero m)
    (e : IsTensorEquivalent k C (dualTensorCat k (VecG k ω) M)) : IsGroupTheoretical k C := by
  obtain ⟨E, hE⟩ := exists_isLagrangianSubcategory_of_dual_vecG C ω M hM e
  exact (GroupTheoretical.exists_vecG_dual k C E hE).2

/-- A fusion category that is tensor equivalent to the dual of `Vec_G^ω` with respect to a nonzero
semisimple module category, with the opposite of composition as tensor product, is
group-theoretical. -/
theorem isGroupTheoretical_of_oppositeDual_vecG (hM : ¬ ∀ m : M, IsZero m)
    (e : IsTensorEquivalent k C (oppositeDualCat k (VecG k ω) M)) : IsGroupTheoretical k C := by
  obtain ⟨m, hm⟩ := not_forall.1 hM
  have := DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k (VecG k ω) M
  have := DoubleCentralizer.monoidalLinear_moduleEnd_mop k (VecG k ω) M
  obtain ⟨E, hE⟩ := exists_isLagrangianSubcategory_of_isBraidedEquivalent
    (DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent (DrinfeldCenter.isInherited k C)
      (DrinfeldCenter.isInherited k (ModuleEnd k (VecG k ω) M)ᴹᵒᵖ) e)
    (exists_isLagrangianSubcategory_of_isBraidedEquivalent
      (DoubleCentralizer.isBraidedEquivalent_center_moduleEnd_mop k (VecG k ω) M m hm).symm
      ⟨_, VecG.isLagrangianSubcategory_centerDegreeOne⟩)
  exact (GroupTheoretical.exists_vecG_dual k C E hE).2

end FurtherNotions
