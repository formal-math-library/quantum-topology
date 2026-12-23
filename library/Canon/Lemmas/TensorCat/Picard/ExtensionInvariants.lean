/-
What a braided G-crossed extension imposes on the group and on the extended category.
-/
import Canon.TensorCat.Picard.CrossedExtension
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.NilpotentExtension

/-!
# Consequences of having a braided G-crossed extension

* `TensorCat.BraidedGCrossedExtension.finite`: only finite groups have extensions, a fusion
  category being faithfully graded by finite groups only.
* `TensorCat.Grading.isFusion_component_one`: the component of degree `1` of a graded fusion
  category is a fusion category, over any field.
* `TensorCat.BraidedGCrossedExtension.isFusion`: only fusion categories have extensions.
* `TensorCat.BraidedGCrossedExtension.bijective_algebraMap_unit`: an extended category has only
  scalars as endomorphisms of the unit, as the trivial component has.
-/

noncomputable section

universe w w' v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace TensorCat

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

variable (k) in
/-- The component of degree `1` of a graded fusion category is a fusion category: it contains the
duals of its objects. -/
theorem Grading.isFusion_component_one [IsFusion k C] (γ : Grading G C) :
    IsFusion k (γ.component 1).FullSubcategory := by
  let := IsLocallyFinite.toAbelian k C
  let := IsMultitensor.rigidCategory k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  exact SemisimpleAbelian.isFusion_fullSubcategory k (γ.component 1)
    ⟨{ rightDual := fun X =>
          { rightDual := ⟨(X.obj)ᘁ, γ.rightDual_mem X.property⟩
            exact := (γ.component 1).exactPairingFullSubcategory X ⟨_, _⟩ }
       leftDual := fun X =>
          { leftDual := ⟨ᘁ(X.obj), γ.leftDual_mem X.property⟩
            exact := (γ.component 1).exactPairingFullSubcategory ⟨_, _⟩ X } }⟩

namespace BraidedGCrossedExtension

variable [BraidedCategory C]

/-- Only finite groups have extensions. -/
theorem finite (E : BraidedGCrossedExtension k G C) : Finite G :=
  E.total.crossed.grading.finite_of_isFusion k E.isFaithful

/-- Only fusion categories have extensions. -/
theorem isFusion (E : BraidedGCrossedExtension k G C) : IsFusion k C :=
  have := E.total.isFusion
  have := E.total.crossed.grading.isFusion_component_one k
  IsTensorEquivalent.isFusion
    (IsTensorEquivalent.symm ⟨E.emb, E.monoidal, E.isTensorFunctor, E.isEquivalence⟩)

/-- In a category with an extension the scalars are all endomorphisms of the unit. -/
theorem bijective_algebraMap_unit (E : BraidedGCrossedExtension k G C) :
    Function.Bijective (algebraMap k (End (𝟙_ C))) :=
  E.isFusion.unit_end

end BraidedGCrossedExtension

end TensorCat

end
