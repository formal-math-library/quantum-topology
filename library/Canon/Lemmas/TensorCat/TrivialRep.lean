/-
The functor of trivial representations, a tensor functor from vector spaces to the
representations of a group.
-/
import Canon.TensorCat.Basic
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.MonoidRep
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.RepresentationTheory.FDRep

/-!
# The functor of trivial representations

For a field `k` and a group `G`, the finite-dimensional representations `FDRep k G` form a
tensor category, and a finite-dimensional vector space with the trivial action of `G` is a
representation.

* `TensorCat.instIsTensorFDRep`: `FDRep k G` is a tensor category.
* `TensorCat.trivialRep k G`: the functor from the finite-dimensional vector spaces to
  `FDRep k G` that gives a vector space the trivial action.  It is monoidal with identity
  structure morphisms, linear, faithful and exact: a tensor functor.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

variable (k : Type u) [Field k] (G : Type v) [Group G]

/-- The finite-dimensional representations of a group over a field are a tensor category. -/
instance instIsTensorFDRep : IsTensor k (FDRep k G) where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom := fun _ _ => inferInstance
  hasFiniteLength :=
    fdRep_induction_simple_extension k G HasFiniteLength.zero HasFiniteLength.step
  rigid := fdRep_nonempty_rigidCategory k G
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  unit_end := fdRep_unit_end_bijective k G

/-- The functor that gives a finite-dimensional vector space the trivial action of `G`. -/
def trivialRep : FGModuleCat.{u} k ⥤ FDRep k G where
  obj V := Action.trivial G V
  map {V W} f :=
    { hom := f
      comm := fun _ => (Category.id_comp f).trans (Category.comp_id f).symm }

/-- Forgetting the action of a trivial representation gives back the vector space. -/
theorem trivialRep_comp_forget :
    trivialRep k G ⋙ Action.forget (FGModuleCat.{u} k) G = 𝟭 _ :=
  rfl

/-- The functor of trivial representations is monoidal, with identity structure morphisms. -/
instance trivialRep_monoidal : (trivialRep k G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl _) (fun g => by
        change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
        rfl)
      μIso := fun X Y => Action.mkIso (Iso.refl _) (fun g => by
        change (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
        simp)
      μIso_hom_natural_left := fun {X Y} f Z => by
        apply Action.Hom.ext
        change (f ▷ Z) ≫ 𝟙 _ = 𝟙 _ ≫ (f ▷ Z)
        simp
      μIso_hom_natural_right := fun {X Y} Z f => by
        apply Action.Hom.ext
        change (Z ◁ f) ≫ 𝟙 _ = 𝟙 _ ≫ (Z ◁ f)
        simp
      associativity := fun X Y Z => by
        apply Action.Hom.ext
        simp only [Action.comp_hom, Action.associator_hom_hom, Action.whiskerRight_hom,
          Action.whiskerLeft_hom]
        change (𝟙 (X ⊗ Y) ▷ Z) ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        apply Action.Hom.ext
        simp only [Action.comp_hom, Action.leftUnitor_hom_hom, Action.whiskerRight_hom]
        change (λ_ X).hom = (𝟙 (𝟙_ _) ▷ X) ≫ 𝟙 _ ≫ (λ_ X).hom
        simp
      right_unitality := fun X => by
        apply Action.Hom.ext
        simp only [Action.comp_hom, Action.rightUnitor_hom_hom, Action.whiskerLeft_hom]
        change (ρ_ X).hom = (X ◁ 𝟙 (𝟙_ _)) ≫ 𝟙 _ ≫ (ρ_ X).hom
        simp }

/-- The functor of trivial representations is additive. -/
instance trivialRep_additive : (trivialRep k G).Additive where
  map_add := rfl

/-- The functor of trivial representations is linear. -/
instance trivialRep_linear : (trivialRep k G).Linear k where
  map_smul _ _ := rfl

/-- The functor of trivial representations is faithful. -/
instance trivialRep_faithful : (trivialRep k G).Faithful where
  map_injective h := congrArg Action.Hom.hom h

/-- The functor of trivial representations preserves finite limits: limits of representations
are computed on the underlying vector spaces. -/
instance trivialRep_preservesFiniteLimits : PreservesFiniteLimits (trivialRep k G) :=
  ⟨fun _ _ _ => Action.preservesLimitsOfShape_of_preserves _
    (inferInstanceAs (PreservesLimitsOfShape _ (𝟭 (FGModuleCat.{u} k))))⟩

/-- The functor of trivial representations preserves finite colimits. -/
instance trivialRep_preservesFiniteColimits : PreservesFiniteColimits (trivialRep k G) :=
  ⟨fun _ _ _ => Action.preservesColimitsOfShape_of_preserves _
    (inferInstanceAs (PreservesColimitsOfShape _ (𝟭 (FGModuleCat.{u} k))))⟩

end TensorCat
