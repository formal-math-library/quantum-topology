/-
Families of objects of a braided monoidal category: evaluation functors, componentwise twists
and their traces.
-/
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.TensorCat.PairCategory

/-!
# Componentwise twists on categories of families

For a set `ι` and a monoidal category `C`, the category `Discrete ι ⥤ C` of families of
objects of `C` indexed by `ι` is monoidal, braided and rigid componentwise, by Mathlib's
structures on functor categories.

* The evaluation at an index is a braided monoidal functor whose structure morphisms are
  identities (`TensorCat.evaluationMonoidal`, `TensorCat.evaluationBraided`).
* A family `θ` of automorphisms of the identity functor of `C` gives the automorphism
  `TensorCat.familyTwist θ` of the identity functor of the category of families, acting on
  the component `j` by `θ j`; evaluation at `j` carries it to `θ j`
  (`TensorCat.preservesTwist_evaluation`).
  The family of identities gives the identity (`TensorCat.familyTwist_refl`).
* It is a twist, or a ribbon structure, exactly when every `θ j` is
  (`TensorCat.isTwist_familyTwist_iff`, `TensorCat.isRibbon_familyTwist_iff`).
* Traces, dimensions and traces of double braidings are computed componentwise
  (`TensorCat.ribbonTrace_familyTwist_app`, `TensorCat.ribbonDim_familyTwist_app`,
  `TensorCat.sPairing_familyTwist_app`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

universe v v' u u'

section Evaluation

variable {J : Type u'} [Category.{v'} J] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Evaluation of functors at an object is a monoidal functor, with identities as structure
morphisms. -/
@[instance_reducible]
def evaluationMonoidal (j : J) : ((evaluation J C).obj j).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := by intros; simp
      μIso_hom_natural_right := by intros; simp
      associativity := by intros; simp
      left_unitality := by intros; simp
      right_unitality := by intros; simp }

/-- Evaluation of functors at an object is a braided monoidal functor. -/
@[instance_reducible]
def evaluationBraided [BraidedCategory C] (j : J) : ((evaluation J C).obj j).Braided :=
  { evaluationMonoidal j with
    braided := fun X Y => by
      change 𝟙 _ ≫ (β_ (X.obj j) (Y.obj j)).hom = (β_ (X.obj j) (Y.obj j)).hom ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id] }

omit [MonoidalCategory C] in
/-- Evaluation of functors at an object is essentially surjective: a constant functor
evaluates to its value. -/
theorem essSurj_evaluation (j : J) : ((evaluation J C).obj j).EssSurj :=
  ⟨fun X => ⟨(Functor.const J).obj X, ⟨Iso.refl _⟩⟩⟩

end Evaluation

section Family

variable {ι : Type u'} {C : Type u} [Category.{v} C]

/-- The automorphism of the identity functor of the category of families of objects of `C`
that acts on the component `j` of a family by the automorphism `θ j` of the identity functor
of `C`. -/
def familyTwist (θ : ι → (𝟭 C ≅ 𝟭 C)) : 𝟭 (Discrete ι ⥤ C) ≅ 𝟭 (Discrete ι ⥤ C) :=
  NatIso.ofComponents (fun F => Discrete.natIso fun j => (θ j.as).app (F.obj j)) (by
    intro F G f
    ext ⟨j⟩
    exact (θ j).hom.naturality (f.app ⟨j⟩))

/-- The component at `j` of `familyTwist θ` at a family `F` is the component of `θ j` at the object
`F j`. -/
theorem familyTwist_hom_app_app (θ : ι → (𝟭 C ≅ 𝟭 C)) (F : Discrete ι ⥤ C) (j : ι) :
    ((familyTwist θ).hom.app F).app ⟨j⟩ = (θ j).hom.app (F.obj ⟨j⟩) :=
  rfl

/-- The componentwise automorphism of the family of identities is the identity. -/
theorem familyTwist_refl :
    familyTwist (fun _ : ι => Iso.refl (𝟭 C)) = Iso.refl (𝟭 (Discrete ι ⥤ C)) := by
  ext F ⟨j⟩
  rfl

end Family

section Twist

variable {ι : Type u'} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

attribute [local instance] evaluationBraided

/-- Evaluation at `j` carries the componentwise automorphism of a family `θ` to `θ j`. -/
theorem preservesTwist_evaluation (θ : ι → (𝟭 C ≅ 𝟭 C)) (j : ι) :
    PreservesTwist ((evaluation (Discrete ι) C).obj ⟨j⟩) (familyTwist θ) (θ j) :=
  fun _ => rfl

/-- The componentwise automorphism of a family of twists is a twist. -/
theorem isTwist_familyTwist {θ : ι → (𝟭 C ≅ 𝟭 C)} (h : ∀ j, IsTwist (θ j)) :
    IsTwist (familyTwist θ) := by
  intro X Y
  ext ⟨j⟩
  exact h j (X.obj ⟨j⟩) (Y.obj ⟨j⟩)

/-- The componentwise automorphism of a family `θ` is a twist exactly when every `θ j` is. -/
theorem isTwist_familyTwist_iff (θ : ι → (𝟭 C ≅ 𝟭 C)) :
    IsTwist (familyTwist θ) ↔ ∀ j, IsTwist (θ j) :=
  ⟨fun h j =>
    haveI := essSurj_evaluation (J := Discrete ι) (C := C) ⟨j⟩
    IsTwist.map_of_essSurj _ (preservesTwist_evaluation θ j) h, isTwist_familyTwist⟩

variable [RightRigidCategory C]

/-- The componentwise automorphism of a family of ribbon structures is a ribbon structure. -/
theorem isRibbon_familyTwist {θ : ι → (𝟭 C ≅ 𝟭 C)} (h : ∀ j, IsRibbon (θ j)) :
    IsRibbon (familyTwist θ) := by
  refine ⟨isTwist_familyTwist fun j => (h j).1, fun X =>
    rightAdjointMate_app_of_exactPairing (familyTwist θ) X (Xᘁ : Discrete ι ⥤ C) ?_⟩
  ext ⟨j⟩
  exact (h j).whiskerRight_app_comp_evaluation (X.obj ⟨j⟩) ((X.obj ⟨j⟩)ᘁ : C)

/-- The componentwise automorphism of a family `θ` is a ribbon structure exactly when every
`θ j` is. -/
theorem isRibbon_familyTwist_iff (θ : ι → (𝟭 C ≅ 𝟭 C)) :
    IsRibbon (familyTwist θ) ↔ ∀ j, IsRibbon (θ j) :=
  ⟨fun h j =>
    haveI := essSurj_evaluation (J := Discrete ι) (C := C) ⟨j⟩
    IsRibbon.map_of_essSurj _ (preservesTwist_evaluation θ j) h, isRibbon_familyTwist⟩

/-- The trace of an endomorphism of a family with respect to the componentwise automorphism
is computed componentwise. -/
theorem ribbonTrace_familyTwist_app (θ : ι → (𝟭 C ≅ 𝟭 C)) {X : Discrete ι ⥤ C} (f : X ⟶ X)
    (j : ι) : (ribbonTrace (familyTwist θ) f).app ⟨j⟩ = ribbonTrace (θ j) (f.app ⟨j⟩) := by
  have h := ribbonTrace_map ((evaluation (Discrete ι) C).obj ⟨j⟩) (preservesTwist_evaluation θ j) f
  change ribbonTrace (θ j) (f.app ⟨j⟩) = 𝟙 _ ≫ (ribbonTrace (familyTwist θ) f).app ⟨j⟩ ≫ 𝟙 _ at h
  rw [Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- The dimension of a family with respect to the componentwise automorphism is computed
componentwise. -/
theorem ribbonDim_familyTwist_app (θ : ι → (𝟭 C ≅ 𝟭 C)) (X : Discrete ι ⥤ C) (j : ι) :
    (ribbonDim (familyTwist θ) X).app ⟨j⟩ = ribbonDim (θ j) (X.obj ⟨j⟩) :=
  ribbonTrace_familyTwist_app θ (𝟙 X) j

/-- The trace of the double braiding of two families with respect to the componentwise
automorphism is computed componentwise. -/
theorem sPairing_familyTwist_app (θ : ι → (𝟭 C ≅ 𝟭 C)) (X Y : Discrete ι ⥤ C) (j : ι) :
    (sPairing (familyTwist θ) X Y).app ⟨j⟩ = sPairing (θ j) (X.obj ⟨j⟩) (Y.obj ⟨j⟩) :=
  ribbonTrace_familyTwist_app θ ((β_ X Y).hom ≫ (β_ Y X).hom) j

end Twist

end TensorCat
