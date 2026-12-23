/-
Indecomposability of monoidal categories passes along equivalences and to the opposite.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.Lemmas.DrinfeldCenter.Transport
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Indecomposability along monoidal equivalences

* `CategoryTheory.MonoidalCategory.IsIndecomposable.of_equivalence`: a monoidal category
  monoidally equivalent to an indecomposable one is indecomposable, also when its objects lie in
  another universe.
* `CategoryTheory.MonoidalCategory.IsIndecomposable.mop`: so is the monoidal opposite of an
  indecomposable one.
-/

open CategoryTheory.Limits

namespace CategoryTheory.MonoidalCategory

open MonoidalOpposite
open Functor.LaxMonoidal Functor.Monoidal

universe v u u'

noncomputable section

/-- A monoidal category equivalent to an indecomposable one is indecomposable. -/
theorem IsIndecomposable.of_equivalence {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {C' : Type u'} [Category.{v} C'] [MonoidalCategory C'] (F : C ⥤ C') [F.Monoidal]
    [F.IsEquivalence] (h : IsIndecomposable C) : IsIndecomposable C' := by
  refine ⟨?_, fun C₁ C₂ _ _ _ _ ⟨E⟩ => ?_⟩
  · obtain ⟨X, hX⟩ := h.1
    exact ⟨F.obj X, fun h0 => hX (IsZero.of_full_of_faithful_of_isZero F X h0)⟩
  let G : C ⥤ C₁ × C₂ := F ⋙ E.toEquivalence.functor
  let I₁ := inducedFunctor fun X : C => (G.obj X).1
  let I₂ := inducedFunctor fun X : C => (G.obj X).2
  have : I₁.EssSurj := ⟨fun Y => ⟨G.objPreimage (Y, 𝟙_ C₂),
    ⟨(Prod.fst C₁ C₂).mapIso (G.objObjPreimageIso (Y, 𝟙_ C₂))⟩⟩⟩
  have : I₂.EssSurj := ⟨fun Y => ⟨G.objPreimage (𝟙_ C₁, Y),
    ⟨(Prod.snd C₁ C₂).mapIso (G.objObjPreimageIso (𝟙_ C₁, Y))⟩⟩⟩
  have : I₁.IsEquivalence := { }
  have : I₂.IsEquivalence := { }
  let e₁ := I₁.asEquivalence.symm
  let e₂ := I₂.asEquivalence.symm
  let H : C ⥤ Monoidal.Transported e₁ × Monoidal.Transported e₂ :=
    G ⋙ (Monoidal.equivalenceTransported e₁).functor.prod
      (Monoidal.equivalenceTransported e₂).functor
  have : ((Monoidal.equivalenceTransported e₁).functor.prod
      (Monoidal.equivalenceTransported e₂).functor).IsEquivalence :=
    (Equivalence.prod (Monoidal.equivalenceTransported e₁)
      (Monoidal.equivalenceTransported e₂)).isEquivalence_functor
  have : H.IsEquivalence := inferInstanceAs (G ⋙ _).IsEquivalence
  let eH := H.asEquivalence
  let hH : (G ⋙ (Monoidal.equivalenceTransported e₁).functor.prod
      (Monoidal.equivalenceTransported e₂).functor).Monoidal := inferInstance
  let _ : eH.functor.Monoidal := hH
  let _ := eH.inverseMonoidal
  rcases h.2 (Monoidal.Transported e₁) (Monoidal.Transported e₂)
    ⟨{ toEquivalence := eH, isMonoidal := TensorCat.isMonoidal_inverseMonoidal eH }⟩
    with h₁ | h₂
  · exact Or.inl fun X => IsZero.of_full_of_faithful_of_isZero e₁.functor X (h₁ _)
  · exact Or.inr fun X => IsZero.of_full_of_faithful_of_isZero e₂.functor X (h₂ _)

/-- The monoidal opposite of an indecomposable monoidal category is indecomposable. -/
theorem IsIndecomposable.mop {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (h : IsIndecomposable C) : IsIndecomposable Cᴹᵒᵖ := by
  refine ⟨?_, fun C₁ C₂ _ _ _ _ ⟨E⟩ => ?_⟩
  · obtain ⟨X, hX⟩ := h.1
    exact ⟨MonoidalOpposite.mop X, fun h0 =>
      have : (mopFunctor C).IsEquivalence := (mopEquiv C).isEquivalence_functor
      hX (IsZero.of_full_of_faithful_of_isZero (mopFunctor C) X h0)⟩
  let F := E.toEquivalence.functor
  let G : C ⥤ C₁ᴹᵒᵖ × C₂ᴹᵒᵖ :=
    mopFunctor C ⋙ F ⋙ (mopFunctor C₁).prod (mopFunctor C₂)
  have : ((mopFunctor C₁).prod (mopFunctor C₂)).IsEquivalence :=
    (Equivalence.prod (mopEquiv C₁) (mopEquiv C₂)).isEquivalence_functor
  have : (mopFunctor C).IsEquivalence := (mopEquiv C).isEquivalence_functor
  have : G.IsEquivalence := inferInstanceAs (_ ⋙ F ⋙ _).IsEquivalence
  let eG := G.asEquivalence
  let core : G.CoreMonoidal :=
    { εIso := Iso.prod ((Prod.fst C₁ C₂).mapIso (εIso F)).mop
        ((Prod.snd C₁ C₂).mapIso (εIso F)).mop
      μIso := fun X Y => Iso.prod
        ((Prod.fst C₁ C₂).mapIso (μIso F (MonoidalOpposite.mop Y) (MonoidalOpposite.mop X))).mop
        ((Prod.snd C₁ C₂).mapIso (μIso F (MonoidalOpposite.mop Y) (MonoidalOpposite.mop X))).mop
      μIso_hom_natural_left := fun f Z => Prod.hom_ext
        (MonoidalOpposite.hom_ext (congrArg (Prod.fst C₁ C₂).map
          (μ_natural_right F (MonoidalOpposite.mop Z) f.mop)))
        (MonoidalOpposite.hom_ext (congrArg (Prod.snd C₁ C₂).map
          (μ_natural_right F (MonoidalOpposite.mop Z) f.mop)))
      μIso_hom_natural_right := fun Z f => Prod.hom_ext
        (MonoidalOpposite.hom_ext (congrArg (Prod.fst C₁ C₂).map
          (μ_natural_left F f.mop (MonoidalOpposite.mop Z))))
        (MonoidalOpposite.hom_ext (congrArg (Prod.snd C₁ C₂).map
          (μ_natural_left F f.mop (MonoidalOpposite.mop Z))))
      associativity := fun X Y Z => by
        have h := associativity_inv F (MonoidalOpposite.mop Z) (MonoidalOpposite.mop Y)
          (MonoidalOpposite.mop X)
        exact Prod.hom_ext
          (MonoidalOpposite.hom_ext (congrArg (Prod.fst C₁ C₂).map h))
          (MonoidalOpposite.hom_ext (congrArg (Prod.snd C₁ C₂).map h))
      left_unitality := fun X => Prod.hom_ext
        (MonoidalOpposite.hom_ext (congrArg (Prod.fst C₁ C₂).map (right_unitality F (MonoidalOpposite.mop X))))
        (MonoidalOpposite.hom_ext (congrArg (Prod.snd C₁ C₂).map (right_unitality F (MonoidalOpposite.mop X))))
      right_unitality := fun X => Prod.hom_ext
        (MonoidalOpposite.hom_ext (congrArg (Prod.fst C₁ C₂).map (left_unitality F (MonoidalOpposite.mop X))))
        (MonoidalOpposite.hom_ext
          (congrArg (Prod.snd C₁ C₂).map (left_unitality F (MonoidalOpposite.mop X)))) }
  let _ : eG.functor.Monoidal := core.toMonoidal
  let _ := eG.inverseMonoidal
  rcases h.2 C₁ᴹᵒᵖ C₂ᴹᵒᵖ
    ⟨{ toEquivalence := eG, isMonoidal := TensorCat.isMonoidal_inverseMonoidal eG }⟩
    with h₁ | h₂
  · have : (mopFunctor C₁).IsEquivalence := (mopEquiv C₁).isEquivalence_functor
    exact Or.inl fun X => IsZero.of_full_of_faithful_of_isZero (mopFunctor C₁) X (h₁ _)
  · have : (mopFunctor C₂).IsEquivalence := (mopEquiv C₂).isEquivalence_functor
    exact Or.inr fun X => IsZero.of_full_of_faithful_of_isZero (mopFunctor C₂) X (h₂ _)

end

end CategoryTheory.MonoidalCategory
