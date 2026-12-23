import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-!
# Right derived functors and equivalences

Let two functors correspond to each other under equivalences of their sources and targets, which are
compatible with the localisations. Then their right derived functors correspond to each other.

## Main results

* `WebsterWilliamson.hasRightDerivedFunctor_of_equivalence`: one functor has a right derived
  functor, if the other has.
* `WebsterWilliamson.nonempty_iso_of_isRightDerivedFunctor`: the right derived functors correspond.
-/

open CategoryTheory Functor

namespace WebsterWilliamson

variable {C C' D D' H H' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
  [Category* H] [Category* H'] {L : C ⥤ D} {L' : C' ⥤ D'} {F : C ⥤ H} {F' : C' ⥤ H'} {G : H ⥤ H'}
  [G.IsEquivalence]

variable (L F G) in
instance : (LeftExtension.postcompose₂ L F G).IsEquivalence := by
  have h (β : (whiskeringLeft C D H).obj L ⋙ (whiskeringRight C H H').obj G ⟶
      (whiskeringRight D H H').obj G ⋙ (whiskeringLeft C D H').obj L)
      (h : ∀ K, IsIso (β.app K)) : IsIso β := NatIso.isIso_of_isIso_app β
  have := h { app K := (associator L K G).hom } fun _ ↦ inferInstance
  apply StructuredArrow.isEquivalenceMap₂

variable {W : MorphismProperty C} {W' : MorphismProperty C'} [L.IsLocalization W]
  [L'.IsLocalization W'] {E : C ⥤ C'} [E.IsEquivalence] {E₁ : D ⥤ D'} [E₁.IsEquivalence]
  (i : L ⋙ E₁ ≅ E ⋙ L') (φ : F ⋙ G ≅ E ⋙ F')

include i φ

/-- A functor has a right derived functor, if it corresponds to such a functor under equivalences of
the sources and the targets. -/
theorem hasRightDerivedFunctor_of_equivalence [F.HasRightDerivedFunctor W] :
    F'.HasRightDerivedFunctor W' := by
  have h := HasRightDerivedFunctor.hasLeftKanExtension F L W
  have h₁ := (hasLeftExtension_iff_of_iso₂ L φ).1
    ((LeftExtension.postcompose₂ L F G).asEquivalence.hasInitial_iff.1 h)
  have h₂ : (E ⋙ L').HasLeftKanExtension (E ⋙ F') := (hasLeftExtension_iff_postcomp₁ i _).2 h₁
  exact (hasRightDerivedFunctor_iff F' L' W').2
    ((LeftExtension.precomp L' F' E).asEquivalence.hasInitial_iff.2 h₂)

/-- The right derived functors of two functors correspond to each other, if the functors do under
equivalences of the sources and the targets. -/
theorem nonempty_iso_of_isRightDerivedFunctor {RF : D ⥤ H} (α : F ⟶ L ⋙ RF)
    [RF.IsRightDerivedFunctor α W] {RF' : D' ⥤ H'} (α' : F' ⟶ L' ⋙ RF')
    [RF'.IsRightDerivedFunctor α' W'] : Nonempty (RF ⋙ G ≅ E₁ ⋙ RF') := by
  have h := (IsRightDerivedFunctor.isLeftKanExtension RF α W).nonempty_isUniversal.some
  have h₁ := (isLeftKanExtension_iff_precomp RF' E α').1
    (IsRightDerivedFunctor.isLeftKanExtension RF' α' W')
  have h₂ := (isLeftKanExtension_iff_postcomp₁ E₁ i _).1 h₁
  have h₃ : (RF ⋙ G).IsLeftKanExtension (whiskerRight α G ≫ (associator _ _ _).hom) :=
    ⟨⟨(h.isInitialObj (LeftExtension.postcompose₂ L F G)).ofIso
      (LeftExtension.postcompose₂ObjMkIso G α)⟩⟩
  exact ⟨leftKanExtensionUniqueOfIso (RF ⋙ G) (whiskerRight α G ≫ (associator _ _ _).hom) φ
    (E₁ ⋙ RF') ((whiskerLeft E α' ≫ (associator _ _ _).inv) ≫ whiskerRight i.inv _ ≫
      (associator _ _ _).hom)⟩

end WebsterWilliamson
