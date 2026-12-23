import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ExteriorClasses

/-!
# Functors between sheaves in terms of colours

The homotopy category of sheaves is equivalent to its monoidal form, whose objects are the colours.
Functors of homotopy categories of sheaves that are inverse images tensored with a fixed sheaf have
the same form on colours.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_colours_iso`: on inverse images.
* `SatakeTheory.CoarseFunctor.nonempty_colours_tensor_iso`: on inverse images tensored with a sheaf.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Functors that agree with two others along equivalences. -/
def alongEquivalencesIso {𝒯 𝒴 𝒲 𝒯' 𝒴' 𝒲' : Type*} [Category* 𝒯] [Category* 𝒴] [Category* 𝒲]
    [Category* 𝒯'] [Category* 𝒴'] [Category* 𝒲'] {T : 𝒯 ⥤ 𝒯'} [T.IsEquivalence] {Y : 𝒴 ⥤ 𝒴'}
    [Y.IsEquivalence] {W : 𝒲 ⥤ 𝒲'} {A : 𝒯 ⥤ 𝒴} {A' : 𝒯' ⥤ 𝒴'} {B : 𝒯 ⥤ 𝒲} {B' : 𝒯' ⥤ 𝒲'}
    {Φ : 𝒴 ⥤ 𝒲} (a : A ⋙ Y ≅ T ⋙ A') (b : B ⋙ W ≅ T ⋙ B') (i : A ⋙ Φ ≅ B) :
    A' ⋙ Y.inv ⋙ Φ ⋙ W ≅ B' :=
  ((Functor.whiskeringLeft _ _ _).obj T).preimageIso
    (Functor.isoWhiskerRight a.symm (Y.inv ⋙ Φ ⋙ W) ≪≫
      Functor.isoWhiskerLeft A (Functor.isoWhiskerRight Y.asEquivalence.unitIso.symm (Φ ⋙ W)) ≪≫
        Functor.isoWhiskerRight i W ≪≫ b)

/-- Values of a functor that is transported along equivalences. -/
def transportedValuesIso {𝒯 𝒴 𝒲 𝒯' 𝒴' 𝒲' ℳ : Type*} [Category* 𝒯] [Category* 𝒴] [Category* 𝒲]
    [Category* 𝒯'] [Category* 𝒴'] [Category* 𝒲'] [Category* ℳ] {T : 𝒯 ⥤ 𝒯'} {Y : 𝒴 ⥤ 𝒴'}
    [Y.IsEquivalence] (W : 𝒲 ⥤ 𝒲') [W.IsEquivalence] {A : 𝒯 ⥤ 𝒴} {A' : 𝒯' ⥤ 𝒴'} {B : 𝒯 ⥤ 𝒲}
    {Φ : 𝒴 ⥤ 𝒲} (H : 𝒲 ⥤ ℳ) (a : A ⋙ Y ≅ T ⋙ A') (i : A ⋙ Φ ≅ B) :
    T ⋙ A' ⋙ (Y.inv ⋙ Φ ⋙ W) ⋙ W.inv ⋙ H ≅ B ⋙ H :=
  Functor.isoWhiskerRight a.symm ((Y.inv ⋙ Φ ⋙ W) ⋙ W.inv ⋙ H) ≪≫ Functor.isoWhiskerLeft A
    (Functor.isoWhiskerRight Y.asEquivalence.unitIso.symm (Φ ⋙ W ⋙ W.inv ⋙ H)) ≪≫
      Functor.isoWhiskerLeft (A ⋙ Φ) (Functor.isoWhiskerRight W.asEquivalence.unitIso.symm H) ≪≫
        Functor.isoWhiskerRight i H

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W Y Z : Prestack k}

/-- Inverse images tensored with a sheaf, in terms of colours. -/
theorem nonempty_pull_tensor_toColours_iso (p : Y ⟶ Z) (V : ColoursQCoh hm Y) :
    Nonempty ((hoPull p ⋙ tensorClass (toSkeleton V)) ⋙ toColours hm Y ≅
      toColours hm Z ⋙ pullbackColourMap hm p ⋙ tensorLeft V) := by
  obtain ⟨i⟩ := nonempty_tensorClass_comp_toColours_iso V rfl
  exact ⟨Functor.isoWhiskerLeft (hoPull p) i ≪≫
    Functor.isoWhiskerRight (toColoursPull hm p) (tensorLeft V)⟩

variable {Φ : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh W)}
  {p : Y ⟶ Z} {ρ : W ⟶ Z} (V : ColoursQCoh hm W)

/-- A functor that is an inverse image tensored with a sheaf, on inverse images, in terms of
colours. -/
theorem nonempty_colours_iso (i : hoPull p ⋙ Φ ≅ hoPull ρ ⋙ tensorClass (toSkeleton V)) :
    Nonempty (pullbackColourMap hm p ⋙ (toColours hm Y).inv ⋙ Φ ⋙ toColours hm W ≅
      pullbackColourMap hm ρ ⋙ tensorLeft V) := by
  obtain ⟨b⟩ := nonempty_pull_tensor_toColours_iso ρ V
  exact ⟨alongEquivalencesIso (toColoursPull hm p) b i⟩

/-- The same on inverse images tensored with a sheaf. -/
theorem nonempty_colours_tensor_iso (M : ColoursQCoh hm Y)
    (i : hoPull p ⋙ tensorClass (toSkeleton M) ⋙ Φ ≅ hoPull ρ ⋙ tensorClass (toSkeleton V)) :
    Nonempty (pullbackColourMap hm p ⋙ tensorRight M ⋙ (toColours hm Y).inv ⋙ Φ ⋙ toColours hm W ≅
      pullbackColourMap hm ρ ⋙ tensorLeft V) := by
  obtain ⟨a⟩ := nonempty_pull_tensor_toColours_iso p M
  obtain ⟨b⟩ := nonempty_pull_tensor_toColours_iso ρ V
  let A' := pullbackColourMap hm p
  exact ⟨alongEquivalencesIso (T := toColours hm Z) (Y := toColours hm Y) (W := toColours hm W)
    (A := hoPull p ⋙ tensorClass (toSkeleton M)) (A' := A' ⋙ tensorRight M)
    (a ≪≫ Functor.isoWhiskerLeft _
      (Functor.isoWhiskerLeft A' (BraidedCategory.tensorLeftIsoTensorRight M))) b i⟩

end SatakeTheory.CoarseFunctor

end
