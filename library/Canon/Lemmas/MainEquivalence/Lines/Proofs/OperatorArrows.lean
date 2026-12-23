import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineOperatorLaws

/-!
# Maps that are multiplication with the class of a line

A map of sheaves may be multiplication with the class of a line up to isomorphisms at both ends.
This passes to inverse images, and back along those that are equivalences.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_map_lineOperator_iso`: inverse images of the multiplication.
* `SatakeTheory.MainEquivalence.nonempty_map_iso_app`,
  `SatakeTheory.MainEquivalence.nonempty_iso_app_of_map`: the same for maps, with any transformation.
-/

noncomputable section

universe u v₁ v₂ u₁ u₂

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  ClassicalLanglands LanglandsStatement

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

section Arrows

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {G : C ⥤ D} {T : C ⥤ C}
  {τ : 𝟭 C ⟶ T} {T' : D ⥤ D} {τ' : 𝟭 D ⟶ T'}

/-- The components of a transformation at isomorphic objects. -/
theorem nonempty_app_iso_app (τ : 𝟭 C ⟶ T) {A B : C} (i : A ≅ B) :
    Nonempty (Arrow.mk (τ.app A) ≅ Arrow.mk (τ.app B)) :=
  ⟨Arrow.isoMk i (T.mapIso i) (τ.naturality i.hom)⟩

/-- A map followed by an isomorphism. -/
theorem nonempty_iso_of_eq_comp {A B B' : C} {f : A ⟶ B'} {g : A ⟶ B} {i : B ⟶ B'} [IsIso i]
    (h : f = g ≫ i) : Nonempty (Arrow.mk f ≅ Arrow.mk g) :=
  ⟨(Arrow.isoMk (Iso.refl A) (asIso i) ((Category.id_comp f).trans h)).symm⟩

variable (h : ∀ A, Nonempty (Arrow.mk (G.map (τ.app A)) ≅ Arrow.mk (τ'.app (G.obj A))))
  {A B : C} {φ : A ⟶ B}

include h

/-- Images of maps that are components of a transformation up to isomorphisms. -/
theorem nonempty_map_iso_app {A' : C} (hφ : Nonempty (Arrow.mk φ ≅ Arrow.mk (τ.app A'))) :
    Nonempty (Arrow.mk (G.map φ) ≅ Arrow.mk (τ'.app (G.obj A))) := by
  obtain ⟨i⟩ := hφ
  obtain ⟨j⟩ := nonempty_app_iso_app τ (Arrow.leftFunc.mapIso i).symm
  obtain ⟨l⟩ := h A
  exact ⟨G.mapArrow.mapIso (i ≪≫ j) ≪≫ l⟩

/-- Maps whose images under an equivalence are components of a transformation up to
isomorphisms. -/
theorem nonempty_iso_app_of_map [hG : G.IsEquivalence] {A' : D}
    (hφ : Nonempty (Arrow.mk (G.map φ) ≅ Arrow.mk (τ'.app A'))) :
    Nonempty (Arrow.mk φ ≅ Arrow.mk (τ.app A)) := by
  obtain ⟨i⟩ := hφ
  obtain ⟨j⟩ := nonempty_app_iso_app τ' (Arrow.leftFunc.mapIso i).symm
  obtain ⟨l⟩ := h A
  exact ⟨G.mapArrow.preimageIso (i ≪≫ j ≪≫ l.symm)⟩

end Arrows

section Lines

variable {k : Type u} [Field k] [CharZero k] {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  {c : unitSheaf (linePrestack k).deRham ⟶
    (LanglandsSpectral.hoPullback (Prestack.toPoint (linePrestack k).deRham)).obj L}
  {Y Z : ClassicalPrestack k} {M : StackLine Z} {N : StackLine Y}

/-- Multiplication with the class of a line depends on the class alone. -/
theorem lineOperator_eq_of_lineClass_eq {M N : StackLine Z} (h : M.lineClass c = N.lineClass c) :
    M.lineOperator c = N.lineOperator c := by
  rw [StackLine.lineOperator, StackLine.lineOperator, StackLine.lineArrow, StackLine.lineArrow, h]

/-- Inverse images of multiplication with the class of a line. -/
theorem nonempty_map_lineOperator_iso {F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (h : (M.pullback F).lineClass c = N.lineClass c) (A : sheafColours Z.deRham) :
    Nonempty (Arrow.mk ((colourPullback (ClassicalPrestack.deRhamMap F)).map
        ((M.lineOperator c).app A)) ≅
      Arrow.mk ((N.lineOperator c).app
        ((colourPullback (ClassicalPrestack.deRhamMap F)).obj A))) := by
  rw [← lineOperator_eq_of_lineClass_eq h]
  exact nonempty_iso_of_eq_comp (StackLine.lineOperator_pullback c F M A)

end Lines

end SatakeTheory.MainEquivalence
