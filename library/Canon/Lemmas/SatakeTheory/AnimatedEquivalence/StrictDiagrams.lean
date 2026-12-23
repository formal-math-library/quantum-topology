import Canon.Lemmas.DerivedGeometry.EtaleLift.PointsInvertible
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.DiagramEvaluation
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.DiagramRectification.Localization
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsSpectral.LS.DiagramCurry

/-!
# Functors to spaces are strict diagrams up to equivalence

Every functor from the opposite of a small category to the infinity-category of spaces is equivalent
to that of a strict diagram of Kan complexes: functors are left fibrations up to equivalence, and
every left fibration is equivalent to the sections of a strict diagram.  Strict diagrams joined by a
span of pointwise weak equivalences give equivalent functors.

## Main results

* `SatakeTheory.AnimatedEquivalence.exists_iso_strictDiagram`
* `SatakeTheory.AnimatedEquivalence.nonempty_iso_of_span`

See more: Lurie, *Higher topos theory*, Proposition 4.2.4.4.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SimplicialCategory Opposite InfinityFoundations InfinityCat InfinityCat.LeftStraighten
  DerivedGeometry InfinityCat.DiagramRectification
open InfinityCat.LeftClass (hoObj)

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

/-- A map of left fibrations which is a weak equivalence on every fibre gives an invertible
edge. -/
theorem exists_invStruct_of_fibrewise {S : SSet.{u}} {X Y : SSet.LFib S} (f : X ⟶ Y)
    (hf : SSet.LFib.fibrewiseWeakEquivalences S f) :
    ∃ e : SSet.Edge (X := SSet.LFib.nerve S)
      ((CoherentNerve.ofNerve (SSet.LFib S)).app _ (nerveEquiv.symm X))
      ((CoherentNerve.ofNerve (SSet.LFib S)).app _ (nerveEquiv.symm Y)), Nonempty e.InvStruct := by
  obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
    SSet.leftFibrations.exists_inverse_over X.property Y.property f.hom.left (Over.w f.hom) hf
  let g' : Y ⟶ X := ObjectProperty.homMk (Over.homMk g hg)
  have : SSet.KanComplex (sHom X X) := SSet.kanComplex_overSHom X.obj X.obj X.property
  obtain ⟨e, he₁, he₀⟩ := SSet.LFib.exists_edge_of_homotopy (f := f ≫ g') (g := 𝟙 X) Φ hΦ₀ hΦ₁ hΦ
  obtain ⟨e', -, -, -⟩ := InfinityCat.isInvertibleEdge_of_kanComplex
    (SSet.Edge.mk (X := sHom X X) (x₀ := homEquiv' X X (f ≫ g')) (x₁ := homEquiv' X X (𝟙 X))
      e he₁ he₀)
  obtain ⟨t, ht₁, ht₀⟩ := SSet.LFib.exists_edge_of_homotopy (f := 𝟙 Y) (g := g' ≫ f) Ψ hΨ₀ hΨ₁ hΨ
  obtain ⟨c, -, h⟩ := CoherentNerve.exists_invStruct_of_homotopies f g' e'.edge
    e'.src_eq e'.tgt_eq t ht₁ ht₀
  exact ⟨c, h⟩

/-- The ends of an invertible edge are isomorphic in the homotopy category. -/
theorem nonempty_iso_of_isInvertibleEdge {X : SSet.{u}} [SSet.Quasicategory X] {x y : X _⦋0⦌}
    {e : SSet.Edge x y} (he : IsInvertibleEdge e) : Nonempty (hoObj x ≅ hoObj y) :=
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  ⟨asIso (SSet.Truncated.HomotopyCategory.homMk e.toTruncated)⟩

/-- An equivalence of quasicategories reflects isomorphy in the homotopy category. -/
theorem nonempty_iso_of_isEquivalence {X Y : SSet.{u}} {F : X ⟶ Y}
    (hF : InfinityCat.IsEquivalence F) {x y : X _⦋0⦌}
    (h : Nonempty (hoObj (F.app _ x) ≅ hoObj (F.app _ y))) : Nonempty (hoObj x ≅ hoObj y) := by
  have := isEquivalence_hoFunctor_map hF
  obtain ⟨i⟩ := h
  exact ⟨(SSet.hoFunctor.map F).toFunctor.preimageIso i⟩

variable (C : Type) [Category.{u} C]

/-- **Every functor to spaces is a strict diagram** up to equivalence. -/
theorem exists_iso_strictDiagram
    (F : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌) :
    ∃ Y : Cᵒᵖ ⥤ InfinityCat.Kan.{u},
      Nonempty (hoObj ((kanPresheaves C).app _ (ComposableArrows.mk₀ Y)) ≅ hoObj F) := by
  obtain ⟨Φ, hΦ, hnat⟩ := exists_straightening_diagramsToSpaces C
  rw [LanglandsSpectral.curry_diagramsToSpaces] at hnat
  obtain ⟨K, η, hK, hη⟩ := HigherCat.exists_functor_isWeakEquivalence_kanComplex.{u}
  have : (leftFibrationCategory (nerve (AsSmall.{u} Cᵒᵖ))).Quasicategory := hΦ.2.1
  have : SSet.Quasicategory (SSet.LFib.nerve (nerve (AsSmall.{u} Cᵒᵖ))) := hΦ.2.1
  obtain ⟨X, hX⟩ : ∃ X : SSet.LFib (nerve (AsSmall.{u} Cᵒᵖ)),
      (CoherentNerve.ofNerve (SSet.LFib (nerve (AsSmall.{u} Cᵒᵖ)))).app (op ⦋0⦌)
        (nerveEquiv.symm X) = Φ.app _ F :=
    ⟨_, (CoherentNerve.eq_vertexOf_obj (Φ.app _ F)).symm⟩
  let Y : Cᵒᵖ ⥤ InfinityCat.Kan.{u} := AsSmall.up ⋙ (kanPoints K hK).obj X
  obtain ⟨e, ⟨I⟩⟩ := exists_invStruct_of_fibrewise _ (fibrewiseWeakEquivalences_fibrationUnit
    (hK := hK) hη X)
  obtain ⟨e', he'⟩ := (CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv
    hnat).exists_edge (ComposableArrows.mk₀ Y)
  refine ⟨Y, nonempty_iso_of_isEquivalence hΦ ?_⟩
  obtain ⟨i⟩ := nonempty_iso_of_isInvertibleEdge he'
  obtain ⟨j⟩ := nonempty_iso_of_isInvertibleEdge (e := e)
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  refine ⟨i ≪≫ ?_⟩
  rw [← hX]
  exact j.symm

variable {C}

/-- A pointwise weak equivalence of strict diagrams gives equivalent functors to spaces. -/
theorem nonempty_iso_of_isWeakEquivalence {Y Z : Cᵒᵖ ⥤ InfinityCat.Kan.{u}} (φ : Y ⟶ Z)
    (h : ∀ a, HigherCat.IsWeakEquivalence (φ.app a).hom) :
    Nonempty (hoObj ((kanPresheaves C).app _ (ComposableArrows.mk₀ Y)) ≅
      hoObj ((kanPresheaves C).app _ (ComposableArrows.mk₀ Z))) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨I⟩ := isInvertibleEdge_kanPresheaves φ fun a =>
    have := (Y.obj a).property
    have := (Z.obj a).property
    isHomotopyEquivalence_of_isWeakEquivalence (h a)
  let J := I.ofEq (hom' := (nerve.edgeMk φ).map (kanPresheaves C)) rfl
  exact nonempty_iso_of_isInvertibleEdge ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩

/-- **A span of pointwise weak equivalences of strict diagrams** gives equivalent functors to
spaces. -/
theorem nonempty_iso_of_span {P : Cᵒᵖ ⥤ SSet.{u}} {Y Z : Cᵒᵖ ⥤ InfinityCat.Kan.{u}}
    (φ : P ⟶ Y ⋙ ObjectProperty.ι _) (ψ : P ⟶ Z ⋙ ObjectProperty.ι _)
    (hφ : ∀ a, HigherCat.IsWeakEquivalence (φ.app a))
    (hψ : ∀ a, HigherCat.IsWeakEquivalence (ψ.app a)) :
    Nonempty (hoObj ((kanPresheaves C).app _ (ComposableArrows.mk₀ Y)) ≅
      hoObj ((kanPresheaves C).app _ (ComposableArrows.mk₀ Z))) := by
  obtain ⟨K, η, hK, hη⟩ := HigherCat.exists_functor_isWeakEquivalence_kanComplex.{u}
  let R : (Cᵒᵖ ⥤ SSet.{u}) ⥤ Cᵒᵖ ⥤ InfinityCat.Kan.{u} :=
    (Functor.whiskeringRight _ _ _).obj (ObjectProperty.lift _ K hK)
  have key : ∀ {Y : Cᵒᵖ ⥤ InfinityCat.Kan.{u}} (φ : P ⟶ Y ⋙ ObjectProperty.ι _),
      (∀ a, HigherCat.IsWeakEquivalence (φ.app a)) →
        Nonempty (hoObj ((kanPresheaves C).app _ (ComposableArrows.mk₀ (R.obj P))) ≅
          hoObj ((kanPresheaves C).app _ (ComposableArrows.mk₀ Y))) := fun {Y} φ h => by
    let ε : Y ⟶ R.obj (Y ⋙ ObjectProperty.ι _) :=
      { app := fun a => ObjectProperty.homMk (η.app (Y.obj a).obj)
        naturality := fun _ _ f => InducedCategory.hom_ext (η.naturality (Y.map f).hom) }
    obtain ⟨i⟩ := nonempty_iso_of_isWeakEquivalence (R.map φ) fun a =>
      isWeakEquivalence_replacement_map hη (h a)
    obtain ⟨j⟩ := nonempty_iso_of_isWeakEquivalence ε fun a => hη _
    exact ⟨i ≪≫ j.symm⟩
  obtain ⟨i⟩ := key φ hφ
  obtain ⟨j⟩ := key ψ hψ
  exact ⟨i.symm ≪≫ j⟩

end SatakeTheory.AnimatedEquivalence

end
