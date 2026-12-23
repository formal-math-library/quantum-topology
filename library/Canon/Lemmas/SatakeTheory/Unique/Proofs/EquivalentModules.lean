import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.Unique
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StructureSheaves
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ColourTuples

/-!
# Objects over a tuple with equivalent modules

An object over a tuple of colours of a family of sheaves is known up to isomorphism by its family of
modules.  So a representation gives one object over the whole colour, up to isomorphism.

## Main results

* `SatakeTheory.exists_iso_of_modules`: objects with equivalent modules are isomorphic.
* `SatakeTheory.exists_iso_of_isGivenByRepresentation`: objects given by one representation.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory
open LanglandsTheory.Sections (toParts)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- Sections with equivalent modules have sheaves of one class at each position. -/
theorem sheafClass_positionSheaf_eq {O : Type (u + 1)} [Category.{0} O]
    {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
    {a : W ⟶ animatedAlgebras k} (hW : SSet.leftFibrations (CartesianMonoidalCategory.lift ω a))
    {σ₀ : ComposableArrows O 0} {s t : (sheavesOver ω a σ₀) _⦋0⦌}
    (h : AreNaturallyEquivalentOver (moduleFamilyProj k) (sectionValue s) (sectionValue t))
    (r : Fin (π.obj (σ₀.obj 0)).card) :
    Prestack.sheafClass ((positionSheaf hW σ₀ r).app _ s) =
      Prestack.sheafClass ((positionSheaf hW σ₀ r).app _ t) := by
  have e := CatTransfer.areNaturallyEquivalentOver_comp_left
    (inv (toPositionPrestack hW r) ≫ toParts _ _ r) h
  rw [Category.assoc, Category.assoc, ← toPositionPrestack_sectionMap hW,
    ← toPositionPrestack_sectionMap hW, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc] at e
  exact sheafClass_eq_of_sectionMap e

/-- **Objects over a tuple with equivalent modules** are isomorphic over it. -/
theorem exists_iso_of_modules {V : SSet.{u + 1}} {ω : V ⟶ nerve FactorisationOperation.{u + 1}}
    {a : V ⟶ animatedAlgebras k} [InnerFibration (sheafFamily.proj ω a)]
    (hV : leftFibrations (CartesianMonoidalCategory.lift ω a)) {Y : FactorisationOperad.{u + 1}}
    {x y : (sheafFamily ω a) _⦋0⦌}
    (hx : x.1 = ComposableArrows.mk₀ Y) (hy : y.1 = ComposableArrows.mk₀ Y)
    (h : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (eqToHom (congrArg (partPoints _) hx.symm) ≫ x.2.1)
      (eqToHom (congrArg (partPoints _) hy.symm) ≫ y.2.1)) :
    ∃ e : HomotopyCategory.mk (V := (truncation 2).obj (sheafFamily ω a)) x ≅ HomotopyCategory.mk y,
      (indexFunctor (sheafFamily.proj ω a)).IsHomLift (𝟙 Y) e.hom := by
  have := quasicategory_dgAlgebra k
  obtain ⟨s, rfl⟩ := exists_toFamily_eq (p := moduleFamilyProj k) hx
  obtain ⟨t, rfl⟩ := exists_toFamily_eq (p := moduleFamilyProj k) hy
  replace h : AreNaturallyEquivalentOver (moduleFamilyProj k) (sectionValue s)
      (sectionValue t) := by
    refine (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) ?_ ?_).mp h
    · exact (Category.id_comp _).trans (toFibre_app_vertex s)
    · exact (Category.id_comp _).trans (toFibre_app_vertex t)
  obtain ⟨i⟩ := nonempty_iso_of_colourClass hV
    (x := (toFibre _ _ _ (ComposableArrows.mk₀ Y)).app _ s)
    (y := (toFibre _ _ _ (ComposableArrows.mk₀ Y)).app _ t) fun r => by
      rw [colourClass_toFibre, colourClass_toFibre]
      exact sheafClass_positionSheaf_eq (π := FactorisationOperad.toFinPtd) hV h r
  exact ⟨(fibreHo (sheafFamily.proj ω a) Y).mapIso i,
    isHomLift_fibreHo_map (p := sheafFamily.proj ω a) i.hom⟩

/-- **Objects given by one representation** are isomorphic. -/
theorem exists_iso_of_isGivenByRepresentation {H : Type u} [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) {n : ℕ} {V : PowerRepresentation k H (n + 1)}
    {x y : (representationFamily X BG) _⦋0⦌}
    (hx : IsGivenByRepresentation X η n V x) (hy : IsGivenByRepresentation X η n V y) :
    ∃ e : HomotopyCategory.mk (V := (truncation 2).obj (representationFamily X BG)) x ≅
        HomotopyCategory.mk y,
      (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (oneColour n true)) e.hom := by
  have := (isCoCartesianFibration_representationFamily X BG).1
  obtain ⟨h, h', e⟩ := areNaturallyEquivalentOver_of_isGivenByRepresentation X n hη hx hy
  exact exists_iso_of_modules (leftFibrations_representationPoints X BG) h h' e

end SatakeTheory

end
