import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.Unique
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures
import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.SatakeTheory.Existence.OneLabelFunctor
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StructureSheaves
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.ClassEvaluation

/-!
# The sheaf of the trivial representation

Over a colour with one cluster the sheaf on the tuples with a point of a classifying stack for each
class of labels that a trivial line gives is the structure sheaf.

## Main results

* `SatakeTheory.IsGivenAtLabels.isStructureSheaf`
* `SatakeTheory.exists_iso_structureSheaf`: values of a functor given by representations.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))

/-- The structure sheaf over a colour with one cluster comes from the points at the labels. -/
theorem classEvaluation_structureSheaf (W : Prestack k) (n : ℕ) :
    classEvaluation X W n ≫ Prestack.sectionMap _ (Prestack.structureSheaf _) =
      partPoints.base (pullback.fst (spectralSpace.toAlgebras X W) (toAnimated k) ≫
        spectralSpace.toOperation X W) (pullback.snd (spectralSpace.toAlgebras X W) (toAnimated k))
        (wholeVertex n) ≫ UnitPower.section_ k := by
  have hs : Prestack.sectionMap (prestackPower W (n + 1))
      (Prestack.structureSheaf (prestackPower W (n + 1))) =
      Prestack.dgPoints.algebra (prestackPower W (n + 1)) ≫ unitSection k :=
    (InfinityCat.homVertexEquiv _ _).symm_apply_apply _
  rw [hs, classEvaluation, ← Category.assoc, powerPoints_algebra, ← pt_one_section_eq_unitSection,
    ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
  refine congrArg (· ≫ UnitPower.section_ k) (congrArg (lift _) ?_)
  rw [RepresentationFamilyFixtures.toFinPtd_vertex]
  ext d x
  rfl

variable {X} {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {n : ℕ}

/-- **The sheaf of a trivial line is the structure sheaf.** -/
theorem IsGivenAtLabels.isStructureSheaf (hη : IsClassifyingStack k H η)
    {V : PowerRepresentation k H (n + 1)} (hrank : Module.finrank k V.carrier = 1)
    (hV : ∀ i v, V.coact i v = v ⊗ₜ[k] 1)
    {F : (sheafFamily (spectralSpace.toOperation X BG) (spectralSpace.toAlgebras X BG)) _⦋0⦌}
    (h : IsGivenAtLabels X η n V F) : IsStructureSheaf F := by
  obtain ⟨h, E, hE, hF⟩ := h
  obtain ⟨σ, s, hs⟩ := F
  obtain rfl : σ = wholeVertex n := h
  have hq := isCoCartesianFibration_moduleFamilyProj k
  refine CatTransfer.areNaturallyEquivalentOver_trans hq (by simpa using hF) ?_
  rw [← classEvaluation_structureSheaf]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left (classEvaluation X BG n)
    (areNaturallyEquivalentOver_sectionMap_of_isRepresentationSheaf hη hE
      (isRepresentationSheaf_structureSheaf_of_trivial _ V hrank hV))

/-- **The trivial representation goes to the structure sheaf**, up to isomorphism. -/
theorem exists_iso_structureSheaf (hη : IsClassifyingStack k H η) [Quasicategory
      (sheafFamily (spectralSpace.toOperation X BG) (spectralSpace.toAlgebras X BG))]
    {F : OneLabelFunctor (FDComod.{u, u} k H) (indexFunctor
      (sheafFamily.proj (spectralSpace.toOperation X BG) (spectralSpace.toAlgebras X BG)))}
    (hF : ∀ V, ∃ O, F.toFunctor.obj V = Truncated.HomotopyCategory.mk O ∧
      IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O) {V : FDComod.{u, u} k H}
    (i : V ≅ 𝟙_ _) : ∃ O, IsStructureSheaf O ∧
      ∃ e : F.toFunctor.obj V ≅ Truncated.HomotopyCategory.mk O,
        (indexFunctor (sheafFamily.proj (spectralSpace.toOperation X BG)
          (spectralSpace.toAlgebras X BG))).IsHomLift (𝟙 (steps 1)) e.hom := by
  obtain ⟨O, e, hO⟩ := hF (𝟙_ _)
  refine ⟨O, hO.isStructureSheaf hη (Module.finrank_self k) fun _ _ => rfl,
    F.toFunctor.mapIso i ≪≫ eqToIso e, ?_⟩
  let P := indexFunctor (sheafFamily.proj (spectralSpace.toOperation X BG)
    (spectralSpace.toAlgebras X BG))
  have h : P.IsHomLift (𝟙 (steps 1)) (F.toFunctor.map i.hom) := F.isHomLift_map i.hom
  have h' : P.IsHomLift (𝟙 (steps 1)) (eqToHom e) :=
    IsHomLift.eqToHom_domain_lift_id e (IsHomLift.codomain_eq P (𝟙 _) (F.toFunctor.map i.hom))
  simpa using (inferInstance : P.IsHomLift (𝟙 (steps 1) ≫ 𝟙 (steps 1))
    (F.toFunctor.map i.hom ≫ eqToHom e))

end SatakeTheory

end
