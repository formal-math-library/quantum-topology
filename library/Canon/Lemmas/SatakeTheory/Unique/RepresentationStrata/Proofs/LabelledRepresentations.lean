import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TransportLifts
import Canon.Lemmas.SatakeTheory.Unique.RepresentationStrata.Proofs.LabelledTuples
import Canon.Lemmas.SatakeTheory.Unique.RepresentationStrata.RelabelledTransport

/-!
# The spaces of representations restrict to loci of labelled points

A point of the space on which representations live is a tuple with a map to `W` from its
neighbourhood.  Along a map of operations whose labels reach those of the whole these points move by
a weak equivalence, so the spaces restrict to loci as the tuples do.

## Main definitions

* `SatakeTheory.labelledRepresentations`: the spaces of representations, as a labelled space.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory
open LanglandsStatement.FactorisationOperation (labelMap colour Label)

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The spaces of representations are left fibrations over the tuples. -/
theorem leftFibrations_representationPoints_hom : leftFibrations (representationPoints X W).hom :=
  (isDiscreteLeftFibration_operationTuples X).leftFibrations_of_comp
    (CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans (lift_fst _ _).symm)
      ((Category.assoc _ _ _).trans (lift_snd _ _).symm))
    (leftFibrations_representationPoints X W)

/-- The tuple of a point over one operation. -/
@[reducible] def representationTuple (σ : FactorisationOperation.{u + 1}) :
    operationPrestack _ _ (leftFibrations_representationPoints X W) σ ⟶
      operationPrestack _ _ (OneLabel.leftFibrations_lift_tuples X) σ :=
  operationPrestackMap (g := (representationPoints X W).hom) rfl rfl _ _ σ

/-- **Representations over a part whose labels reach those of the whole**, as those over the whole
at the points of the locus. -/
theorem exists_representationTransport {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
    (hf : IsRelabelling f) :
    ∃ (h : operationPrestack _ _ (leftFibrations_representationPoints X W) ρ ⟶
        operationPrestack _ _ (leftFibrations_representationPoints X W) σ)
      (w : operationPrestack _ _ (leftFibrations_representationPoints X W) ρ ⟶
        (PointLabels.ofTuples X σ).part (Setoid.ker (labelMap f))
          ((colour ρ).cluster.comap (labelMap f))
          (representationTuple X W σ ≫ (classicalTuplesIso X σ).inv)),
      IsPointTransport (leftFibrations_representationPoints X W) f h ∧
        Prestack.IsPointwiseEquivalence w ∧ w ≫ Prestack.subprestackMap _ _ = h := by
  obtain ⟨h, w, hh, hw, hwh⟩ := exists_locusTransport_tuples X hf.surjective
  have hg := leftFibrations_representationPoints_hom X W
  obtain ⟨h', w', hh', hw', hwh'⟩ := exists_transport_of_leftFibrations
    (g := (representationPoints X W).hom) (ω' := representationPoints.toOperation X W)
    (a' := representationPoints.toAlgebras X W) rfl rfl _ (leftFibrations_representationPoints X W)
    hg hh hw hwh fun t hω ha _ _ _ _ _ _ h₀ h₁ _ hJ₀ hJ _ hc hcd y =>
      LiftsBack.isWeakEquivalence_fibre hg h₀ h₁ hJ₀ hJ hc hcd
        (liftsBack_representationPoints W hf hω ha y)
  exact ⟨h', w', hh', hw', hwh'⟩

/-- **The spaces of representations** have the points of their tuples. -/
def labelledRepresentations :
    LabelledSpace X (leftFibrations_representationPoints X W) where
  prestack := classicalTuples X
  labels := PointLabels.ofTuples X
  map σ := representationTuple X W σ ≫ (classicalTuplesIso X σ).inv
  mem_locus := (tupleLabelledSpace X).mem_locus
  exists_transport hf := exists_representationTransport X W ⟨hf.surjective, hf.isHecke_eq.trans⟩

end SatakeTheory

end
