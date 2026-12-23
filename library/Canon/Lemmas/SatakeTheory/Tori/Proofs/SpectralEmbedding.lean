import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.ColourSquare
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluationEmbedding
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluationFullyFaithful

/-!
# The spectral family in the sections of colours

If the local systems of a smooth group form a perfect Artin stack, the spectral family embeds fully
faithfully in the sections of colours.  The values of one colour are restrictions to the formal
neighbourhoods of tuples.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.exists_spectralEmbedding`: the embedding.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry InfinityCat
  LanglandsStatement SSet LanglandsSpectral
open DerivedGeometry.Prestack (QCoh underlyingPullback)
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.ModuleLabels (fromTupleSheaves)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
  (hL : Prestack.IsPerfectArtinStack (localSystems X BG))

include x₀ hη hL

/-- **The spectral family embeds fully faithfully in the sections of colours**, where one colour
has its restrictions to the formal neighbourhoods of tuples as values. -/
theorem exists_spectralEmbedding :
    ∃ Y : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
        (pullback.fst _ _ ≫ spectralFamily.keepColours X BG),
      (∀ s, InfinityCat.IsFullyFaithful (fibreMap Y.map Y.map_proj s)) ∧
      ∀ {s m : ℕ} (l : Fin s → Fin (m + 1))
        {E : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
          fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
            (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)},
        E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι →
        ∀ {M : (QCoh (localSystemsWithTuples X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
          fibre (pullback.snd (plainProj (spectralFamily.proj X BG))
            (nerveMap LabelledOperator.relabel))
            (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)},
        M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
            fromTupleSheaves X BG (m + 1) ≫ (fibre _ _).ι →
          AreNaturallyEquivalent (underlyingPullback (restrictToTuple X BG (Labels m)) ≫ M)
            (E ≫ fibreMap Y.orbit Y.orbit_comp _) := by
  have hr := isCoCartesianFibration_representationFamily X BG
  obtain ⟨t, ht'⟩ := exists_isTransportOf hr LabelledOperator.coloursIso.{u + 1}.hom
    (pullback.fst _ _) (pullback.snd _ _)
    (IsPullback.of_hasPullback (representationFamily.proj X BG)
      (nerveMap LabelledOperator.colours)).w
  obtain ⟨Y, hY⟩ := exists_evaluationEmbedding x₀ ht'.comp_eq ht'
    (exists_rightAdjoint_evaluationOrbit x₀ ht'.comp_eq ht' hη hL)
  refine ⟨Y, isFullyFaithful_evaluationEmbedding x₀
    (isEquivalenceOver_coloursLast ht'.comp_eq ht') Y hY.symm hη hL,
    fun {s m} l {E} hE {M} hM => ?_⟩
  simpa only [hY] using areNaturallyEquivalent_evaluationOrbit x₀ ht'.comp_eq ht' l hE hM

end SatakeTheory

end
