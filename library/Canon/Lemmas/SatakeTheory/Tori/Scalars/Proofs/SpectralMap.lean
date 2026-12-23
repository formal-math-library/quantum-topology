import Canon.Lemmas.LanglandsTheory.Tori.ScalarsIsofibration
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ColourTransport
import Canon.Lemmas.SatakeTheory.Tori.Scalars.KeepColours
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.RationalPointColimits
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SelfTransport

/-!
# Scalars of sheaves on spectral spaces as colours on the curve

A scalar acts on sheaves on a spectral space as the base colour on the curve that it gives acts at a
further label of the module, where this label is put at a rational point.

## Main results

* `SatakeTheory.exists_scalarMap_spectralFamily`: the restriction to the rational point, with its
  scalars and colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  LanglandsStatement LanglandsStatement.HeckeActionOperad SSet

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k)

/-- **Scalars of sheaves on spectral spaces are colours on the curve**, at a rational point. -/
theorem exists_scalarMap_spectralFamily
    {τ : withScalarColours (representationFamily.proj X W) ⟶ representationFamily X W}
    (hτ : IsTransportOf (representationFamily.proj X W) forgetBase.{u + 1} (pullback.snd _ _)
      (pullback.fst _ _) τ) :
    ∃ (β : pullback (plainProj (spectralFamily.proj X W)) (nerveMap scalarsAsColours) ⟶
        spectralFamily X W)
      (h : β ≫ spectralFamily.proj X W = pullback.snd _ _)
      (u : pullback (plainProj (spectralFamily.proj X W)) (nerveMap scalarsAsColours) ⟶
        withScalarColours (representationFamily.proj X W)),
      (∀ e, IsCoCartesianEdge (pullback.snd _ _) e →
        IsCoCartesianEdge (spectralFamily.proj X W) (β.app _ e)) ∧
      (∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap β h s)) ∧
      (∃ T : plainPart (spectralFamily.proj X W) ⟶
          pullback (plainProj (spectralFamily.proj X W)) (nerveMap scalarsAsColours),
        T ≫ pullback.snd _ _ =
          plainProj (spectralFamily.proj X W) ≫ nerveMap PlainOperator.toHecke ∧
        IsTransportOf (plainProj (spectralFamily.proj X W)) addLabel
          (plainProj (spectralFamily.proj X W)) (𝟙 _) (T ≫ pullback.fst _ _) ∧
        AreNaturallyEquivalentOver (spectralFamily.proj X W) (T ≫ β) (pullback.fst _ _)) ∧
      u ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X W ∧
      u ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      AreNaturallyEquivalentOver (scalarFamily.proj k) (β ≫ spectralFamily.keepScalars X W)
        (u ≫ scalarsAtPoint x₀ W) ∧
      AreNaturallyEquivalentOver (representationFamily.proj X W)
        (β ≫ spectralFamily.keepColours X W) (u ≫ τ) := by
  have sB := IsPullback.of_hasPullback (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke)
  have s₁ := IsPullback.of_hasPullback (plainProj (spectralFamily.proj X W))
    (nerveMap scalarsAsColours)
  let u : pullback (plainProj (spectralFamily.proj X W)) (nerveMap scalarsAsColours) ⟶
      withScalarColours (representationFamily.proj X W) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X W)
      (pullback.snd _ _) (by
        rw [Category.assoc, plainPart_colours (spectralFamily.keepColours_proj X W),
          pullback.condition_assoc]
        rfl)
  have hu : u ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ ≫
    spectralFamily.keepColours X W := pullback.lift_fst _ _ _
  have hu' : u ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  refine ⟨atRationalPoint x₀ sB.w s₁.w, atRationalPoint_proj x₀ sB.w s₁.w, u,
    fun e he => isCoCartesianEdge_atRationalPoint x₀ sB s₁ he,
    preservesSmallColimits_atRationalPoint x₀ sB s₁, exists_transport_atRationalPoint x₀ sB s₁, hu,
    hu', ?_, ?_⟩
  · rw [atRationalPoint_keepScalars x₀ sB.w s₁.w hu hu']
    have := LanglandsTheory.innerFibration_scalarFamily_proj k
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  · have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
    have h := hτ.comp_left u
    rw [hu, hu'] at h
    refine CatTransfer.areNaturallyEquivalentOver_symm hr ?_
    rw [atRationalPoint_keepColours x₀ sB.w s₁.w]
    refine IsTransportOf.equivalent_readColours x₀ (θ := forgetBaseReading) (fun _ => rfl)
      (pullback.lift_fst _ _ _) ?_
    exact Eq.mpr (congrArg (fun s => IsTransportOf (representationFamily.proj X W) forgetBase _ s _)
      ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _))) h

end SatakeTheory
