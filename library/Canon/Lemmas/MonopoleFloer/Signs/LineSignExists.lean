/-
Signs of the linearised equations along trajectories exist.
-/
import Canon.Lemmas.MonopoleFloer.Signs.DecayingFramings
import Canon.Lemmas.MonopoleFloer.Signs.TrajectoryTerms

/-!
# The linearised equation along a trajectory has signs

On the paths which decay at both ends, the linearised equation along a trajectory of the blow-up is
realised by a Fredholm operator over the cylinder.  So framings have signs, without a weight.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isFredholm_evolution`,
  `FurtherProofs.MonopoleKnot.SliceDatum.realises_decayingSpaces`: the operator over the cylinder.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_hasLineSign`: **framings have signs**.
-/

open scoped BoundedContinuousFunction
open Filter MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

/-- No weight. -/
private theorem hasRates_zero : HasRates (fun _ => 0) 0 0 := by simpa using hasRates_mul 0

variable {D : SliceDatum} (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {a b : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
  {γ : ℝ → BlownUp D.Slice}
  (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ) {x y : D.Point}
  (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1)

include hD hγ h₀ h₁

/-- **The linearised equation along a trajectory** is a Fredholm operator over the cylinder. -/
theorem isFredholm_evolution {β : ℝ →ᵇ D.ZeroTerm} (hβ : ∀ t, D.IsPointTerm (γ t) (β t)) :
    (D.pairs.evolution slicePairSymbol β).IsFredholm := by
  obtain ⟨hn, hT, B₀, K, B, hB, hgap, -, hB'⟩ := exists_isGappedTerm hD hγ h₀ h₁
  obtain ⟨c, hc, h2⟩ := hgap.exists_isHyperbolic hT.toRegularOperator abs_zero.le
  obtain rfl : weightedTerm D.sectionEquiv hasRates_zero B = β :=
    BoundedContinuousFunction.ext fun t => by
      simpa [weightedTerm_apply] using (hB' t).eq (hβ t)
  exact hB.isFredholm_evolution D.isParallelSymbol_slicePairSymbol inner_slicePairSymbol
    slicePairSymbol_slicePairSymbol (fun v => (sectionEquiv_freeOperator v).symm) hc h2
      hasRates_zero

/-- **The linearised equation along a trajectory** is realised over the cylinder on the paths which
decay at both ends. -/
theorem realises_decayingSpaces {β : ℝ →ᵇ D.ZeroTerm} (hβ : ∀ t, D.IsPointTerm (γ t) (β t)) :
    D.decayingSpaces.Realises (pathOperator D.isLocalFrameOn D.field D.perturbation γ fun _ => 0)
      (D.pairs.evolution slicePairSymbol β) := by
  obtain ⟨hn, hT, B₀, K, B, hB, -, hK, hB'⟩ := exists_isGappedTerm hD hγ h₀ h₁
  obtain ⟨B₁, -, Q', hB₁, -, hQ', hgap⟩ := hB.exists_tendsto_atTop
  obtain ⟨η, hη, h2⟩ := exists_slowSections_eq D.contMDiff_field D.field_ne_zero hT B₀
  obtain rfl : weightedTerm D.sectionEquiv hasRates_zero B = β :=
    BoundedContinuousFunction.ext fun t => by
      simpa [weightedTerm_apply] using (hB' t).eq (hβ t)
  let i := Submodule.inclusion (inf_le_left : decayingPaths D.Slice ≤ slowPaths D.Slice 0)
  have hP := pathOperator_eq_iff (δ := 0) D.contMDiff_field D.field_ne_zero hK
  have hlin := isLinearMap_pathOperator (δ := 0) D.contMDiff_field D.field_ne_zero hK
  refine isSquareSpace_decayingPaths.realises_evolution hasRates_zero
    D.isParallelSymbol_slicePairSymbol inner_slicePairSymbol slicePairSymbol_slicePairSymbol
      (fun v => (sectionEquiv_freeOperator v).symm) hB.isOrderZero
      ⟨fun v w => hlin.map_add (i v) (i w), fun c v => hlin.map_smul c (i v)⟩
      (fun v w => hP (i v) (i w)) fun f p hp hw => ?_
  obtain ⟨v, hv, hv'⟩ := h2 hB.isOrderZero hB.tendsto_atBot hB₁ (fun x v => by
    rw [← ContinuousLinearMap.adjoint_inner_right, hQ']) hgap hη le_rfl (i f) p
      (weightedBounded_weightExponent_mono hη.le le_rfl
        (hasRates_zero.weightedBounded_le (hasRates_weightExponent 0 0) hp)) hw
  exact ⟨⟨v, gains_decayingPaths D.contMDiff_field D.field_ne_zero D.isTame hγ (hD.1 _ x.2)
    (hD.1 _ y.2) h₀ h₁ v v.2 ((hP v (i f)).2 hv' ▸ f.2)⟩, hv, hv'⟩

/-- **Framings of the linearised equation along a trajectory have signs.** -/
theorem exists_hasLineSign {β : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hψ : ∀ j, β.ψ j ∈ decayingPaths D.Slice)
    (hβ : β.IsFraming (pathOperator D.isLocalFrameOn D.field D.perturbation γ fun _ => 0)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (ρ : BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)) :
    ∃ s, D.HasLineSign ρ γ β s := by
  obtain ⟨β', hβ'⟩ := exists_forall_isPointTerm hγ h₀ h₁
  obtain ⟨s, hs⟩ := (realises_decayingSpaces hD hγ h₀ h₁ hβ').exists_hasSign
    (isFredholm_evolution hD hγ h₀ h₁ hβ') ((isFraming_decayingPaths_iff hD hγ h₀ h₁ hψ).1 hβ)
      (ρ.carried D.pairJets D.pairLp)
  exact ⟨s, β', hβ', hs⟩

end FurtherProofs.MonopoleKnot.SliceDatum
