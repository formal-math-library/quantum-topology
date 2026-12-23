/-
Fields which are carried from one slice to another, and the linearised monopole equations.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.CarriedFields
import Canon.Lemmas.MonopoleFloer.Signs.GreenLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticOperators

/-!
# Carried fields and the linearised monopole equations

Open sets of two slices are identified, so that their frames correspond. Fields on the first slice
are carried to the second one and multiplied by linear maps which commute with the symbol of the
linearised monopole equations. This commutes with the equations over the cylinders up to a term.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.carryTerm`: this map of fields.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.adjoint_carryTerm`: the adjoint.
* `FurtherProofs.MonopoleKnot.SliceDatum.hasCommutator_green`: the commutator.
-/

open Manifold MeasureTheory MonopoleFloer Set UniformSpace
open FarTopology.InstantonClosed (FrameFields IsSmoothFamily carryDefect contMDiff_carried_family
  contMDiff_carryDefect systemApply systemApply_carried tsupport_carryDefect_subset)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D D' : SliceDatum}

/-- Smooth families of fields as sections over the cylinder. -/
theorem isSmooth_sectionEquiv_iff {v : ℝ → FrameFields D.isLocalFrameOn SpinorPair} :
    (D.pairs.cylinder.IsSmooth fun p => D.sectionEquiv (v p.1) p.2) ↔
      IsSmoothFamily fun t => ⇑(v t) := by
  have h1 : (fun p : ℝ × D.Slice => D.sectionEquiv (v p.1) p.2) = fun p => slicePair (D.pathEquiv
      (fun t => (extendedSection.symm ⇑(v t)).1, fun t => (extendedSection.symm ⇑(v t)).2) p) := rfl
  have h2 {w : ℝ × D.Slice → PairSpace} : (D.pairs.cylinder.IsSmooth fun p => slicePair (w p)) ↔
      D.spinc.pairs.IsSmooth w := by
    refine ⟨fun h => ?_, fun h => D.isParallel_slicePair.isSmooth h⟩
    have h3 := D.isParallel_slicePair.symm.isSmooth h
    exact (congrArg D.spinc.pairs.IsSmooth (funext fun p => slicePair.symm_apply_apply _)).mp h3
  rw [h1, h2, isSmooth_path]
  refine (isSmoothFamily_extendedSection_iff (Y := D.Slice)
    (w := fun t => extendedSection.symm ⇑(v t))).symm.trans ?_
  simp only [LinearEquiv.apply_symm_apply]

/-- The operator of Dirac type on the sections as a system. -/
theorem operator_sectionEquiv {v w : FrameFields D.isLocalFrameOn SpinorPair}
    (hw : ⇑w = systemApply sliceSymbol (sliceTerm D.field 0 D.isLocalFrameOn) D.frame ⇑v) :
    D.isParallelSymbol_slicePairSymbol.operator (D.sectionEquiv v) = D.sectionEquiv w := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have h1 := D.sectionEquiv_freeOperator (hn := hn) v
  rw [← neg_eq_iff_eq_neg] at h1
  rw [← h1, ← map_neg]
  refine congrArg D.sectionEquiv (FarTopology.InstantonClosed.FrameFields.ext' ?_)
  rw [hw, ← coe_sliceOperator_zero hn isSmoothField_zero]
  exact congrArg _ (neg_neg (sliceOperator hn isSmoothMap_zero isSmoothField_zero v))

/-- The inverse of the linearised monopole equations, on sections over the cylinder. -/
theorem green_evolution {β : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)
    (K : D.pairs.cylinder.jets) :
    D.green β (D.pairs.sliceEquiv (D.pairs.evolution slicePairSymbol (.const ℝ β) K)) =
      D.pairs.sliceEquiv (D.pairs.cylinder.jetValue K) := by
  have h0 := D.pairJets.apply_symm_apply K
  have h1 := (paths_apply (D.line (.const ℝ β) (D.pairJets.symm K))).trans
    (congrArg D.pairs.sliceEquiv ((evolution_pairJets (.const ℝ β) _).symm.trans
      (congrArg (D.pairs.evolution slicePairSymbol (.const ℝ β)) h0)))
  have h2 := (paths_apply (D.spinc.pairs.jetValue (D.pairJets.symm K))).trans
    (congrArg D.pairs.sliceEquiv ((jetValue_pairJets _).symm.trans
      (congrArg D.pairs.cylinder.jetValue h0)))
  exact (congrArg (D.green β) h1.symm).trans ((green_paths hβ _).trans h2)

variable {j : OpenPartialHomeomorph D'.Slice D.Slice}
  (hj : IsFrameIdentification D'.frame D.frame j) {A : D'.Slice → SpinorPair →L[ℝ] SpinorPair}
  (hA : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A) (hAj : tsupport A ⊆ j.source)

/-- Carried sections. -/
private def carrySections : SmoothSection D.pairs →L[ℝ] SmoothSection D'.pairs :=
  D'.sectionEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L FrameFields.carry hj hA hAj ∘L
    D.sectionEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem carrySections_apply (v : FrameFields D.isLocalFrameOn SpinorPair) :
    carrySections hj hA hAj (D.sectionEquiv v) = D'.sectionEquiv (FrameFields.carry hj hA hAj v) :=
  congrArg (fun v => D'.sectionEquiv (FrameFields.carry hj hA hAj v))
    (D.sectionEquiv.symm_apply_apply v)

/-- **Fields which are carried** from one slice to another and multiplied by linear maps. -/
def carryTerm : Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D'.pairs) :=
  (carrySections hj hA hAj).completion

theorem carryTerm_coe (v : FrameFields D.isLocalFrameOn SpinorPair) :
    carryTerm hj hA hAj (D.sectionEquiv v) =
      D'.sectionEquiv (FrameFields.carry (he' := D'.isLocalFrameOn) hj hA hAj v) :=
  (ContinuousLinearMap.completion_apply_coe _ _).trans
    (congrArg _ (carrySections_apply hj hA hAj v))

/-- **The adjoint** carries fields back. -/
theorem adjoint_carryTerm {j' : OpenPartialHomeomorph D.Slice D'.Slice}
    (hj' : IsFrameIdentification D.frame D'.frame j') (hjj' : j' = j.symm)
    {A' : D.Slice → SpinorPair →L[ℝ] SpinorPair}
    (hA' : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A') (hAj' : tsupport A' ⊆ j'.source)
    (h : ∀ x ∈ j.source, ∀ p q, ⟪A x p, q⟫ = ⟪p, A' (j x) q⟫) :
    ContinuousLinearMap.adjoint (carryTerm hj hA hAj) = carryTerm hj' hA' hAj' := by
  subst hjj'
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun w v => ?_).symm
  refine Completion.induction_on₂ w v (isClosed_eq (by fun_prop) (by fun_prop)) fun w v => ?_
  obtain ⟨w, rfl⟩ := D'.sectionEquiv.surjective w
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective v
  rw [carryTerm_coe, carryTerm_coe, Completion.inner_coe, Completion.inner_coe,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, real_inner_comm,
    real_inner_comm _ w]
  exact (FrameFields.inner_carry hj hA hAj hA' hAj' h v w).symm

/-- The commutator of the linearised monopole equations with carrying fields. -/
def carriedDefect (D D' : SliceDatum) (j : OpenPartialHomeomorph D'.Slice D.Slice)
    (A : D'.Slice → SpinorPair →L[ℝ] SpinorPair) : D'.Slice → SpinorPair →L[ℝ] SpinorPair :=
  carryDefect D'.frame j A sliceSymbol (sliceTerm D.field 0 D.isLocalFrameOn)
    (sliceTerm D'.field 0 D'.isLocalFrameOn)

theorem tsupport_carriedDefect_subset (hAj : tsupport A ⊆ j.source) :
    tsupport (carriedDefect D D' j A) ⊆ j.source := tsupport_carryDefect_subset hAj

include hj hA hAj in
theorem contMDiff_carriedDefect :
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (carriedDefect D D' j A) :=
  contMDiff_carryDefect hj D'.isLocalFrameOn hA hAj
    (contMDiff_sliceTerm D.contMDiff_field D.field_ne_zero isSmoothField_zero)
    (contMDiff_sliceTerm D'.contMDiff_field D'.field_ne_zero isSmoothField_zero)

/-- The operators of Dirac type on carried sections. -/
private theorem operator_carrySections
    (hAσ : ∀ i y p, A y (sliceSymbol i p) = sliceSymbol i (A y p)) (s : SmoothSection D.pairs) :
    D'.isParallelSymbol_slicePairSymbol.operator (carrySections hj hA hAj s) =
      carrySections hj hA hAj (D.isParallelSymbol_slicePairSymbol.operator s) +
        carrySections hj (contMDiff_carriedDefect hj hA hAj) (tsupport_carriedDefect_subset hAj)
          s := by
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective s
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  rw [operator_sectionEquiv (coe_sliceOperator_zero hn isSmoothField_zero v), carrySections_apply,
    carrySections_apply, carrySections_apply, ← map_add]
  refine operator_sectionEquiv (funext fun y => ?_)
  refine Eq.trans ?_ (systemApply_carried (Y := sliceTerm D.field 0 D.isLocalFrameOn) hj hA hAj hAσ
    v.contMDiff y).symm
  rw [← coe_sliceOperator_zero hn isSmoothField_zero v]
  rfl

/-- Smooth families of sections are carried to such families. -/
private theorem isSmooth_carrySections {u : ℝ × D.Slice → SlicePair}
    (hu : D.pairs.cylinder.IsSmooth u) :
    D'.pairs.cylinder.IsSmooth fun p => carrySections hj hA hAj (hu.path p.1) p.2 := by
  have h1 : IsSmoothFamily fun t => ⇑(D.sectionEquiv.symm (hu.path t)) := by
    refine isSmooth_sectionEquiv_iff.1 ((congrArg D.pairs.cylinder.IsSmooth ?_).mpr hu)
    exact funext fun p => congrArg (fun s : SmoothSection D.pairs => s p.2)
      (D.sectionEquiv.apply_symm_apply (hu.path p.1))
  exact (isSmooth_sectionEquiv_iff (D := D')
    (v := fun t => FrameFields.carry hj hA hAj (D.sectionEquiv.symm (hu.path t)))).2
      (contMDiff_carried_family (V := fun t => ⇑(D.sectionEquiv.symm (hu.path t))) hj hA hAj h1)

/-- **Carried fields** and the linearised monopole equations. -/
theorem hasCommutator_green (hAσ : ∀ i y p, A y (sliceSymbol i p) = sliceSymbol i (A y p))
    {β : D.ZeroTerm} {β' : D'.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)
    (hβ' : (D'.line (.const ℝ β')).IsInvertible) :
    HasCommutator (D.green β) (D'.green β') (carryTerm hj hA hAj)
      (carryTerm hj (contMDiff_carriedDefect hj hA hAj) (tsupport_carriedDefect_subset hAj) +
        β' ∘L carryTerm hj hA hAj - carryTerm hj hA hAj ∘L β) :=
  hasCommutator_completion D.isParallelSymbol_slicePairSymbol inner_slicePairSymbol
    slicePairSymbol_slicePairSymbol D'.isParallelSymbol_slicePairSymbol inner_slicePairSymbol
    slicePairSymbol_slicePairSymbol ((isInvertible_line_iff _).1 hβ) (green_evolution hβ)
    (green_evolution hβ') (operator_carrySections hj hA hAj hAσ)
    fun _ => isSmooth_carrySections hj hA hAj

end FurtherProofs.MonopoleKnot.SliceDatum
