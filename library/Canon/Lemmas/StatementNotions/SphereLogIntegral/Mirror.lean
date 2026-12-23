/-
The logarithm of the Kontsevich integral tells some knots from their mirror images.
-/
import Canon.Kontsevich.LoopExpansion
import Canon.Vassiliev.Symbol
import Canon.Lemmas.ChordDiagram.ChainWeight
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.Jacobi.Resolution.Bijective
import Canon.Lemmas.Kontsevich.Amphicheiral
import Canon.Lemmas.Kontsevich.FramedKnotInvariant
import Canon.Lemmas.Kontsevich.FramedTerms
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.Kontsevich.Universal
import Canon.Lemmas.Kontsevich.Wheels.Unknot
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.SkeinStructure.LoopExpansion.WheeledLog
import Canon.Lemmas.Vassiliev.GradedSymbol
import Canon.Lemmas.Vassiliev.Universal

/-!
# The logarithm of the Kontsevich integral and the mirror image

The logarithm of the Kontsevich integral among open diagrams determines the integral.  In degree
three the integral of the mirror image of a knot is minus that of the knot, and it does not vanish
on all knots, since the terms of degree three are a universal Vassiliev invariant of order three.
So the logarithm is not the same on every knot and its mirror image.

## Main results

* `StatementNotions.finalIntegral_eq_of_openLogIntegral_eq`: knots with the same logarithm have the same
  final integral.
* `StatementNotions.exists_openLogIntegral_mirror_ne`: some knot and its mirror image have different
  logarithms.
-/

open scoped Manifold

noncomputable section

namespace StatementNotions

open Jacobi GradedCompletion ChordDiagram Kontsevich

variable {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- With framing zero the term of degree `d` of the framed integral of a knot is the lift of the
term of its final integral. -/
theorem framedLinkIntegral_mk_zero_apply
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (d : ℕ) :
    (framedLinkIntegral ⟨K, 0⟩ d : Space ℂ 1) =
      unframedSection ℂ 1 (finalIntegral K d : ReducedSpace ℂ 1) := by
  have m := (framedLinkIntegral.morsePosition ⟨K, 0⟩).2
  have e : framedIntegral.expTheta 0 = 1 := by
    funext d
    apply Subtype.ext
    change ((0 : ℂ) ^ d / (d.factorial : ℂ))
      • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d = _
    rw [Space.Completed.one_apply]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [if_pos rfl, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
    · rw [if_neg hd.ne', zero_pow hd.ne', zero_div, zero_smul]
  rw [framedLinkIntegral, finalFramedIntegral_eq_toFramed_mul,
    show ((⟨K, 0⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1).framing 0 : ℂ) / 2 = 0
      by simp, e, mul_one]
  change unframedSection ℂ 1 _ = _
  rw [← finalIntegral_of_isMorse m.2, ← finalIntegral_eq_of_isotopicB m.1]

/-- The Wheeling map takes the logarithm to that of the normalised integral of chord diagrams. -/
theorem completedWheeling_openLogIntegral_eq :
    completedWheeling ℂ (openLogIntegral K) =
      log (ofCompletedChordSpace ℂ
        (framedLinkIntegral ⟨K, 0⟩ * Ring.inverse (finalFramedIntegral hump 0))) := by
  rw [openLogIntegral, SkeinStructure.LoopExpansion.completedWheeling_log]
  congr 1
  change completedSymmetrization ℂ (wheelingEquiv ℂ ((wheelingEquiv ℂ).symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (completedSymmetrization ℂ)
    (completedSymmetrization_bijective ℂ)) _

/-- The normalised integral of chord diagrams begins with the empty diagram. -/
theorem component_zero_normalized :
    component _ 0 (ofCompletedChordSpace ℂ
      (framedLinkIntegral ⟨K, 0⟩ * Ring.inverse (finalFramedIntegral hump 0))) = 1 := by
  rw [component_ofCompletedChordSpace, Space.Completed.mul_apply_zero, framedLinkIntegral,
    finalFramedIntegral_apply_zero, Space.Completed.ringInverse_apply_zero
      (finalFramedIntegral_apply_zero hump 0), one_mul, ofChordSpace_one]

/-- Knots with the same logarithm have the same final Kontsevich integral. -/
theorem finalIntegral_eq_of_openLogIntegral_eq (h : openLogIntegral K = openLogIntegral K') :
    finalIntegral K = finalIntegral K' := by
  have hu : IsUnit (finalFramedIntegral hump 0) := by
    rw [finalFramedIntegral_eq_inverse_of_isotopic_unknot hump Invariance.isMorse_hump
      Invariance.unknot_isotopic_hump.symm, ← framedIntegral_hump_zero_eq_toFramed]
    exact (isUnit_framedIntegral hump 0).ringInverse
  have h1 := congrArg (fun x => exp (completedWheeling ℂ x)) h
  simp only [completedWheeling_openLogIntegral_eq, exp_log component_zero_normalized] at h1
  have h2 : framedLinkIntegral ⟨K, 0⟩ * Ring.inverse (finalFramedIntegral hump 0) =
      framedLinkIntegral ⟨K', 0⟩ * Ring.inverse (finalFramedIntegral hump 0) := by
    funext d
    apply Subtype.ext
    apply ofChordSpace_injective ℂ
    have := congrArg (component _ d) h1
    rwa [component_ofCompletedChordSpace, component_ofCompletedChordSpace] at this
  have h3 := hu.ringInverse.mul_right_cancel h2
  funext d
  apply Subtype.ext
  have h4 := congrArg (Space.toReduced ℂ 1)
    (congrArg (fun x => (x d : Space ℂ 1)) h3)
  simpa only [framedLinkIntegral_mk_zero_apply, toReduced_unframedSection] using h4

/-- **The logarithm tells some knot from its mirror image.** -/
theorem exists_openLogIntegral_mirror_ne :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      openLogIntegral K.mirror ≠ openLogIntegral K := by
  by_contra! h
  have h0 : ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (finalIntegral L 3 : ReducedSpace ℂ 1) = 0 := fun L => by
    have e := congrArg (fun x => (x 3 : ReducedSpace ℂ 1))
      (finalIntegral_eq_of_openLogIntegral_eq (h L))
    simp only [finalIntegral_mirror_apply] at e
    have e' : (2 : ℂ) • (finalIntegral L 3 : ReducedSpace ℂ 1) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← e]
      norm_num
    exact (smul_eq_zero.1 e').resolve_left two_ne_zero
  obtain ⟨D, hD⟩ : ∃ D : {D : OnCircles 1 // D.order = 3},
      D.1 = OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide) :=
    ⟨⟨OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide), by decide⟩, rfl⟩
  obtain ⟨v, hM, hV, hS, -⟩ := exists_finalIntegral_degree_isSymbol_of
    (fun _ _ hL hL' h => Invariance.finalIntegral_eq_of_isotopic hL hL' h) 3
  have hv : ∀ L, v L = 0 := fun L => by
    obtain ⟨L', hL, hL'⟩ := L.exists_isotopic_isMorse
    rw [hV.1 L L' hL, hM L' hL']
    exact Subtype.ext (h0 L')
  obtain ⟨T, K, hK, hT⟩ := Vassiliev.exists_isPositiveResolution_chordDiagram_eq D
  have h2 := (hS D).2 3 K T hK hT
  simp only [hv, smul_zero, Finset.sum_const_zero] at h2
  have h6 := congrArg (weightFunctional ℂ 3 ⟨_, chainIndicator_mem_unframedWeightSystem ℂ⟩) h2
  rw [map_zero, Vassiliev.weightFunctional_apply_unframedClass] at h6
  exact one_ne_zero ((if_pos hD).symm.trans h6.symm)

end StatementNotions

end
