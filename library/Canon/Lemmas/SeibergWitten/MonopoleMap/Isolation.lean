/-
A non-degenerate monopole is isolated in the slice of the gauge action.
-/
import Canon.Lemmas.Manifold.FrameSobolevJetsClosed
import Canon.Lemmas.SeibergWitten.MonopoleMap.Map
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Non-degenerate monopoles are isolated in their slice

At a non-degenerate monopole the linearised operator is a bijection from `L²_1` onto `L²`, so by
the open mapping theorem it is bounded below.  A nearby monopole in the slice, the pairs on which
the function component of the operator vanishes, differs from it by an increment on which the
operator equals the part of degree two, and so is the monopole itself.

## Main results

* `SeibergWitten.exists_isolated_of_isNondegenerate`: the isolation.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace SeibergWitten

/-- Small solutions of a linear equation, bounded below, with a right-hand side of second order
vanish. -/
theorem eq_zero_of_norm_le_mul_sq {V : Type*} [NormedAddCommGroup V] {K : ℝ} {v : V}
    (h : ‖v‖ ≤ K * ‖v‖ ^ 2) (hv : K * ‖v‖ < 1) : v = 0 := by
  by_contra h0
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 h0
  have h1 : 1 ≤ K * ‖v‖ := by
    by_contra h2
    have := mul_lt_mul_of_pos_right (not_le.1 h2) hpos
    nlinarith
  linarith

/-- An equation `T (i h) = j (-Q (h, h))` with a bijective bounded operator `T` and a left inverse
of `i` has zero as its only small solution. -/
theorem exists_eq_zero_of_bijective {X Y V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {T : V →L[ℝ] W} (hT : Function.Bijective T) (i : X →L[ℝ] V) (p : V →L[ℝ] X)
    (hpi : ∀ h, p (i h) = h) (j : Y →L[ℝ] W) (Q : X →L[ℝ] X →L[ℝ] Y) :
    ∃ ε > 0, ∀ h : X, ‖h‖ < ε → T (i h) = j (-Q h h) → h = 0 := by
  set R := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2 hT.1)
    (LinearMap.range_eq_top.2 hT.2)
  set C := ‖p‖ * (‖R.symm.toContinuousLinearMap‖ * (‖j‖ * ‖Q‖)) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨1 / (C + 1), by positivity, fun h hh heq => eq_zero_of_norm_le_mul_sq (K := C) ?_ ?_⟩
  · calc ‖h‖ = ‖p (R.symm (j (-Q h h)))‖ := by
          rw [← heq, show T (i h) = R (i h) from rfl, R.symm_apply_apply, hpi]
      _ ≤ ‖p‖ * (‖R.symm.toContinuousLinearMap‖ * (‖j‖ * (‖Q‖ * ‖h‖ * ‖h‖))) := by
          refine (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (R.symm.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (j.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          rw [norm_neg]
          exact Q.le_opNorm₂ h h
      _ = C * ‖h‖ ^ 2 := by rw [hC]; ring
  · calc C * ‖h‖ ≤ C * (1 / (C + 1)) := mul_le_mul_of_nonneg_left hh.le hC0
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- On a pair in the slice the operator on triples is the operator on pairs. -/
theorem linearizationLp_pair_eq {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x}
    {T₀ : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ]
        Lp (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) 2 (frameVolume e)}
    {B : Configuration he →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ]
        Lp (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) 2 (frameVolume e)}
    (hT₀ : ∀ J, ⇑(T₀ J) =ᵐ[frameVolume e] fun x => linearizationSymbol he u x 0 0 (J.1 x))
    (hB : ∀ c J, ⇑(B c J) =ᵐ[frameVolume e]
        fun x => linearizationCross (direction he u x) (c.1 x).1 (J.1 x).1)
    {c h : Configuration he} {ih : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
    (hih : ∀ᵐ x ∂frameVolume e, ih.1 x = pairJetToTriple (h.1 x))
    {Y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hY : ⇑Y =ᵐ[frameVolume e] fun x => tripleToPair (linearizationSymbol he u x (c.1 x).1.1
        (c.1 x).1.2 (pairJetToTriple (h.1 x))))
    (hslice : ∀ᵐ x ∂frameVolume e, (linearizationSymbol he u x (c.1 x).1.1 (c.1 x).1.2
        (pairJetToTriple (h.1 x))).2.2 = 0) :
    T₀ ih + B c ih = pairToTriple.compLp Y := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (T₀ ih) (B c ih), hT₀ ih, hB c ih, hih,
    pairToTriple.coeFn_compLp Y, hY, hslice] with x h1 h2 h3 h4 h5 h6 h7
  rw [h5, h6, h1, Pi.add_apply, h2, h3, ← linearizationSymbol_eq_add_cross, h4]
  exact Prod.ext rfl (Prod.ext rfl h7)

/-- **A non-degenerate monopole is isolated in its slice.**  A monopole near `c` whose difference
from `c` is annihilated by the function component of `T_(ψ,A)` is `c`. -/
theorem exists_isolated_of_isNondegenerate [T2Space M] [CompactSpace M] (hE : finrank ℝ E = 3)
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : MemLp (fun x => (fun k => η x ![e (k + 1) x, e (k + 2) x] : Fin 3 → ℝ)) 2
      (frameVolume e))
    {c : Configuration he} (hc : IsNondegenerate he u η c) :
    ∃ ε > 0, ∀ h : Configuration he, ‖h‖ < ε → IsMonopole he u η (c + h) →
      (∀ᵐ x ∂frameVolume e, (linearizationSymbol he u x (c.1 x).1.1 (c.1 x).1.2
        (pairJetToTriple (h.1 x))).2.2 = 0) → h = 0 := by
  obtain ⟨-, ⟨hu, hu0⟩, -⟩ := hc.2.1
  obtain ⟨Q, D, -, hD, hF⟩ := exists_monopoleMap hE he hu hu0
  obtain ⟨F, hF0, -, hexp⟩ := hF η hη
  obtain ⟨T₀, B, hT₀, hB, hT⟩ := exists_linearizationLp hE he hu hu0
  have hbij := bijective_of_isNondegenerate hc (T := T₀ + B c) (fun J => by rw [hT]; rfl)
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he
  obtain ⟨i, hi⟩ := exists_jetComp he pairToTriple
  obtain ⟨p, hp⟩ := exists_jetComp he tripleToPair
  have hpi : ∀ h, p (i h) = h := fun h => by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hp (i h), hi h] with x h1 h2
    rw [h1, h2]
    rfl
  obtain ⟨ε, hε, hmain⟩ := exists_eq_zero_of_bijective hbij i p hpi
    (pairToTriple.compLpL 2 (frameVolume e)) Q
  refine ⟨ε, hε, fun h hh hm hslice => hmain h hh ?_⟩
  have h1 := hexp c h
  rw [(hF0 _).2.1 hm, (hF0 c).2.1 hc.1, zero_add] at h1
  rw [← eq_neg_of_add_eq_zero_left h1.symm]
  exact linearizationLp_pair_eq hT₀ hB (hi h) (hD c h) hslice

end SeibergWitten
