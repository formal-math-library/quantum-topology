/-
Slow moving cylinders between near times, and the limits on two of them in a row.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineFamily
import Canon.Lemmas.MonopoleFloer.Levels.NearTimeValues
import Canon.Lemmas.MonopoleFloer.Lines.Basic

/-!
# Steps between near times

Two near times of a path of data are joined by a function which moves slowly.  If the degrees and
the values of critical classes are compared along two such steps, they are compared along both
together, because a gauge transformation changes them at all times by the same amounts.

## Main results

* `FurtherProofs.MonopoleKnot.TimeLine.exists_isSlow`: slow functions between near times.
* `FurtherProofs.MonopoleKnot.DataPath.isNext_trans`: degrees and values along two steps.
-/

open MonopoleFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Slow functions** between near times. -/
theorem TimeLine.exists_isSlow (t : V) {ρ : ℝ} (hρ : 0 < ρ) : ∃ δ > 0, ∀ s s', ‖s - t‖ < δ →
    ‖s' - t‖ < δ → ∃ L : TimeLine s s', L.bound = 1 ∧ L.IsSlow t ρ 1 := by
  have h0 : ∀ τ, |deriv Real.smoothTransition τ| ≤ 2 := fun τ => by
    rw [abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
    exact Real.deriv_smoothTransition_le_two τ
  refine ⟨ρ / 4, by positivity, fun s s' hs hs' => ?_⟩
  have h1 : ‖s' - s‖ ≤ ρ / 2 := by
    have := norm_sub_le_norm_sub_add_norm_sub s' t s
    rw [norm_sub_rev t s] at this
    linarith
  refine ⟨{
    toFun τ := s + Real.smoothTransition τ • (s' - s)
    contDiff := contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
    bound := 1
    one_le_bound := le_rfl
    eq_left τ hτ := by simp [Real.smoothTransition.zero_of_nonpos (show τ ≤ 0 by linarith)]
    eq_right τ hτ := by simp [Real.smoothTransition.one_of_one_le hτ.le] },
    rfl, fun τ => ?_, fun τ => ?_, ⟨fun _ => 0, fun a b h τ hτ => ?_⟩⟩
  · have h2 := mul_le_mul (Real.smoothTransition.le_one τ) h1 (norm_nonneg _) zero_le_one
    have h3 := norm_add_le (s - t) (Real.smoothTransition τ • (s' - s))
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg τ)] at h3
    rw [add_sub_right_comm]
    linarith
  · have h2 := (Real.smoothTransition.contDiffAt (n := 1) (x := τ)).differentiableAt_one
    rw [deriv_const_add, deriv_smul_const h2, norm_smul]
    exact (mul_le_mul (h0 τ) h1 (norm_nonneg _) zero_le_two).trans_eq (by ring)
  · refine congrArg (fun r : ℝ => s + r • (s' - s)) ?_
    obtain h | h := h 0
    · rw [zero_add] at h
      rw [Real.smoothTransition.one_of_one_le h.le,
        Real.smoothTransition.one_of_one_le (h.le.trans hτ.1)]
    · rw [Real.smoothTransition.zero_of_nonpos (hτ.2.trans h.le),
        Real.smoothTransition.zero_of_nonpos (hτ.1.trans (hτ.2.trans h.le))]

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y V}

/-- **Degrees and values along two steps**, for any perturbations and allowed pairs. -/
theorem isNext_trans {s s' s'' : V} {e : (P.datum s).Change} {e' : (P.datum s').Change}
    {e'' : (P.datum s'').Change} {j j' : ℤ} {η η' : ℝ} {a b c}
    (h : e.datum.IsNext e'.datum j η a b) (h' : e'.datum.IsNext e''.datum j' η' b c) :
    e.datum.IsNext e''.datum (j + j') (η + η') a c := by
  obtain ⟨x, y, k, hx, hy, hxk, hyk, h1⟩ := h
  obtain ⟨y', z, k', hy', hz, hyk', hzk', h2⟩ := h'
  obtain ⟨g, hg, hgy⟩ := (hy' ▸ y'.isRepresentedBy).iff.1 (hy ▸ y.isRepresentedBy)
  obtain ⟨l, hl, hl'⟩ := hyk'.gaugeField y'.2.smooth hg
  obtain ⟨m, hm, hm'⟩ := hzk'.gaugeField z.2.smooth hg
  obtain ⟨r, hr⟩ := P.exists_forall_value_gaugeField_sub_eq hg
  have h3 : e'.datum.value (gaugeField _ _ g y'.1) 0 - e'.datum.value y'.1 0 = r :=
    hr s' _ e'.isTame y'.1 y'.2.smooth 0
  have h4 : e''.datum.value (gaugeField _ _ g z.1) 0 - e''.datum.value z.1 0 = r :=
    hr s'' _ e''.isTame z.1 z.2.smooth 0
  rw [← hgy] at hl hl' h3
  obtain rfl := hl.eq hyk
  simp only [SliceDatum.value, Int.cast_zero, mul_zero, add_zero] at h1 h2 h3 h4 hl' hm'
  have h5 : m = k + (j + j') := by
    have h6 : 2 * Real.pi ^ 2 * (m - (k + (j + j')) : ℝ) = 0 := by
      push_cast at hl' hm'
      linarith
    have h7 := (mul_eq_zero.1 h6).resolve_left (by positivity)
    exact_mod_cast sub_eq_zero.1 h7
  refine ⟨x, ⟨_, z.2.gaugeField hg⟩, k, hx, ?_, hxk, h5 ▸ hm, ?_⟩
  · exact hz ▸ (SliceDatum.Monopole.isRepresentedBy _).eq (z.isRepresentedBy.gaugeField hg)
  · simp only [SliceDatum.value, Int.cast_zero, mul_zero, add_zero]
    linarith

end DataPath

end FurtherProofs.MonopoleKnot
