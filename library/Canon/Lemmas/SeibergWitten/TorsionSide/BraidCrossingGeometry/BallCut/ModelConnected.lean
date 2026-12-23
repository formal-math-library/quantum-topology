/-
The domain of the sum model is connected.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelSum
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Connectedness of the domain

Off the axis the domain of the sum model is, in latitude and direction, a union of segments
through the latitude `0`, as the angle is increasing in the latitude; the axis is thin.

## Main results

* `SeibergWitten.TorsionSide.BallCut.isPreconnected_sumDomain`: the domain is preconnected.
-/

open Set Complex
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

theorem toBall_snd_eq_zero_iff {p : ℝ × ℂ} : (toBall p).2 = 0 ↔ p.2 = 0 := by
  have h : √((13 - levelOf (‖p.2‖ ^ 2)) / (4 * (1 + p.1 ^ 2)) /
      (4 * levelRatio (levelOf (‖p.2‖ ^ 2)))) ≠ 0 :=
    (Real.sqrt_pos.2 (div_pos (div_pos (sub_pos.2 (levelOf_lt _)) (by positivity))
      (mul_pos four_pos (levelRatio_pos (levelOf_lt _))))).ne'
  exact ⟨fun e => (smul_eq_zero.1 e).resolve_left h, fun e => by simp [toBall, e]⟩

theorem poleDist_add_re_pos {v : ℂ × ℂ} (h : v.2 ≠ 0) : 0 < poleDist v + v.1.re := by
  have h1 : |v.1.re| < poleDist v := by
    rw [poleDist, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos (norm_pos_iff.2 h)])
  linarith [neg_abs_le v.1.re]

theorem sq_norm_unLatLong (q : ℝ × ℂ) : ‖(unLatLong q).1‖ ^ 2 + ‖(unLatLong q).2‖ ^ 2 = 1 := by
  have hp : (0 : ℝ) < 1 + q.1 ^ 2 := by positivity
  simp only [unLatLong, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hp.le,
    ← Complex.normSq_eq_norm_sq, normSq_add_mul_I, northShare]
  have hs : (1 + normSq q.2) ≠ 0 := by linarith [normSq_nonneg q.2]
  field_simp
  ring

theorem unLatLong_snd_ne_zero {q : ℝ × ℂ} (h : q.2 ≠ 0) : (unLatLong q).2 ≠ 0 :=
  smul_ne_zero (mul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.2 (by positivity)))
    (div_ne_zero two_ne_zero (by positivity))) h

theorem unLatLong_re_lt_one {q : ℝ × ℂ} (h : q.2 ≠ 0) : (unLatLong q).1.re < 1 := by
  have h1 := sq_norm_unLatLong q
  have h2 := sq_pos_of_pos (norm_pos_iff.2 (unLatLong_snd_ne_zero h))
  nlinarith [re_le_norm (unLatLong q).1, norm_nonneg (unLatLong q).1]

/-- **The domain of the sum model is connected.** -/
theorem isPreconnected_sumDomain {R : ℝ} (hR : 0 < R) : IsPreconnected (sumDomain R) := by
  set σ : ℝ × ℂ → ℝ := fun q => turnAngle R (gainMap q).1 with hσdef
  set A : Set (ℝ × ℂ) := {q | q.2 ≠ 0 ∧ |σ q| < 2 * Real.pi} with hA
  have hσ0 : ∀ u : ℂ, σ (0, u) = 0 := fun u => by
    simp [σ, gainMap, spread, turnAngle_of_le hR (show |(0 : ℝ)| ≤ R by simpa using hR.le)]
  have hline : ∀ u : ℂ, u ≠ 0 → ((0, u) : ℝ × ℂ) ∈ A := fun u hu =>
    ⟨hu, by rw [hσ0, abs_zero]; exact Real.two_pi_pos⟩
  -- the middle line, and the segments to it
  have hAc : IsPreconnected A := by
    refine isPreconnected_of_forall ((0 : ℝ), (1 : ℂ)) fun ⟨x, u⟩ ⟨hu, hx⟩ => ?_
    refine ⟨((fun t : ℝ => (t, u)) '' uIcc 0 x) ∪ ((fun w : ℂ => ((0 : ℝ), w)) '' {0}ᶜ),
      union_subset ?_ ?_, Or.inr ⟨1, one_ne_zero, rfl⟩, Or.inl ⟨x, right_mem_uIcc, rfl⟩, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨hu, ?_⟩
      have hg : 0 < axisGain (northShare u) := by linarith [(axisGain_northShare_mem u).1]
      have hg2 : axisGain (northShare u) ≤ 2 := by linarith [(axisGain_northShare_mem u).2]
      have hmono : Monotone fun t : ℝ => σ (t, u) := fun s t hst => by
        simp only [σ, gainMap]
        exact (strictMono_turnAngle hR).monotone ((strictMono_spread hg hg2).monotone hst)
      obtain ⟨h1, h2⟩ := abs_lt.1 hx
      rcases le_total 0 x with h | h
      · rw [uIcc_of_le h] at ht
        have a : σ (0, u) ≤ σ (t, u) := hmono ht.1
        have b : σ (t, u) ≤ σ (x, u) := hmono ht.2
        rw [hσ0] at a
        exact abs_lt.2 ⟨by linarith [Real.pi_pos], by linarith⟩
      · rw [uIcc_of_ge h] at ht
        have a : σ (t, u) ≤ σ (0, u) := hmono ht.2
        have b : σ (x, u) ≤ σ (t, u) := hmono ht.1
        rw [hσ0] at a
        exact abs_lt.2 ⟨by linarith, by linarith [Real.pi_pos]⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hline w hw
    · have hc : IsPreconnected ({0}ᶜ : Set ℂ) :=
        (isConnected_compl_singleton_of_one_lt_rank (E := ℂ)
          (by rw [Complex.rank_real_complex]; norm_num) 0).isPreconnected
      have h1 : IsPreconnected ((fun t : ℝ => (t, u)) '' uIcc 0 x) :=
        isPreconnected_uIcc.image _ (continuous_id.prodMk continuous_const).continuousOn
      have h2 : IsPreconnected ((fun w : ℂ => ((0 : ℝ), w)) '' {0}ᶜ) :=
        hc.image _ (continuous_const.prodMk continuous_id).continuousOn
      exact h1.union ((0 : ℝ), u) (mem_image_of_mem (fun t : ℝ => (t, u)) left_mem_uIcc)
        (mem_image_of_mem (fun w : ℂ => ((0 : ℝ), w)) (show u ∈ ({0}ᶜ : Set ℂ) from hu)) h2
  have hgc : ContinuousOn (ofBall ∘ unLatLong) A := fun q hq =>
    ((contDiffAt_ofBall (unLatLong_re_lt_one hq.1)).continuousAt.comp
      contDiff_unLatLong.continuous.continuousAt).continuousWithinAt
  have himg : (ofBall ∘ unLatLong) '' A = sumDomain R ∩ {p | p.2 ≠ 0} := by
    refine Subset.antisymm ?_ fun p ⟨⟨_, hpσ⟩, hp⟩ => ?_
    · rintro _ ⟨q, ⟨hq, hqσ⟩, rfl⟩
      have hb : toBall (ofBall (unLatLong q)) = unLatLong q :=
        toBall_ofBall (sq_norm_unLatLong q) (unLatLong_re_lt_one hq)
      have hn : ofBall (unLatLong q) ∈ modelNorth := by
        show 0 < poleDist (toBall (ofBall (unLatLong q))) + _
        rw [hb]
        exact poleDist_add_re_pos (unLatLong_snd_ne_zero hq)
      refine ⟨⟨modelNorth_subset_poleDist hn, ?_⟩, fun h => unLatLong_snd_ne_zero hq ?_⟩
      · rw [Function.comp_apply, ← gainMap_latLong_fst hn, hb, latLong_unLatLong]
        exact hqσ
      · rw [← hb]
        exact toBall_snd_eq_zero_iff.2 h
    · have hη : (toBall p).2 ≠ 0 := fun e => hp (toBall_snd_eq_zero_iff.1 e)
      have hn : p ∈ modelNorth := poleDist_add_re_pos hη
      refine ⟨latLong (toBall p), ⟨smul_ne_zero (inv_ne_zero (ne_of_gt hn)) hη, ?_⟩, ?_⟩
      · show |turnAngle R (gainMap (latLong (toBall p))).1| < 2 * Real.pi
        rwa [gainMap_latLong_fst hn]
      · rw [Function.comp_apply, unLatLong_latLong_toBall hn, ofBall_toBall]
  have hdense : Dense {p : ℝ × ℂ | p.2 ≠ 0} :=
    (dense_compl_singleton (0 : ℂ)).preimage isOpenMap_snd
  exact (himg ▸ hAc.image _ hgc).subset_closure inter_subset_left
    (hdense.open_subset_closure_inter (isOpen_sumDomain hR))

end SeibergWitten.TorsionSide.BallCut

end
