/-
The straightened trivial arc at the wall as a picture in the box.
-/
import Canon.Lemmas.Skein.SLnCounit.WallBoxPicture
import Canon.Lemmas.Skein.SLnCounit.WallCapPart

/-!
# The trivial arc at the wall in the box

The straightened trivial arc at the wall is a picture in the box without vertices, with two ends,
at the heights `-1/2` and `1/2`, of opposite directions.

## Main results

* `Skein.SLnCounit.isBoxPicture_capAtWall`: the picture of the arc.
-/

open Set Filter RibbonGraphB
open scoped Topology

noncomputable section

namespace Skein.SLnCounit

open WebPicture

variable {r ρ ε : ℝ}

/-- Up to the wall the curve lies on the diagonal of the square, over the profile. -/
theorem capCurve_of_le {t : ℝ} (ht : capHeight r t ≤ 6 / 10) :
    capCurve r ε t = (1 / 2 + r * capLift ε t, 1 / 2 + r * capLift ε t, capHeight r t) := by
  simp only [capCurve, collarCurve, smoothStep_of_le (show (8 / 10 : ℝ) < 9 / 10 by norm_num)
    (show capHeight r t ≤ 8 / 10 by linarith),
    smoothStep_of_le (show (6 / 10 : ℝ) < 7 / 10 by norm_num) ht]
  ring_nf

/-- **The trivial arc at the wall in the box.** -/
theorem isBoxPicture_capAtWall (b : Bool) (hr : 0 < r) (hρ : 3 / 4 ≤ ρ) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 16) {g : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hg : Differentiable ℝ g)
    (hgt : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      g (!₂[1 / 4 - t ^ 2, t], t) = (!₂[1 / 4 - t ^ 2, capProfile ε t], capProfile ε t) ∧
        fderiv ℝ g (!₂[1 / 4 - t ^ 2, t], t) (0, 1) = (0, 1)) :
    IsBoxPicture r ρ (wallFrame r g '' (capAtWall b ∩ pairsOver (standardWallBox ρ))) ∅
      ![-1 / 2, 1 / 2] ![!b, b] := by
  rw [wallFrame_capAtWall hr (by linarith) hε hε' b hg hgt]
  have hle : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), capHeight r t ≤ 6 / 10 := fun t ht => by
    have h2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
    simp only [capHeight]
    nlinarith
  refine ⟨?_, fun j => ?_, empty_subset _, ?_, fun j z hz hp => ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    norm_num
  · fin_cases j <;> norm_num <;> linarith
  · rintro z ⟨t, -, -, a, c, d, ha, hc, h1, h2⟩
    exact SameFrame.trans (SameFrame.symm ⟨a, c, d, ha, hc, h1, h2⟩)
      ⟨a, 1, 0, ha, one_pos, h1, by simp⟩
  · obtain ⟨t, ht, hzt, a, c, d, ha, -, h1, -⟩ := hz
    have h := capCurve_of_le (ε := ε) (hle t ht)
    rw [hp, wallEnd, h, Prod.mk.injEq, Prod.mk.injEq] at hzt
    obtain ⟨e1, -, e3⟩ := hzt
    have hlift : capLift ε t = ![-1 / 2, 1 / 2] j := mul_left_cancel₀ hr.ne' (by linarith)
    have hsq : t ^ 2 = 1 / 4 := by
      simp only [capHeight] at e3
      exact mul_left_cancel₀ hr.ne' (by linarith)
    have htj : t = ![-1 / 2, 1 / 2] j := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq.trans (by norm_num : (1 / 4 : ℝ) = (1 / 2) ^ 2))
        with e | e
      · rw [← hlift, capLift_upper hε hε' (by linarith) (by linarith), e]
      · rw [← hlift, capLift_lower hε hε' (by linarith) (by linarith), e]
        norm_num
    have hev : capCurve r ε =ᶠ[𝓝 t] fun s =>
        (1 / 2 + r * ![-1 / 2, 1 / 2] j, 1 / 2 + r * ![-1 / 2, 1 / 2] j, capHeight r s) := by
      have hc : capLift ε =ᶠ[𝓝 t] fun _ => ![-1 / 2, 1 / 2] j := by
        fin_cases j
        · exact capLift_eventuallyEq_lower hε hε' (by simp [htj]; norm_num) (by linarith)
        · exact capLift_eventuallyEq_upper hε hε' (by simp [htj]) (by linarith)
      have hh : ∀ᶠ s in 𝓝 t, capHeight r s < 6 / 10 :=
        (contDiff_capHeight r).continuous.continuousAt.eventually_lt_const (by linarith)
      filter_upwards [hc, hh] with s hs hs'
      rw [capCurve_of_le hs'.le, hs]
    have hd : deriv (capCurve r ε) t = (0, 0, 2 * r * t) := hev.deriv_eq.trans
      ((hasDerivAt_const t _).prodMk
        ((hasDerivAt_const t _).prodMk (hasDerivAt_capHeight r t))).deriv
    simp only [h1, hd]
    fin_cases j <;> cases b <;> simp [htj, outward] <;> nlinarith [mul_pos ha hr]
  · rintro p (hp | ⟨j, rfl⟩)
    · exact absurd hp (notMem_empty p)
    refine ⟨{(0, 0, 1)}, finite_singleton _, by simp [Prod.ext_iff], ?_⟩
    have h1 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (wallEnd r (![-1 / 2, 1 / 2] j)), 1 / 2 - r * ε < q.2.2 :=
      (continuous_snd.comp continuous_snd).continuousAt.eventually_const_lt
        (by simp only [wallEnd, Function.comp_apply]; nlinarith)
    have h2 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (wallEnd r (![-1 / 2, 1 / 2] j)),
        |q.1 - (wallEnd r (![-1 / 2, 1 / 2] j)).1| < r / 2 :=
      (continuous_abs.comp (continuous_fst.sub continuous_const)).continuousAt.eventually_lt_const
        (by simp only [Function.comp_apply, Pi.sub_apply, sub_self, abs_zero]; linarith)
    filter_upwards [h1, h2] with q hq hq' z hz hzq
    obtain ⟨t, ht, hzt, -⟩ := hz
    rw [hzq, capCurve_of_le (hle t ht)] at hzt
    subst hzt
    simp only [capHeight] at hq
    have hx : 1 / 4 - t ^ 2 < ε := lt_of_mul_lt_mul_left (by linarith) hr.le
    refine ⟨_, rfl, ?_⟩
    have hlift : capLift ε t = ![-1 / 2, 1 / 2] j := by
      simp only [wallEnd, add_sub_add_left_eq_sub] at hq'
      rw [← mul_sub, abs_mul, abs_of_pos hr] at hq'
      have hs : |capLift ε t - ![-1 / 2, 1 / 2] j| < 1 / 2 :=
        lt_of_mul_lt_mul_left (by linarith) hr.le
      obtain ⟨s1, s2⟩ := abs_lt.1 hs
      rcases le_total 0 t with h | h
      · rw [capLift_upper hε hε' h hx.le] at s1 s2 ⊢
        fin_cases j <;> simp at s1 s2 ⊢ ; linarith
      · rw [capLift_lower hε hε' h hx.le] at s1 s2 ⊢
        fin_cases j <;> simp at s1 s2 ⊢ ; linarith
    simp [cross, wallEnd, hlift]

end Skein.SLnCounit

end
