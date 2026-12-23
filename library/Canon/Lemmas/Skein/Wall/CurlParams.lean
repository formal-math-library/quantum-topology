/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CurlShears

/-!
# The small parameters of the passage of a curl through the wall

The passage of a curl through the wall (`Skein.KRel.IsCurl`) flattens the curl near its two
turning points and pushes a needle through the wall there.  This file chooses the parameters
of these moves.

## Main results

* `Skein.KRel.IsCurl.exists_passage_params`: an interval of parameters on which the height
  increases, a common margin of the two tips, a radius of the flattenings and a distance of the
  tips from the wall.
-/

open scoped ContDiff Topology
open Set

namespace Skein.KRel

variable {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ}

/-- Near a parameter `s₀` a continuous function stays within a given positive distance of its
value at `s₀`, on a closed interval about `s₀`. -/
private theorem exists_pos_forall_abs_sub_lt {f : ℝ → ℝ} (hf : Continuous f) (s₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧ ∀ s, |s - s₀| ≤ r → |f s - f s₀| < ε := by
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hf.continuousAt ε hε
  refine ⟨r / 2, half_pos hr, fun s hs => ?_⟩
  have := hball (x := s) (by rw [Real.dist_eq]; linarith)
  rwa [Real.dist_eq] at this

/-- **The small parameters of the passage.**  For a curl there are an interval `[sa, sb]` on
which the height increases, a common margin `m ≤ 1` of the two tips, a radius `rf` of the
flattenings so small that, within `2 rf` of a turning point, the first coordinate has changed
by at most `m / 4` and has not reached the first coordinate of the other turning point, and a
distance `δ₁` of the tips from the wall. -/
theorem IsCurl.exists_passage_params (hc : IsCurl X Y Z sE sW ρ) :
    ∃ sa sb m rf δ₁ : ℝ, sa < sE - 2 * rf ∧ sW + 2 * rf < sb ∧ StrictMonoOn Z (Icc sa sb) ∧
      0 < m ∧ m ≤ 1 ∧ IsTip X Y Z sE ρ m ∧ IsTip X Y Z sW ρ m ∧ 0 < rf ∧ 2 * rf ≤ ρ ∧
      2 * rf * |deriv Y sE| ≤ m / 2 ∧ 2 * rf * |deriv Y sW| ≤ m / 2 ∧
      (∀ s, |s - sE| ≤ 2 * rf → X sW < X s ∧ X sE - X s ≤ m / 4) ∧
      (∀ s, |s - sW| ≤ 2 * rf → X s < X sE ∧ X s - X sW ≤ m / 4) ∧
      0 < δ₁ ∧ δ₁ ≤ m / 4 ∧ δ₁ < X sW - X sa ∧ δ₁ < X sb - X sE := by
  obtain ⟨sa, sb, hsa, hsb, hXa, hXb, hmono⟩ := hc.height
  obtain ⟨mE, hmE, hTE⟩ := hc.exists_isTip_fst
  obtain ⟨mW, hmW, hTW⟩ := hc.exists_isTip_snd
  -- the common margin
  set m : ℝ := min 1 (min mE mW) with hm
  have hm0 : 0 < m := lt_min one_pos (lt_min hmE hmW)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmE' : m ≤ mE := (min_le_right _ _).trans (min_le_left _ _)
  have hmW' : m ≤ mW := (min_le_right _ _).trans (min_le_right _ _)
  -- continuity of the first coordinate at the turning points
  have hgap : 0 < X sE - X sW := sub_pos.2 hc.fst_sW_lt_fst_sE
  set ε : ℝ := min (m / 4) (X sE - X sW) with hε
  have hε0 : 0 < ε := lt_min (by positivity) hgap
  obtain ⟨r₁, hr₁, hX₁⟩ := exists_pos_forall_abs_sub_lt hc.contDiff_fst.continuous sE hε0
  obtain ⟨r₂, hr₂, hX₂⟩ := exists_pos_forall_abs_sub_lt hc.contDiff_fst.continuous sW hε0
  -- the radius of the flattenings
  have hyE : 0 < 4 * (|deriv Y sE| + 1) := by positivity
  have hyW : 0 < 4 * (|deriv Y sW| + 1) := by positivity
  set rf : ℝ := min (ρ / 2) (min ((sE - sa) / 4) (min ((sb - sW) / 4)
    (min (m / (4 * (|deriv Y sE| + 1))) (min (m / (4 * (|deriv Y sW| + 1)))
      (min (r₁ / 2) (r₂ / 2)))))) with hrf
  have hrf0 : 0 < rf := by
    refine lt_min (half_pos hc.radius_pos) (lt_min (by linarith) (lt_min (by linarith)
      (lt_min (div_pos hm0 hyE) (lt_min (div_pos hm0 hyW) (lt_min (half_pos hr₁)
        (half_pos hr₂))))))
  have h1 : rf ≤ ρ / 2 := min_le_left _ _
  have h2 : rf ≤ (sE - sa) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : rf ≤ (sb - sW) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : rf ≤ m / (4 * (|deriv Y sE| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have h5 : rf ≤ m / (4 * (|deriv Y sW| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have h6 : rf ≤ r₁ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have h7 : rf ≤ r₂ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hY : ∀ y : ℝ, rf ≤ m / (4 * (|y| + 1)) → 2 * rf * |y| ≤ m / 2 := by
    intro y hy
    have hpos : 0 < 4 * (|y| + 1) := by positivity
    have e1 : rf * (4 * (|y| + 1)) ≤ m := (le_div_iff₀ hpos).1 hy
    nlinarith [abs_nonneg y]
  -- the distance of the tips from the wall
  set δ₁ : ℝ := min (m / 4) (min ((X sW - X sa) / 2) ((X sb - X sE) / 2)) with hδ
  have hδ0 : 0 < δ₁ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hδ1 : δ₁ ≤ m / 4 := min_le_left _ _
  have hδ2 : δ₁ ≤ (X sW - X sa) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ₁ ≤ (X sb - X sE) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨sa, sb, m, rf, δ₁, by linarith, by linarith, hmono, hm0, hm1, hTE.mono hmE',
    hTW.mono hmW', hrf0, by linarith, hY _ h4, hY _ h5, fun s hs => ?_, fun s hs => ?_, hδ0,
    hδ1, by linarith, by linarith⟩
  · have hlt := abs_lt.1 (hX₁ s (hs.trans (by linarith)))
    have e1 : ε ≤ m / 4 := min_le_left _ _
    have e2 : ε ≤ X sE - X sW := min_le_right _ _
    exact ⟨by linarith [hlt.1], by linarith [hlt.1]⟩
  · have hlt := abs_lt.1 (hX₂ s (hs.trans (by linarith)))
    have e1 : ε ≤ m / 4 := min_le_left _ _
    have e2 : ε ≤ X sE - X sW := min_le_right _ _
    exact ⟨by linarith [hlt.2], by linarith [hlt.2]⟩

end Skein.KRel
