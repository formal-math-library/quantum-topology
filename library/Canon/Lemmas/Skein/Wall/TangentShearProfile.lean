/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CupDefs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The shear at a tangential crossing of the wall: the cut-off family of shears

In coordinates `(x, y, z)` of `ℝ³`, with the wall `x = 0` and the height `z`, a band which is
tangent to the wall along the vertical segment over `(0, y₀)` is made transverse to the wall by
a shear `x ↦ x + c z * (y - y₀)` along the first coordinate, where `c` is a smooth function of
the height.  This file cuts the shear off: near a vertical segment it gives a smooth family of
shears `x ↦ x + l * c z * (y - y₀)` with compact support in a given neighbourhood of the
segment, whose cut-off `l` has its values in `[0, 1]`, vanishes at the time `0`, and is `1` near
the segment at the time `1`.  No manifold appears.

## Main results

* `Skein.exists_box_subset_of_segment_subset`: a neighbourhood of a vertical segment contains a
  box around it.
* `Skein.exists_isXShearFamily_mul_sub`: the cut-off family of shears.
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace Skein

/-- A neighbourhood of the vertical segment of `ℝ³` over the point `(0, y₀)` of the plane
between the heights `lo` and `hi` contains a box around the segment. -/
theorem exists_box_subset_of_segment_subset (y₀ : ℝ) {lo hi : ℝ} (hlh : lo ≤ hi)
    {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : IsOpen N)
    (hVN : ∀ z ∈ Icc lo hi, (!₂[0, y₀, z] : EuclideanSpace ℝ (Fin 3)) ∈ N) :
    ∃ r > 0, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ r → |q 1 - y₀| ≤ r → lo - r ≤ q 2 →
      q 2 ≤ hi + r → q ∈ N := by
  have hV : IsCompact ((fun z : ℝ => (!₂[0, y₀, z] : EuclideanSpace ℝ (Fin 3))) '' Icc lo hi) :=
    isCompact_Icc.image
      (KRel.contDiff_vec3 contDiff_const contDiff_const contDiff_id).continuous
  obtain ⟨ε, hε, hsub⟩ := hV.exists_thickening_subset_open hN (by
    rintro _ ⟨z, hz, rfl⟩
    exact hVN z hz)
  refine ⟨ε / 2, by positivity, fun q h0 h1 h2 h3 => hsub ?_⟩
  -- the nearest point of the segment
  have hz : max lo (min hi (q 2)) ∈ Icc lo hi := ⟨le_max_left _ _, max_le hlh (min_le_left _ _)⟩
  refine Metric.mem_thickening_iff.2 ⟨_, ⟨_, hz, rfl⟩, ?_⟩
  have h4 : |q 2 - max lo (min hi (q 2))| ≤ ε / 2 := by
    rw [abs_le]
    rcases le_total (q 2) lo with h5 | h5
    · rw [max_eq_left (le_trans (min_le_right _ _) h5)]
      constructor <;> linarith
    · rcases le_total (q 2) hi with h6 | h6
      · rw [min_eq_right h6, max_eq_right h5]
        constructor <;> linarith
      · rw [min_eq_left h6, max_eq_right hlh]
        constructor <;> linarith
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hε, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  have e0 : q 0 - (!₂[0, y₀, max lo (min hi (q 2))] : EuclideanSpace ℝ (Fin 3)) 0 = q 0 := by
    simp
  have e1 : q 1 - (!₂[0, y₀, max lo (min hi (q 2))] : EuclideanSpace ℝ (Fin 3)) 1 =
      q 1 - y₀ := by
    simp
  have e2 : q 2 - (!₂[0, y₀, max lo (min hi (q 2))] : EuclideanSpace ℝ (Fin 3)) 2 =
      q 2 - max lo (min hi (q 2)) := by
    simp
  rw [e0, e1, e2]
  have s0 := sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
  have s1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have s2 := sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
  nlinarith

/-- **The cut-off family of shears at a tangential crossing.**  For a smooth function `c` of
the height and a neighbourhood `N` of the vertical segment over `(0, y₀)` between the heights
`lo` and `hi` there is a smooth family of shears along the first coordinate with compact support
in `N` of the form `x ↦ x + l * c z * (y - y₀)`, where the cut-off `l` takes its values in
`[0, 1]`, vanishes at the time `0`, and is `1` near the segment at the time `1`.

The cut-off is a product of a function of the time and of bumps in the three coordinates; the
bump in `y` is chosen last, so narrow that the derivative in `x` of the shear stays positive. -/
theorem exists_isXShearFamily_mul_sub {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (y₀ : ℝ) {lo hi : ℝ}
    (hlh : lo ≤ hi) {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : IsOpen N)
    (hVN : ∀ z ∈ Icc lo hi, (!₂[0, y₀, z] : EuclideanSpace ℝ (Fin 3)) ∈ N) :
    ∃ (g : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (K : Set (EuclideanSpace ℝ (Fin 3)))
      (l : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ),
      KRel.IsXShearFamily g K ∧ K ⊆ N ∧
      (∀ u q, g (u, q) = q 0 + l (u, q) * (c (q 2) * (q 1 - y₀))) ∧
      (∀ u q, l (u, q) ∈ Icc (0 : ℝ) 1) ∧ (∀ q, l (0, q) = 0) ∧
      ∀ z ∈ Icc lo hi, ∀ᶠ q in 𝓝 (!₂[0, y₀, z] : EuclideanSpace ℝ (Fin 3)), l (1, q) = 1 := by
  obtain ⟨r, hr, hbox⟩ := exists_box_subset_of_segment_subset y₀ hlh hN hVN
  -- the bumps in `x` and in `z`, and the bounds which they give
  let ρ₁ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  let ρ₃ : ContDiffBump ((lo + hi) / 2) :=
    ⟨(hi - lo) / 2 + r / 2, (hi - lo) / 2 + r, by linarith, by linarith⟩
  obtain ⟨C, hC⟩ :=
    (ρ₁.contDiff.continuous_deriv (n := ∞) (by simp)).bounded_above_of_compact_support
      ρ₁.hasCompactSupport.deriv
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuous.continuousOn (s := Icc (lo - r) (hi + r)))
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM lo ⟨by linarith, by linarith⟩)
  have hCM : 0 ≤ C * M := mul_nonneg hC0 hM0
  -- the bump in `y`
  set d : ℝ := min r (1 / (C * M + 1)) with hd
  have hd0 : 0 < d := lt_min hr (by positivity)
  have hdr : d ≤ r := min_le_left _ _
  have hdCM : C * M * d < 1 := by
    have h1 : d ≤ 1 / (C * M + 1) := min_le_right _ _
    have h2 : C * M * (1 / (C * M + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by linarith)]
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hCM) h2
  let ρ₂ : ContDiffBump y₀ := ⟨d / 2, d, by positivity, by linarith⟩
  have hρ₁0 : ∀ x : ℝ, r ≤ |x| → ρ₁ x = 0 := fun x hx =>
    ρ₁.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
  have hρ₂0 : ∀ y : ℝ, d ≤ |y - y₀| → ρ₂ y = 0 := fun y hy =>
    ρ₂.zero_of_le_dist (by rwa [Real.dist_eq])
  have hρ₃0 : ∀ z : ℝ, z ∉ Ioo (lo - r) (hi + r) → ρ₃ z = 0 := by
    intro z hz
    refine ρ₃.zero_of_le_dist ?_
    rw [Real.dist_eq]
    change (hi - lo) / 2 + r ≤ |z - (lo + hi) / 2|
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz
    rcases hz with hz | hz
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  -- the cut-off and the shears
  set l : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun p =>
    Real.smoothTransition p.1 * (ρ₁ (p.2 0) * (ρ₂ (p.2 1) * ρ₃ (p.2 2))) with hl
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i := fun i =>
    (KRel.contDiff_coord i).comp contDiff_snd
  have hl_smooth : ContDiff ℝ ∞ l :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((ρ₁.contDiff.comp (hx 0)).mul ((ρ₂.contDiff.comp (hx 1)).mul (ρ₃.contDiff.comp (hx 2))))
  have hl01 : ∀ u q, l (u, q) ∈ Icc (0 : ℝ) 1 := fun u q =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _)
      (mul_nonneg ρ₁.nonneg (mul_nonneg ρ₂.nonneg ρ₃.nonneg)),
      mul_le_one₀ (Real.smoothTransition.le_one _)
        (mul_nonneg ρ₁.nonneg (mul_nonneg ρ₂.nonneg ρ₃.nonneg))
        (mul_le_one₀ ρ₁.le_one (mul_nonneg ρ₂.nonneg ρ₃.nonneg)
          (mul_le_one₀ ρ₂.le_one ρ₃.nonneg ρ₃.le_one))⟩
  refine ⟨fun p => p.2 0 + l p * (c (p.2 2) * (p.2 1 - y₀)),
    (fun w : ℝ × ℝ × ℝ => (!₂[w.1, w.2.1, w.2.2] : EuclideanSpace ℝ (Fin 3))) ''
      (Icc (-r) r ×ˢ Icc (y₀ - d) (y₀ + d) ×ˢ Icc (lo - r) (hi + r)), l,
    ⟨(hx 0).add (hl_smooth.mul ((hc.comp (hx 2)).mul ((hx 1).sub contDiff_const))), ?_,
      fun u q hq => ?_, fun u q => ?_⟩, ?_, fun u q => rfl, hl01, fun q => ?_, fun z hz => ?_⟩
  · -- the support is compact
    exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
      (KRel.contDiff_vec3 contDiff_fst (contDiff_fst.comp contDiff_snd)
        (contDiff_snd.comp contDiff_snd)).continuous
  · -- outside the support the cut-off vanishes
    have h0 : ρ₁ (q 0) * (ρ₂ (q 1) * ρ₃ (q 2)) = 0 := by
      by_contra hne
      have h1 : |q 0| < r := by
        by_contra h1
        exact hne (by rw [hρ₁0 _ (not_lt.1 h1), zero_mul])
      have h2 : |q 1 - y₀| < d := by
        by_contra h2
        exact hne (by rw [hρ₂0 _ (not_lt.1 h2), zero_mul, mul_zero])
      have h3 : q 2 ∈ Ioo (lo - r) (hi + r) := by
        by_contra h3
        exact hne (by rw [hρ₃0 _ h3, mul_zero, mul_zero])
      rw [abs_lt] at h1 h2
      exact hq ⟨(q 0, q 1, q 2), ⟨⟨h1.1.le, h1.2.le⟩, ⟨by linarith, by linarith⟩,
        ⟨h3.1.le, h3.2.le⟩⟩, (KRel.eq_vec3 q).symm⟩
    simp only [hl, h0, mul_zero, zero_mul, add_zero]
  · -- the derivative along the first coordinate
    set A : ℝ := Real.smoothTransition u * (ρ₂ (q 1) * ρ₃ (q 2)) * (c (q 2) * (q 1 - y₀))
      with hA
    have he : (fun x : ℝ => (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
        p.2 0 + l p * (c (p.2 2) * (p.2 1 - y₀))) (u, !₂[x, q 1, q 2])) =
        fun x : ℝ => x + ρ₁ x * A := by
      funext x
      simp only [hl, hA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have hder : HasDerivAt (fun x : ℝ => x + ρ₁ x * A) (1 + deriv ρ₁ (q 0) * A) (q 0) :=
      (hasDerivAt_id (q 0)).add
        ((ρ₁.contDiff.differentiable (n := ∞) (by simp) (q 0)).hasDerivAt.mul_const A)
    rw [he, hder.deriv]
    have hAb : |A| ≤ M * d := by
      by_cases h2 : |q 1 - y₀| < d
      · by_cases h3 : q 2 ∈ Ioo (lo - r) (hi + r)
        · have h4 : |c (q 2)| ≤ M := hM (q 2) ⟨h3.1.le, h3.2.le⟩
          have h5 : |Real.smoothTransition u * (ρ₂ (q 1) * ρ₃ (q 2))| ≤ 1 := by
            rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
              (mul_nonneg ρ₂.nonneg ρ₃.nonneg))]
            exact mul_le_one₀ (Real.smoothTransition.le_one _)
              (mul_nonneg ρ₂.nonneg ρ₃.nonneg) (mul_le_one₀ ρ₂.le_one ρ₃.nonneg ρ₃.le_one)
          rw [hA, abs_mul, abs_mul (c (q 2))]
          calc |Real.smoothTransition u * (ρ₂ (q 1) * ρ₃ (q 2))| * (|c (q 2)| * |q 1 - y₀|)
              ≤ 1 * (M * d) :=
                mul_le_mul h5 (mul_le_mul h4 h2.le (abs_nonneg _) hM0)
                  (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
            _ = M * d := one_mul _
        · rw [hA, hρ₃0 _ h3]
          simpa using mul_nonneg hM0 hd0.le
      · rw [hA, hρ₂0 _ (not_lt.1 h2)]
        simpa using mul_nonneg hM0 hd0.le
    have hb : |deriv ρ₁ (q 0) * A| < 1 := by
      rw [abs_mul]
      calc |deriv ρ₁ (q 0)| * |A| ≤ C * (M * d) :=
            mul_le_mul (hC (q 0)) hAb (abs_nonneg _) hC0
        _ = C * M * d := by ring
        _ < 1 := hdCM
    linarith [(abs_lt.1 hb).1]
  · -- the support lies in the neighbourhood
    rintro _ ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    refine hbox _ ?_ ?_ ?_ ?_
    · simpa using abs_le.2 h1
    · have : |w.2.1 - y₀| ≤ r := abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
      simpa using this
    · simpa using h3.1
    · simpa using h3.2
  · -- the time `0`
    simp only [hl, Real.smoothTransition.zero, zero_mul]
  · -- the time `1`, near the segment
    have hcont : ∀ i : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
      (KRel.contDiff_coord i).continuous
    have e0 : ∀ᶠ q : EuclideanSpace ℝ (Fin 3) in 𝓝 (!₂[0, y₀, z]), |q 0| < r / 2 :=
      (hcont 0).abs.continuousAt.eventually_lt continuousAt_const (by simpa using half_pos hr)
    have e1 : ∀ᶠ q : EuclideanSpace ℝ (Fin 3) in 𝓝 (!₂[0, y₀, z]), |q 1 - y₀| < d / 2 :=
      ((hcont 1).sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const
        (by simpa using half_pos hd0)
    have e2 : ∀ᶠ q : EuclideanSpace ℝ (Fin 3) in 𝓝 (!₂[0, y₀, z]), lo - r / 2 < q 2 :=
      continuousAt_const.eventually_lt (hcont 2).continuousAt (by simpa using by linarith [hz.1])
    have e3 : ∀ᶠ q : EuclideanSpace ℝ (Fin 3) in 𝓝 (!₂[0, y₀, z]), q 2 < hi + r / 2 :=
      (hcont 2).continuousAt.eventually_lt continuousAt_const (by simpa using by linarith [hz.2])
    filter_upwards [e0, e1, e2, e3] with q h0 h1 h2 h3
    have r1 : ρ₁ (q 0) = 1 :=
      ρ₁.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        exact h0.le)
    have r2 : ρ₂ (q 1) = 1 :=
      ρ₂.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact h1.le)
    have r3 : ρ₃ (q 2) = 1 :=
      ρ₃.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq]
        change |q 2 - (lo + hi) / 2| ≤ (hi - lo) / 2 + r / 2
        rw [abs_le]
        constructor <;> linarith)
    simp only [hl, Real.smoothTransition.one, r1, r2, r3, mul_one]

end Skein
