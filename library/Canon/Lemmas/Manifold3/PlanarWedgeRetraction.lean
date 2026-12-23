/-
A wedge of circles tangent at the origin as a retract of the plane without finitely many points.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max

/-!
# A wedge of tangent circles is a retract of a punctured plane

The inversion `z ↦ z⁻¹` carries circles tangent to the imaginary axis at `0` onto vertical
lines.  In that picture a point moves to the nearest line and is stretched vertically, towards
infinity at the points half way between two lines and far out.  So the wedge of the circles is a
retract of the plane without finitely many points of the real axis.

## Main results

* `PlanarWedge.exists_retraction`.
-/

open Set Topology Filter

noncomputable section

namespace PlanarWedge

/-- The origin and the points whose inverse has real part among the `b i`. -/
def tangentWedge {g : ℕ} (b : Fin g → ℝ) : Set ℂ :=
  insert 0 {z | ∃ i, z⁻¹.re = b i}

variable {g : ℕ}

/-- The bound beyond which the stretching sends everything to the origin. -/
def farBound (b : Fin g → ℝ) : ℝ := (∑ i, |b i|) + 1

/-- A weight that vanishes half way between neighbouring lines and far out, and is positive on
the lines. -/
theorem exists_gapWeight (b : Fin g → ℝ) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ u, 0 ≤ φ u) ∧ (∀ i, 0 < φ (b i)) ∧
      (∃ M : Finset ℝ, ∀ u, φ u = 0 → farBound b ≤ |u| ∨ u ∈ M) ∧
      (∀ u, farBound b ≤ |u| → φ u = 0) ∧
      ∀ i j u, b i ≠ b j → |u - b i| = |u - b j| → (∀ k, |u - b i| ≤ |u - b k|) → φ u = 0 := by
  classical
  -- only midpoints of two adjacent lines matter
  let bad : Finset ℝ := (Finset.univ.filter fun q : Fin g × Fin g => b q.1 ≠ b q.2 ∧
      ∀ k, |(b q.1 + b q.2) / 2 - b q.1| ≤ |(b q.1 + b q.2) / 2 - b k|).image
    fun q => (b q.1 + b q.2) / 2
  refine ⟨fun u => max 0 (farBound b - |u|) * ∏ m ∈ bad, |u - m|,
    Continuous.mul (by fun_prop) (continuous_finsetProd _ fun m _ => by fun_prop),
    fun u => mul_nonneg (le_max_left _ _) (Finset.prod_nonneg fun m _ => abs_nonneg _),
    fun i => mul_pos (lt_max_of_lt_right ?_) (Finset.prod_pos fun m hm => ?_),
    ⟨bad, fun u hu => ?_⟩,
    fun u hu => by simp [hu], fun i j u hne heq hmin => ?_⟩
  · have : |b i| ≤ ∑ k, |b k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (b k)) (Finset.mem_univ i)
    simp only [farBound]
    linarith
  · obtain ⟨⟨s, t⟩, hq, rfl⟩ := Finset.mem_image.1 hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine abs_pos.2 (sub_ne_zero.2 fun h => hq.1 ?_)
    have h' := hq.2 i
    rw [← h, sub_self, abs_zero, abs_nonpos_iff] at h'
    linarith
  · rcases mul_eq_zero.1 hu with h | h
    · left; simpa using h
    · obtain ⟨m, hm, hm0⟩ := Finset.prod_eq_zero_iff.1 h
      right
      rwa [sub_eq_zero.1 (abs_eq_zero.1 hm0)]
  · have hu : u = (b i + b j) / 2 := by
      rcases abs_eq_abs.1 heq with h | h
      · exact absurd (sub_right_injective h) hne
      · linarith
    have hmem : u ∈ bad :=
      Finset.mem_image.2 ⟨(i, j), by simpa [← hu, hne] using hmin, hu.symm⟩
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hmem (by simp))

/-- **The retraction.**  The wedge is a retract of the plane without finitely many points of the
real axis, none of them on the wedge. -/
theorem exists_retraction (b : Fin g → ℝ) (hb : ∀ i, b i ≠ 0) :
    ∃ (M : Finset ℝ) (r : ℂ → ℂ), (∀ m ∈ M, (m : ℂ) ∉ tangentWedge b) ∧
      ContinuousOn r {z : ℂ | ∀ m ∈ M, z ≠ (m : ℂ)} ∧ (∀ z, r z ∈ tangentWedge b) ∧
      ∀ z ∈ tangentWedge b, r z = z := by
  classical
  rcases isEmpty_or_nonempty (Fin g) with hg | hg
  · refine ⟨∅, fun _ => 0, by simp, continuousOn_const, fun _ => mem_insert _ _, fun z hz => ?_⟩
    rcases hz with rfl | ⟨i, -⟩
    · rfl
    · exact isEmptyElim i
  obtain ⟨φ, hφc, hφ0, hφb, ⟨Mid, hMid⟩, hfar, htie⟩ := exists_gapWeight b
  have hnear : ∀ u, ∃ i, ∀ k, |u - b i| ≤ |u - b k| := fun u => by
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun k => |u - b k|)
      Finset.univ_nonempty
    exact ⟨i, fun k => hi k (Finset.mem_univ k)⟩
  choose near hnear using hnear
  let r : ℂ → ℂ := fun z =>
    if z = 0 ∨ φ z⁻¹.re = 0 then 0
    else (⟨b (near z⁻¹.re), z⁻¹.im * φ (b (near z⁻¹.re)) / φ z⁻¹.re⟩ : ℂ)⁻¹
  let M : Finset ℝ := ((insert (farBound b) (insert (-farBound b) Mid)).filter
    fun m => φ m = 0 ∧ m ≠ 0).image fun m => m⁻¹
  have hfix : ∀ z ∈ tangentWedge b, r z = z := fun z hz => by
    rcases hz with rfl | ⟨i, hi⟩
    · simp [r]
    have hbn : b (near z⁻¹.re) = b i := by
      have h := hnear z⁻¹.re i
      rw [hi, sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at h
      rw [hi, ← h]
    rcases eq_or_ne z 0 with hz0 | hz0
    · simp [r, hz0]
    · simp only [r, hz0, false_or]
      rw [hi] at hbn ⊢
      rw [if_neg (hφb i).ne', hbn, mul_div_assoc, div_self (hφb i).ne', mul_one]
      have : (⟨b i, z⁻¹.im⟩ : ℂ) = z⁻¹ := Complex.ext hi.symm rfl
      rw [this, inv_inv]
  refine ⟨M, r, fun m hm => ?_, fun z hz => ?_, fun z => ?_, hfix⟩
  · obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨hμ', hμ0⟩ := (Finset.mem_filter.1 hμ).2
    rintro (h | ⟨i, hi⟩)
    · exact hμ0 (by simpa using h)
    · have : μ = b i := by
        rw [← hi]
        simp
      exact (hφb i).ne' (this ▸ hμ')
  · refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨B, hB⟩ : ∃ B, ∀ u, φ u ≤ B := by
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := -farBound b) (b := farBound b)).bddAbove_image
        hφc.continuousOn
      refine ⟨max B 0, fun u => ?_⟩
      rcases le_or_gt (farBound b) |u| with h | h
      · rw [hfar u h]; exact le_max_right _ _
      · exact (hB (mem_image_of_mem φ ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩)).trans
          (le_max_left _ _)
    obtain ⟨c, hc, hcb⟩ : ∃ c > 0, ∀ i, c ≤ φ (b i) := by
      obtain ⟨i, -, hi⟩ :=
        Finset.exists_min_image Finset.univ (fun k => φ (b k)) Finset.univ_nonempty
      exact ⟨φ (b i), hφb i, fun k => hi k (Finset.mem_univ k)⟩
    -- away from the axis the stretched point is far out
    have hbound : ∀ y, y⁻¹.im ≠ 0 → ‖r y‖ ≤ φ y⁻¹.re / (c * |y⁻¹.im|) := fun y hv => by
      simp only [r]
      split_ifs with h
      · rw [norm_zero]
        exact div_nonneg (hφ0 _) (mul_nonneg hc.le (abs_nonneg _))
      push Not at h
      rw [norm_inv]
      have hpos : 0 < φ y⁻¹.re := lt_of_le_of_ne (hφ0 _) (Ne.symm h.2)
      have him : c * |y⁻¹.im| / φ y⁻¹.re ≤
          ‖(⟨b (near y⁻¹.re), y⁻¹.im * φ (b (near y⁻¹.re)) / φ y⁻¹.re⟩ : ℂ)‖ := by
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        rw [abs_div, abs_mul, abs_of_pos hpos, abs_of_pos (hφb _), mul_comm c]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hcb _) (abs_nonneg _)) hpos.le
      have := inv_anti₀ (by positivity) him
      rwa [inv_div] at this
    rcases eq_or_ne z 0 with rfl | hz0
    · have hr0 : r 0 = 0 := by simp [r]
      refine Metric.continuousAt_iff.2 fun ε hε => ?_
      -- near the origin the inverse is far out
      set R := farBound b + |B| / (c * ε) + 1
      have hfb : 0 < farBound b :=
        add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos
      have hR : 0 < R := by positivity
      refine ⟨1 / (2 * R), by positivity, fun y hy => ?_⟩
      rw [dist_zero_right] at hy
      rw [hr0, dist_zero_right]
      rcases eq_or_ne y 0 with rfl | hy0
      · simpa [r] using hε
      have hbig : 2 * R < ‖y⁻¹‖ := by
        rw [norm_inv, lt_inv_comm₀ (by positivity) (norm_pos_iff.2 hy0)]
        simpa using hy
      rcases le_or_gt (farBound b) |y⁻¹.re| with h | h
      · simp only [r]
        rwa [if_pos (Or.inr (hfar _ h)), norm_zero]
      have hd : 0 ≤ |B| / (c * ε) := by positivity
      have hv : |B| / (c * ε) < |y⁻¹.im| := by
        have := Complex.norm_le_abs_re_add_abs_im y⁻¹
        linarith
      have hvpos : 0 < |y⁻¹.im| := hd.trans_lt hv
      refine (hbound y (abs_pos.1 hvpos)).trans_lt ?_
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hv
      calc φ y⁻¹.re ≤ |B| := (hB _).trans (le_abs_self B)
        _ < |y⁻¹.im| * (c * ε) := hv
        _ = ε * (c * |y⁻¹.im|) := by ring
    have hinv : ContinuousAt (fun y : ℂ => y⁻¹) z := continuousAt_inv₀ hz0
    have hre : ContinuousAt (fun y : ℂ => y⁻¹.re) z := Complex.continuous_re.continuousAt.comp hinv
    have him : ContinuousAt (fun y : ℂ => y⁻¹.im) z := Complex.continuous_im.continuousAt.comp hinv
    have hw : ContinuousAt (fun y : ℂ => φ y⁻¹.re) z := hφc.continuousAt.comp hre
    rcases eq_or_ne (φ z⁻¹.re) 0 with h0 | h0
    · have hrz : r z = 0 := by simp only [r]; rw [if_pos (Or.inr h0)]
      rcases eq_or_ne z⁻¹.im 0 with hv | hv
      · -- on the axis: beyond the far bound
        have hlt : farBound b < |z⁻¹.re| := by
          have hzr : z = ((z⁻¹.re)⁻¹ : ℝ) := by
            have : z⁻¹ = (z⁻¹.re : ℂ) := Complex.ext (by simp) (by simp [hv])
            rw [Complex.ofReal_inv, ← this, inv_inv]
          have hne : z⁻¹.re ≠ 0 := fun h => hz0 (by rw [hzr, h]; simp)
          have hnot : z⁻¹.re ∉ insert (farBound b) (insert (-farBound b) Mid) := fun h =>
            hz _ (Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨h, h0, hne⟩, rfl⟩) hzr
          simp only [Finset.mem_insert, not_or] at hnot
          rcases hMid _ h0 with h | h
          · refine lt_of_le_of_ne h fun e => ?_
            rcases abs_choice z⁻¹.re with h' | h' <;> rw [h'] at e
            · exact hnot.1 e.symm
            · exact hnot.2.1 (by linarith)
          · exact absurd h hnot.2.2
        have : ∀ᶠ y in 𝓝 z, r y = r z := by
          filter_upwards [(continuous_abs.continuousAt.comp hre).eventually (lt_mem_nhds hlt)]
            with y hy
          simp only [hrz, r]
          rw [if_pos (Or.inr (hfar _ hy.le))]
        exact ContinuousAt.congr continuousAt_const (this.mono fun y hy => hy.symm)
      · rw [ContinuousAt, hrz]
        refine squeeze_zero_norm' ((him.eventually_ne hv).mono hbound) ?_
        have hv' : ContinuousAt (fun y => φ y⁻¹.re / (c * |y⁻¹.im|)) z :=
          hw.div (continuousAt_const.mul him.abs) (mul_ne_zero hc.ne' (abs_ne_zero.2 hv))
        have h := hv'.tendsto
        rwa [h0, zero_div] at h
    · -- the nearest line is locally constant
      have hconst : ∀ᶠ y in 𝓝 z, b (near y⁻¹.re) = b (near z⁻¹.re) := by
        have hall : ∀ k, b k ≠ b (near z⁻¹.re) →
            ∀ᶠ y in 𝓝 z, |y⁻¹.re - b (near z⁻¹.re)| < |y⁻¹.re - b k| := fun k hk => by
          refine (hre.sub continuousAt_const).abs.eventually_lt (hre.sub continuousAt_const).abs ?_
          exact lt_of_le_of_ne (hnear _ k) fun e => h0 (htie _ _ _ hk.symm e (hnear _))
        have : ∀ᶠ y in 𝓝 z, ∀ k, b k ≠ b (near z⁻¹.re) →
            |y⁻¹.re - b (near z⁻¹.re)| < |y⁻¹.re - b k| := by
          refine eventually_all.2 fun k => ?_
          by_cases hk : b k = b (near z⁻¹.re)
          · exact Eventually.of_forall fun y h => absurd hk h
          · exact (hall k hk).mono fun y hy _ => hy
        filter_upwards [this] with y hy
        by_contra hne
        exact absurd (hy _ hne) (not_lt.2 (hnear _ _))
      set βz := b (near z⁻¹.re)
      have hne : (⟨βz, z⁻¹.im * φ βz / φ z⁻¹.re⟩ : ℂ) ≠ 0 := fun h =>
        hb _ (Complex.ext_iff.1 h).1
      refine ContinuousAt.congr (ContinuousAt.inv₀ (f := fun y : ℂ =>
        (⟨βz, y⁻¹.im * φ βz / φ y⁻¹.re⟩ : ℂ)) ?_ hne) ?_
      · exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
          (continuousAt_const.prodMk ((him.mul continuousAt_const).div hw h0))
      · filter_upwards [hconst, hw.eventually_ne h0, eventually_ne_nhds hz0] with y hy h1 h2
        simp only [r]
        rw [if_neg (not_or.2 ⟨h2, h1⟩), hy]
        rfl
  · simp only [r]
    split_ifs with h
    · exact mem_insert _ _
    · exact Or.inr ⟨near z⁻¹.re, by rw [inv_inv]⟩

end PlanarWedge
