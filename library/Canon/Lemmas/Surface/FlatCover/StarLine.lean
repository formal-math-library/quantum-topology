/-
Lines around a cusp moved onto itself by a deck transformation.
-/
import Canon.Lemmas.Surface.FlatCover.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.LocallyFinite

/-!
# Lines around a fixed cusp

A deck transformation that moves the quarters of a special point by an index `s` carries the
staircase of arcs of radius `r` through these quarters to itself, so this staircase, run through
`s` quarters in each period, is an equivariant line inside the star of radius `2 r`.

* `Surface.FlatCover.Fixes.exists_line`.
-/

open Complex Set Filter Topology

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}

/-- **The line around a fixed special point.** -/
theorem Fixes.exists_line {γ : G} {q : D.Special} (h : D.Fixes γ q) {r : ℝ} (hr : 0 < r)
    (hrD : r < D.radius) :
    ∃ L : ℝ → X, Continuous L ∧ (∀ t, L (t + 1) = γ • L t) ∧
      ∀ t, ∃ k z, z ∈ quarterDisc D.radius ∧ ‖z‖ = r ∧ L t = D.quarter q k z := by
  obtain ⟨s, hs⟩ := h
  set z : ℤ → ℝ → ℂ := fun k u => r * Complex.exp ((u - k : ℝ) * (Real.pi / 2 : ℝ) * I) with hz
  have hnorm : ∀ (k : ℤ) (u : ℝ), ‖z k u‖ = r := fun k u => by
    simp only [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp]
    simp
  have hmem : ∀ (k : ℤ) (u : ℝ), u ∈ Icc (k : ℝ) (k + 1) → z k u ∈ quarterDisc D.radius := fun k u hu => by
    have h0 : 0 ≤ (u - k) * (Real.pi / 2) := mul_nonneg (sub_nonneg.2 hu.1) (by positivity)
    have h1 : (u - k) * (Real.pi / 2) ≤ Real.pi / 2 :=
      (mul_le_mul_of_nonneg_right (by linarith [hu.2] : u - k ≤ 1) (by positivity)).trans_eq
        (one_mul _)
    refine ⟨?_, ?_, ?_, by rw [hnorm]; exact hrD⟩
    · simp only [hz, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact mul_nonneg hr.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩)
    · simp only [hz, ← Complex.ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))
    · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  have hquarter : ∀ k, ContinuousOn (D.quarter q k) (quarterDisc D.radius) := fun k w hw => by
    obtain ⟨e, -, σ, c, hsrc, hev⟩ := D.quarter_natural q k _ (mem_image_of_mem _ hw)
    have hI : (I : ℂ) ^ k ≠ 0 := zpow_ne_zero k I_ne_zero
    have htend : Tendsto (fun w => I ^ k * w) (𝓝[quarterDisc D.radius] w)
        (𝓝[(fun z => I ^ k * z) '' quarterDisc D.radius] (I ^ k * w)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const.mul continuous_id).continuousWithinAt.tendsto)
        (eventually_nhdsWithin_of_forall fun x hx => mem_image_of_mem _ hx)
    have heq := htend.eventually hev
    simp only [mul_div_cancel_left₀ _ hI] at hsrc heq
    have hc : ContinuousWithinAt (fun w => e.symm (((σ : ℤ) : ℂ) * (I ^ k * w) + c))
        (quarterDisc D.radius) w := by
      have hval := (heq.self_of_nhdsWithin hw).2
      refine ContinuousAt.continuousWithinAt (ContinuousAt.comp ?_ (by fun_prop))
      rw [← hval]
      exact e.continuousAt_symm (e.map_source hsrc)
    refine hc.congr_of_eventuallyEq (heq.mono fun x hx => ?_) ?_
    · simp only [← hx.2, e.left_inv hx.1]
    · obtain ⟨h1, h2⟩ := heq.self_of_nhdsWithin hw
      simp only [← h2, e.left_inv h1]
  set P : ℝ → X := fun u => D.quarter q ⌊u⌋ (z ⌊u⌋ u) with hP
  have hpiece : ∀ (k : ℤ) (u : ℝ), u ∈ Icc (k : ℝ) (k + 1) → P u = D.quarter q k (z k u) := fun k u hu => by
    rcases hu.2.lt_or_eq with hlt | heq
    · simp only [hP, Int.floor_eq_iff.2 (⟨hu.1, hlt⟩ : (k : ℝ) ≤ u ∧ u < k + 1)]
    · have hfl : ⌊u⌋ = k + 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      have e0 : z (k + 1) u = (r : ℂ) := by simp [hz, heq]
      have e1 : z k u = (r : ℂ) * I := by
        simp only [hz, heq, add_sub_cancel_left, Complex.ofReal_one, one_mul]
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
          Real.sin_pi_div_two]
        simp
      simp only [hP, hfl, e0, e1, D.quarter_glue q k r hr hrD]
  have hPc : Continuous P := by
    refine LocallyFinite.continuous (f := fun k : ℤ => Icc (k : ℝ) (k + 1)) ?_ ?_
      (fun k => isClosed_Icc) fun k => ?_
    · intro x
      refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
        (finite_Icc (⌊x⌋ - 3) (⌊x⌋ + 3)).subset ?_⟩
      rintro k ⟨u, ⟨h1, h2⟩, h3, h4⟩
      have hfl := Int.floor_le x
      have hfl' := Int.lt_floor_add_one x
      constructor
      · have : ((⌊x⌋ - 3 : ℤ) : ℝ) ≤ k := by push_cast; linarith
        exact_mod_cast this
      · have : (k : ℝ) ≤ ((⌊x⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    · exact eq_univ_of_forall fun u =>
        mem_iUnion.2 ⟨⌊u⌋, Int.floor_le u, (Int.lt_floor_add_one u).le⟩
    · exact ((hquarter k).comp (by fun_prop) (hmem k)).congr (hpiece k)
  refine ⟨fun t => P (s * t), hPc.comp (continuous_const.mul continuous_id), fun t => ?_,
    fun t => ⟨⌊(s : ℝ) * t⌋, _, hmem _ _ ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
      hnorm _ _, rfl⟩⟩
  have hfl : ⌊(s : ℝ) * (t + 1)⌋ = ⌊(s : ℝ) * t⌋ + s := by
    rw [mul_add, mul_one, Int.floor_add_intCast]
  have hzz : z (⌊(s : ℝ) * t⌋ + s) ((s : ℝ) * (t + 1)) = z ⌊(s : ℝ) * t⌋ ((s : ℝ) * t) := by
    simp only [hz]
    congr 4
    push_cast
    ring
  simp only [hP, hfl, hzz]
  exact (hs _ _ (hmem _ _ ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩)).symm

end Surface.FlatCover
