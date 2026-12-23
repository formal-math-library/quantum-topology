/-
The arms of a star under a small embedding: first exits from the unit disc and the arcs that
replace the arms.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.MarkedSurface.GeneralPosition.HalfCone
import Canon.MarkedSurface.CurveDiagram
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The arms of a star under a small embedding

Let `σ` be an embedding, close to the identity, of a set that contains the arms `[0, (3 / 2) u]`
of a star with unit directions `u`.  The image of each arm leaves the open unit disc for the
first time at a point `σ (t u)` close to `u`; this piece of the image, followed by the straight
segment from `σ (t u)` to `2 u`, is an arc from `σ 0` to `2 u` close to the arm `[0, 2 u]`, and
the arcs for different directions meet in `σ 0` only.

## Main definitions and results

* `MarkedSurface.VertexArcs.arm σ t u`: the arc `σ '' [0, t u] ∪ [σ (t u), 2 u]`.
* `MarkedSurface.VertexArcs.exists_exit`: the first exit of `σ '' [0, (3 / 2) u]` from the open
  unit disc.
* `MarkedSurface.VertexArcs.exists_arms`: the arcs for all directions of a star.
-/

open Set Metric

open scoped InnerProductSpace

noncomputable section

namespace MarkedSurface

namespace VertexArcs

open HalfCone (mem_segment_zero)

/-! ### Euclidean estimates -/

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two points at distance at least `1` from the origin are at least as far apart as the points
of the unit sphere in their directions. -/
theorem norm_sub_le_norm_smul_sub_smul {u u' : E} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) {s s' : ℝ}
    (hs : 1 ≤ s) (hs' : 1 ≤ s') : ‖u - u'‖ ≤ ‖s • u - s' • u'‖ := by
  have hc : ⟪u, u'⟫_ℝ ≤ 1 := by
    have := real_inner_le_norm u u'
    rwa [hu, hu', mul_one] at this
  have h1 : ‖u - u'‖ ^ 2 = 2 - 2 * ⟪u, u'⟫_ℝ := by
    rw [norm_sub_sq_real, hu, hu']
    ring
  have h2 : ‖s • u - s' • u'‖ ^ 2 = s ^ 2 - 2 * (s * s') * ⟪u, u'⟫_ℝ + s' ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, hu, hu', real_inner_smul_left,
      real_inner_smul_right, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    ring
  have h3 : ‖u - u'‖ ^ 2 ≤ ‖s • u - s' • u'‖ ^ 2 := by
    rw [h1, h2]
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (show 0 ≤ s * s' - 1 by nlinarith), sq_nonneg (s - s')]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h3

/-- The segment from a point `w` of the unit sphere to `2 u`, for a point `u` of the unit sphere
close to `w`, meets the closed unit ball in `w` only. -/
theorem one_le_norm_of_mem_segment {w u z : E} (hw : ‖w‖ = 1) (hu : ‖u‖ = 1)
    (hwu : ‖w - u‖ ≤ 1 / 2) (hz : z ∈ segment ℝ w ((2 : ℝ) • u)) :
    1 ≤ ‖z‖ ∧ (‖z‖ = 1 → z = w) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hc : 7 / 8 ≤ ⟪w, u⟫_ℝ := by
    have h1 : ‖w - u‖ ^ 2 = 2 - 2 * ⟪w, u⟫_ℝ := by
      rw [norm_sub_sq_real, hw, hu]
      ring
    have h2 : ‖w - u‖ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwu 2
    linarith
  have hsq : ‖a • w + b • (2 : ℝ) • u‖ ^ 2 = a ^ 2 + 4 * (a * b) * ⟪w, u⟫_ℝ + 4 * b ^ 2 := by
    rw [smul_smul, norm_add_sq_real, norm_smul, norm_smul, hw, hu, real_inner_smul_left,
      real_inner_smul_right, Real.norm_of_nonneg ha, Real.norm_of_nonneg (by positivity)]
    ring
  have hab' : 0 ≤ a * b := mul_nonneg ha hb
  refine ⟨?_, fun h => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    nlinarith [norm_nonneg (a • w + b • (2 : ℝ) • u)]
  · have hb0 : b = 0 := by
      rw [h, one_pow] at hsq
      by_contra hb0
      have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      nlinarith [mul_pos hbpos hbpos]
    subst hb0
    rw [add_zero] at hab
    rw [hab, one_smul, zero_smul, add_zero]

/-- The segment from a point `w` of the unit sphere to `2 u`, for a point `u` of the unit
sphere, lies in the open ball of radius `2` except for its end point `2 u`. -/
theorem norm_lt_two_or_eq_of_mem_segment {w u z : E} (hw : ‖w‖ = 1) (hu : ‖u‖ = 1)
    (hz : z ∈ segment ℝ w ((2 : ℝ) • u)) : ‖z‖ < 2 ∨ z = (2 : ℝ) • u := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rcases eq_or_lt_of_le ha with h | h
  · right
    subst h
    rw [zero_add] at hab
    rw [hab, zero_smul, zero_add, one_smul]
  · left
    calc ‖a • w + b • (2 : ℝ) • u‖ ≤ ‖a • w‖ + ‖b • (2 : ℝ) • u‖ := norm_add_le _ _
      _ = a + 2 * b := by
        rw [smul_smul, norm_smul, norm_smul, hw, hu, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg (by positivity)]
        ring
      _ < 2 := by linarith

/-- Each point of the segment from `w` to `2 u` is as close to a point `r u` of the ray of `u`
with `t ≤ r ≤ 2` as `w` is to `t u`. -/
theorem exists_norm_sub_smul_le {w u z : E} (hz : z ∈ segment ℝ w ((2 : ℝ) • u)) {t : ℝ}
    (ht : t ≤ 2) : ∃ r : ℝ, t ≤ r ∧ r ≤ 2 ∧ ‖z - r • u‖ ≤ ‖w - t • u‖ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have ha1 : a ≤ 1 := by linarith
  refine ⟨a * t + 2 * b, by nlinarith, by nlinarith, ?_⟩
  have h1 : a • w + b • (2 : ℝ) • u - (a * t + 2 * b) • u = a • (w - t • u) := by
    rw [smul_sub, add_smul, smul_smul, smul_smul, mul_comm b 2]
    abel
  rw [h1, norm_smul, Real.norm_of_nonneg ha]
  exact mul_le_of_le_one_left (norm_nonneg _) ha1

end Inner

/-! ### Segments from the origin -/

theorem mem_segment_zero_smul {t : ℝ} (ht : 0 ≤ t) {u z : ℂ} :
    z ∈ segment ℝ 0 (t • u) ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ s • u = z := by
  rw [mem_segment_zero]
  constructor
  · rintro ⟨s, hs0, hs1, rfl⟩
    exact ⟨s * t, mul_nonneg hs0 ht, mul_le_of_le_one_left ht hs1, (smul_smul s t u).symm⟩
  · rintro ⟨s, hs0, hst, rfl⟩
    rcases ht.eq_or_lt with rfl | ht'
    · obtain rfl : s = 0 := le_antisymm hst hs0
      exact ⟨0, le_rfl, zero_le_one, by simp⟩
    · exact ⟨s / t, div_nonneg hs0 ht, (div_le_one ht').2 hst, by
        rw [smul_smul, div_mul_cancel₀ _ ht'.ne']⟩

theorem segment_zero_smul_subset {t t' : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t') (u : ℂ) :
    segment ℝ 0 (t • u) ⊆ segment ℝ 0 (t' • u) := by
  intro z hz
  obtain ⟨s, hs0, hst, rfl⟩ := (mem_segment_zero_smul ht).1 hz
  exact (mem_segment_zero_smul (ht.trans htt')).2 ⟨s, hs0, hst.trans htt', rfl⟩

/-! ### The first exit -/

/-- **The first exit.**  If `σ` is continuous on the segment `[0, (3 / 2) u]`, `u` a point of the
unit circle, and moves no point of it by `ε ≤ 1 / 4`, the image of the segment leaves the open
unit disc for the first time at a parameter `t` with `|t - 1| ≤ ε`. -/
theorem exists_exit {σ : ℂ → ℂ} {u : ℂ} (hu : ‖u‖ = 1) {ε : ℝ} (hε : ε ≤ 1 / 4)
    (hc : ContinuousOn σ (segment ℝ 0 ((3 / 2 : ℝ) • u)))
    (hclose : ∀ z ∈ segment ℝ 0 ((3 / 2 : ℝ) • u), dist (σ z) z < ε) :
    ∃ t : ℝ, |t - 1| ≤ ε ∧ ‖σ (t • u)‖ = 1 ∧ ∀ s : ℝ, 0 ≤ s → s < t → ‖σ (s • u)‖ < 1 := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) (3 / 2), s • u ∈ segment ℝ 0 ((3 / 2 : ℝ) • u) := fun s hs =>
    (mem_segment_zero_smul (by norm_num)).2 ⟨s, hs.1, hs.2, rfl⟩
  have hφ : ContinuousOn (fun s : ℝ => ‖σ (s • u)‖) (Icc 0 (3 / 2)) :=
    (hc.comp (by fun_prop) hmem).norm
  have hbound : ∀ s ∈ Icc (0 : ℝ) (3 / 2), |‖σ (s • u)‖ - s| < ε := by
    intro s hs
    have h1 := abs_norm_sub_norm_le (σ (s • u)) (s • u)
    have h2 := hclose _ (hmem s hs)
    rw [dist_eq_norm] at h2
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hs.1] at h1
    exact lt_of_le_of_lt h1 h2
  have hε0 : 0 < ε := lt_of_le_of_lt (abs_nonneg _) (hbound 0 ⟨le_rfl, by norm_num⟩)
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = Icc (0 : ℝ) (3 / 2) ∩ (fun s : ℝ => ‖σ (s • u)‖) ⁻¹' Ici 1 :=
    ⟨_, rfl⟩
  have hSc : IsClosed S := by
    rw [hS]
    exact hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h1S : 1 + ε ∈ S := by
    have h1 : 1 + ε ∈ Icc (0 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
    rw [hS]
    refine ⟨h1, ?_⟩
    have := (abs_lt.1 (hbound _ h1)).1
    show 1 ≤ ‖σ ((1 + ε) • u)‖
    linarith
  have hbdd : BddBelow S := ⟨0, fun s hs => by rw [hS] at hs; exact hs.1.1⟩
  have htS := hSc.csInf_mem ⟨_, h1S⟩ hbdd
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = sInf S := ⟨_, rfl⟩
  rw [← ht] at htS
  have htS' : t ∈ Icc (0 : ℝ) (3 / 2) ∧ 1 ≤ ‖σ (t • u)‖ := by
    rw [hS] at htS
    exact htS
  have hle : t ≤ 1 + ε := by
    rw [ht]
    exact csInf_le hbdd h1S
  have hge : 1 - ε ≤ t := by
    have := (abs_lt.1 (hbound t htS'.1)).2
    linarith [htS'.2]
  have hlt : ∀ s : ℝ, 0 ≤ s → s < t → ‖σ (s • u)‖ < 1 := by
    intro s hs0 hst
    by_contra hcon
    rw [not_lt] at hcon
    have hsS : s ∈ S := by
      rw [hS]
      exact ⟨⟨hs0, hst.le.trans htS'.1.2⟩, hcon⟩
    have : t ≤ s := by
      rw [ht]
      exact csInf_le hbdd hsS
    linarith
  refine ⟨t, abs_le.2 ⟨by linarith, by linarith⟩, le_antisymm ?_ htS'.2, hlt⟩
  by_contra hcon
  rw [not_le] at hcon
  have h0 : ‖σ ((0 : ℝ) • u)‖ < 1 := by
    have := (abs_lt.1 (hbound 0 ⟨le_rfl, by norm_num⟩)).2
    linarith
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 (3 / 2) := Icc_subset_Icc le_rfl htS'.1.2
  obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc htS'.1.1 (hφ.mono hsub)
    (show (1 : ℝ) ∈ Icc ‖σ ((0 : ℝ) • u)‖ ‖σ (t • u)‖ from ⟨h0.le, hcon.le⟩)
  simp only at hs1
  rcases hs.2.eq_or_lt with rfl | hst
  · linarith
  · linarith [hlt s hs.1 hst]

/-! ### The arms -/

/-- The arm of the direction `u` with exit parameter `t`: the image under `σ` of the segment
from `0` to `t u`, followed by the straight segment from its end point to `2 u`. -/
def arm (σ : ℂ → ℂ) (t : ℝ) (u : ℂ) : Set ℂ :=
  σ '' segment ℝ 0 (t • u) ∪ segment ℝ (σ (t • u)) ((2 : ℝ) • u)

/-- The parameter `t` is the first exit of the image under `σ` of the ray of the unit vector `u`
from the open unit disc, and `|t - 1| ≤ ε`. -/
structure IsExit (σ : ℂ → ℂ) (ε : ℝ) (u : ℂ) (t : ℝ) : Prop where
  norm_eq : ‖u‖ = 1
  abs_sub_le : |t - 1| ≤ ε
  norm_apply : ‖σ (t • u)‖ = 1
  norm_lt : ∀ s : ℝ, 0 ≤ s → s < t → ‖σ (s • u)‖ < 1

section Arm

variable {σ : ℂ → ℂ} {D : Set ℂ} {ε : ℝ} {u : ℂ} {t : ℝ}

theorem IsExit.le (h : IsExit σ ε u t) (hε : ε ≤ 1 / 4) : 3 / 4 ≤ t ∧ t ≤ 5 / 4 :=
  ⟨by linarith [(abs_le.1 h.abs_sub_le).1], by linarith [(abs_le.1 h.abs_sub_le).2]⟩

theorem IsExit.segment_subset (h : IsExit σ ε u t) (hε : ε ≤ 1 / 4) :
    segment ℝ 0 (t • u) ⊆ segment ℝ 0 ((3 / 2 : ℝ) • u) :=
  segment_zero_smul_subset (by linarith [(h.le hε).1]) (by linarith [(h.le hε).2]) u

theorem IsExit.norm_le (h : IsExit σ ε u t) {z : ℂ} (hz : z ∈ σ '' segment ℝ 0 (t • u))
    (hε : ε ≤ 1 / 4) : ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → z = σ (t • u)) := by
  obtain ⟨_, hy, rfl⟩ := hz
  obtain ⟨s, hs0, hst, rfl⟩ := (mem_segment_zero_smul (by linarith [(h.le hε).1])).1 hy
  rcases hst.eq_or_lt with rfl | hst'
  · exact ⟨h.norm_apply.le, fun _ => rfl⟩
  · exact ⟨(h.norm_lt s hs0 hst').le, fun h1 => absurd h1 (h.norm_lt s hs0 hst').ne⟩

theorem IsExit.norm_sub_lt (h : IsExit σ ε u t) (hε : ε ≤ 1 / 4)
    (hD : segment ℝ 0 ((3 / 2 : ℝ) • u) ⊆ D) (hclose : ∀ z ∈ D, dist (σ z) z < ε) :
    ‖σ (t • u) - t • u‖ < ε ∧ ‖σ (t • u) - (1 : ℝ) • u‖ < 2 * ε := by
  have h1 : ‖σ (t • u) - t • u‖ < ε := by
    rw [← dist_eq_norm]
    exact hclose _ (hD (h.segment_subset hε (right_mem_segment ℝ 0 (t • u))))
  refine ⟨h1, ?_⟩
  have h2 : ‖t • u - (1 : ℝ) • u‖ ≤ ε := by
    rw [← sub_smul, norm_smul, h.norm_eq, mul_one, Real.norm_eq_abs]
    exact h.abs_sub_le
  calc ‖σ (t • u) - (1 : ℝ) • u‖ = ‖(σ (t • u) - t • u) + (t • u - (1 : ℝ) • u)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖σ (t • u) - t • u‖ + ‖t • u - (1 : ℝ) • u‖ := norm_add_le _ _
    _ < 2 * ε := by linarith

theorem IsExit.one_le_norm (h : IsExit σ ε u t) (hε : ε ≤ 1 / 4)
    (hD : segment ℝ 0 ((3 / 2 : ℝ) • u) ⊆ D) (hclose : ∀ z ∈ D, dist (σ z) z < ε) {z : ℂ}
    (hz : z ∈ segment ℝ (σ (t • u)) ((2 : ℝ) • u)) : 1 ≤ ‖z‖ ∧ (‖z‖ = 1 → z = σ (t • u)) := by
  have h1 := (h.norm_sub_lt hε hD hclose).2
  rw [one_smul] at h1
  exact one_le_norm_of_mem_segment h.norm_apply h.norm_eq (by linarith) hz

/-- The arm is an arc from `σ 0` to `2 u`. -/
theorem IsExit.isArc_arm (h : IsExit σ ε u t) (hε : ε ≤ 1 / 4) (hc : ContinuousOn σ D)
    (hinj : InjOn σ D) (hD : segment ℝ 0 ((3 / 2 : ℝ) • u) ⊆ D)
    (hclose : ∀ z ∈ D, dist (σ z) z < ε) : Jordan.IsArc (arm σ t u) (σ 0) ((2 : ℝ) • u) := by
  have hsub : segment ℝ 0 (t • u) ⊆ D := (h.segment_subset hε).trans hD
  have hu0 : u ≠ 0 := by
    rintro rfl
    simpa using h.norm_eq
  have ht0 : t • u ≠ 0 := smul_ne_zero (by linarith [(h.le hε).1]) hu0
  have h1 : Jordan.IsArc (σ '' segment ℝ 0 (t • u)) (σ 0) (σ (t • u)) :=
    (Jordan.isArc_segment (Ne.symm ht0)).image (hc.mono hsub) (hinj.mono hsub)
  have hne : σ (t • u) ≠ (2 : ℝ) • u := by
    intro heq
    have := h.norm_apply
    rw [heq, norm_smul, h.norm_eq] at this
    norm_num at this
  refine h1.union (Jordan.isArc_segment hne) ?_
  ext z
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨hz1, hz2⟩
    have h2 := (h.one_le_norm hε hD hclose hz2).1
    exact (h.norm_le hz1 hε).2 (le_antisymm (h.norm_le hz1 hε).1 h2)
  · rintro rfl
    exact ⟨mem_image_of_mem σ (right_mem_segment ℝ 0 (t • u)), left_mem_segment ℝ _ _⟩

/-- The arm lies in the open disc of radius `2` except for its end point. -/
theorem IsExit.arm_subset (h : IsExit σ ε u t) (hε : ε ≤ 1 / 4) :
    arm σ t u ⊆ ball 0 2 ∪ {(2 : ℝ) • u} := by
  rintro z (hz | hz)
  · exact Or.inl (mem_ball_zero_iff.2 (lt_of_le_of_lt (h.norm_le hz hε).1 (by norm_num)))
  · rcases norm_lt_two_or_eq_of_mem_segment h.norm_apply h.norm_eq hz with h1 | h1
    · exact Or.inl (mem_ball_zero_iff.2 h1)
    · exact Or.inr h1

/-- The arm begins with the image of the segment from `0` to `u / 2`. -/
theorem IsExit.image_subset_arm (h : IsExit σ ε u t) (hε : ε ≤ 1 / 4) :
    σ '' segment ℝ 0 ((1 / 2 : ℝ) • u) ⊆ arm σ t u :=
  (image_mono (segment_zero_smul_subset (by norm_num) (by linarith [(h.le hε).1]) u)).trans
    subset_union_left

/-- The arm lies in the `δ`-neighbourhood of the segment from `0` to `2 u`, if `ε ≤ δ`. -/
theorem IsExit.arm_subset_thickening (h : IsExit σ ε u t) (hε : ε ≤ 1 / 4)
    (hD : segment ℝ 0 ((3 / 2 : ℝ) • u) ⊆ D) (hclose : ∀ z ∈ D, dist (σ z) z < ε) {δ : ℝ}
    (hδ : ε ≤ δ) : arm σ t u ⊆ thickening δ (segment ℝ 0 ((2 : ℝ) • u)) := by
  have ht := h.le hε
  rintro z (⟨y, hy, rfl⟩ | hz)
  · refine mem_thickening_iff.2 ⟨y, ?_, lt_of_lt_of_le (hclose y (hD (h.segment_subset hε hy))) hδ⟩
    exact segment_zero_smul_subset (by linarith) (by linarith) u hy
  · obtain ⟨r, hr1, hr2, hr⟩ := exists_norm_sub_smul_le hz (t := t) (by linarith)
    refine mem_thickening_iff.2 ⟨r • u, ?_, ?_⟩
    · exact (mem_segment_zero_smul (by norm_num)).2 ⟨r, by linarith, hr2, rfl⟩
    · rw [dist_eq_norm]
      exact lt_of_le_of_lt hr (lt_of_lt_of_le (h.norm_sub_lt hε hD hclose).1 hδ)

/-- The arms of two different directions meet in `σ 0` only, if `4 ε` is at most the distance of
the directions. -/
theorem IsExit.arm_inter_arm (h : IsExit σ ε u t) {u' : ℂ} {t' : ℝ} (h' : IsExit σ ε u' t')
    (hε : ε ≤ 1 / 4) (hinj : InjOn σ D) (hD : segment ℝ 0 ((3 / 2 : ℝ) • u) ⊆ D)
    (hD' : segment ℝ 0 ((3 / 2 : ℝ) • u') ⊆ D) (hclose : ∀ z ∈ D, dist (σ z) z < ε)
    (huu' : 4 * ε ≤ ‖u - u'‖) (hne : u ≠ u') : arm σ t u ∩ arm σ t' u' = {σ 0} := by
  have ht := h.le hε
  have ht' := h'.le hε
  -- two points of the rays with the same image
  have key : ∀ s s' : ℝ, 0 ≤ s → s ≤ t → 0 ≤ s' → s' ≤ t' → σ (s • u) = σ (s' • u') →
      s = 0 := by
    intro s s' hs0 hst hs0' hst' heq
    have h1 : s • u = s' • u' := hinj
      (hD ((mem_segment_zero_smul (by norm_num)).2 ⟨s, hs0, by linarith, rfl⟩))
      (hD' ((mem_segment_zero_smul (by norm_num)).2 ⟨s', hs0', by linarith, rfl⟩)) heq
    have h2 : s = s' := by
      have := congrArg norm h1
      rwa [norm_smul, norm_smul, h.norm_eq, h'.norm_eq, mul_one, mul_one,
        Real.norm_of_nonneg hs0, Real.norm_of_nonneg hs0'] at this
    by_contra hs
    rw [← h2] at h1
    exact hne (smul_right_injective ℂ hs h1)
  have hexit : σ (t • u) ≠ σ (t' • u') := fun heq => by
    have := key t t' (by linarith) le_rfl (by linarith) le_rfl heq
    linarith
  refine Subset.antisymm ?_ (singleton_subset_iff.2
    ⟨Or.inl ⟨0, left_mem_segment ℝ 0 _, rfl⟩, Or.inl ⟨0, left_mem_segment ℝ 0 _, rfl⟩⟩)
  rintro z ⟨hz | hz, hz' | hz'⟩
  · obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨y', hy', heq⟩ := hz'
    obtain ⟨s, hs0, hst, rfl⟩ := (mem_segment_zero_smul (by linarith)).1 hy
    obtain ⟨s', hs0', hst', rfl⟩ := (mem_segment_zero_smul (by linarith)).1 hy'
    rw [key s s' hs0 hst hs0' hst' heq.symm, zero_smul]
    rfl
  · exfalso
    have h1 := h.norm_le hz hε
    have h2 := h'.one_le_norm hε hD' hclose hz'
    have h3 : ‖z‖ = 1 := le_antisymm h1.1 h2.1
    exact hexit ((h1.2 h3).symm.trans (h2.2 h3))
  · exfalso
    have h1 := h'.norm_le hz' hε
    have h2 := h.one_le_norm hε hD hclose hz
    have h3 : ‖z‖ = 1 := le_antisymm h1.1 h2.1
    exact hexit ((h2.2 h3).symm.trans (h1.2 h3))
  · exfalso
    obtain ⟨r, hr1, -, hr⟩ := exists_norm_sub_smul_le hz (t := 1) (by norm_num)
    obtain ⟨r', hr1', -, hr'⟩ := exists_norm_sub_smul_le hz' (t := 1) (by norm_num)
    have h1 := (h.norm_sub_lt hε hD hclose).2
    have h2 := (h'.norm_sub_lt hε hD' hclose).2
    have h3 : ‖r • u - r' • u'‖ ≤ ‖z - r • u‖ + ‖z - r' • u'‖ := by
      have : r • u - r' • u' = (z - r' • u') - (z - r • u) := by abel
      rw [this, add_comm]
      exact norm_sub_le _ _
    have h4 := norm_sub_le_norm_smul_sub_smul h.norm_eq h'.norm_eq hr1 hr1'
    linarith

/-- A point of the arm in the open unit disc lies on the image of the ray. -/
theorem IsExit.mem_image_of_norm_lt (h : IsExit σ ε u t) (hε : ε ≤ 1 / 4)
    (hD : segment ℝ 0 ((3 / 2 : ℝ) • u) ⊆ D) (hclose : ∀ z ∈ D, dist (σ z) z < ε) {z : ℂ}
    (hz : z ∈ arm σ t u) (hz1 : ‖z‖ < 1) : z ∈ σ '' segment ℝ 0 (t • u) := by
  rcases hz with hz | hz
  · exact hz
  · exact absurd (h.one_le_norm hε hD hclose hz).1 (not_le.2 hz1)

end Arm

/-! ### All arms of a star -/

/-- A positive lower bound for the distances between the different members of a finite set. -/
theorem exists_pos_forall_le_norm_sub (dirs : Finset ℂ) :
    ∃ m : ℝ, 0 < m ∧ ∀ u ∈ dirs, ∀ u' ∈ dirs, u ≠ u' → m ≤ ‖u - u'‖ := by
  have key : ∀ P : Finset (ℂ × ℂ), (∀ p ∈ P, p.1 ≠ p.2) →
      ∃ m : ℝ, 0 < m ∧ ∀ p ∈ P, m ≤ ‖p.1 - p.2‖ := by
    intro P
    induction P using Finset.induction_on with
    | empty => exact fun _ => ⟨1, one_pos, by simp⟩
    | insert a s ha ih =>
      intro hP
      obtain ⟨m, hm, hms⟩ := ih fun p hp => hP p (Finset.mem_insert_of_mem hp)
      have ha' : 0 < ‖a.1 - a.2‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 (hP a (Finset.mem_insert_self a s)))
      refine ⟨min m ‖a.1 - a.2‖, lt_min hm ha', fun p hp => ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hms p hp)
  obtain ⟨m, hm, hmP⟩ := key dirs.offDiag fun p hp => (Finset.mem_offDiag.1 hp).2.2
  exact ⟨m, hm, fun u hu u' hu' hne => hmP (u, u') (Finset.mem_offDiag.2 ⟨hu, hu', hne⟩)⟩

/-- **The arms of a star under a small embedding.**  For a star with unit directions `dirs` and
`δ > 0` there is `ε > 0` such that for every map `σ`, continuous and injective on a set that
contains the segments `[0, (3 / 2) u]` and moving no point of it by `ε`, the images of the rays
have first exits from the open unit disc whose arms are arcs from `σ 0` to the points `2 u`,
inside the open disc of radius `2` except for their end points, meeting one another in `σ 0`
only, beginning with the images of the segments `[0, u / 2]`, and in the `δ`-neighbourhoods of
the segments `[0, 2 u]`. -/
theorem exists_arms {dirs : Finset ℂ} (hd : ∀ u ∈ dirs, ‖u‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ (σ : ℂ → ℂ) (D : Set ℂ), ContinuousOn σ D → InjOn σ D →
      (∀ u ∈ dirs, segment ℝ 0 ((3 / 2 : ℝ) • u) ⊆ D) → (∀ z ∈ D, dist (σ z) z < ε) →
      ∃ t : ℂ → ℝ, ∀ u ∈ dirs, IsExit σ ε u (t u) ∧
        Jordan.IsArc (arm σ (t u) u) (σ 0) ((2 : ℝ) • u) ∧
        arm σ (t u) u ⊆ ball 0 2 ∪ {(2 : ℝ) • u} ∧
        (∀ u' ∈ dirs, u ≠ u' → arm σ (t u) u ∩ arm σ (t u') u' = {σ 0}) ∧
        σ '' segment ℝ 0 ((1 / 2 : ℝ) • u) ⊆ arm σ (t u) u ∧
        arm σ (t u) u ⊆ thickening δ (segment ℝ 0 ((2 : ℝ) • u)) := by
  obtain ⟨m, hm, hmd⟩ := exists_pos_forall_le_norm_sub dirs
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (min (1 / 4) δ) (m / 4) := ⟨_, rfl⟩
  have hε : ε ≤ 1 / 4 := hεdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hεδ : ε ≤ δ := hεdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hεm : 4 * ε ≤ m := by
    have : ε ≤ m / 4 := hεdef ▸ min_le_right _ _
    linarith
  have hε0 : 0 < ε := hεdef ▸ lt_min (lt_min (by norm_num) hδ) (by linarith)
  refine ⟨ε, hε0, hε, fun σ D hc hinj hD hclose => ?_⟩
  have key : ∀ u ∈ dirs, ∃ t : ℝ, IsExit σ ε u t := fun u hu => by
    obtain ⟨t, h1, h2, h3⟩ := exists_exit (hd u hu) hε (hc.mono (hD u hu))
      fun z hz => hclose z (hD u hu hz)
    exact ⟨t, ⟨hd u hu, h1, h2, h3⟩⟩
  choose! t ht using key
  exact ⟨t, fun u hu => ⟨ht u hu, (ht u hu).isArc_arm hε hc hinj (hD u hu) hclose,
    (ht u hu).arm_subset hε, fun u' hu' hne => (ht u hu).arm_inter_arm (ht u' hu') hε hinj
      (hD u hu) (hD u' hu') hclose (hεm.trans (hmd u hu u' hu' hne)) hne,
    (ht u hu).image_subset_arm hε, (ht u hu).arm_subset_thickening hε (hD u hu) hclose hεδ⟩⟩

/-- If a homeomorphism of the plane fixes the points off the open disc of radius `2` and carries
the arms `[0, 2 u]` of a star onto the arms of a small embedding `σ`, the image of the star meets
the image under `σ` of the disc of radius `1 / 2` only in the image under `σ` of the star. -/
theorem image_star_inter_subset {dirs : Finset ℂ} {σ : ℂ → ℂ} {D : Set ℂ} {ε : ℝ}
    (hε : ε ≤ 1 / 4) (hD : ∀ u ∈ dirs, segment ℝ 0 ((3 / 2 : ℝ) • u) ⊆ D)
    (hclose : ∀ z ∈ D, dist (σ z) z < ε) {t : ℂ → ℝ} (ht : ∀ u ∈ dirs, IsExit σ ε u (t u))
    {g : ℂ ≃ₜ ℂ} (hg2 : ∀ z : ℂ, 2 ≤ ‖z‖ → g z = z)
    (hga : ∀ u ∈ dirs, g '' segment ℝ 0 ((2 : ℝ) • u) = arm σ (t u) u) {B : Set ℂ}
    (hB : B ⊆ closedBall 0 (1 / 2) ∩ D) : g '' star dirs ∩ σ '' B ⊆ σ '' star dirs := by
  rintro z ⟨⟨x, ⟨u, hu, s, hs0, rfl⟩, rfl⟩, ⟨y, hy, hyz⟩⟩
  have hz1 : ‖g ((s : ℂ) * u)‖ < 1 := by
    have h1 : ‖y‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 (hB hy).1
    have h2 := hclose y (hB hy).2
    rw [dist_eq_norm] at h2
    have h3 : ‖σ y‖ ≤ ‖σ y - y‖ + ‖y‖ := by
      simpa using norm_add_le (σ y - y) y
    rw [← hyz]
    linarith
  have hsu : (s : ℂ) * u = s • u := (Complex.real_smul).symm
  rw [hsu] at hz1 ⊢
  rcases le_or_gt s 2 with hs2 | hs2
  · have h1 : g (s • u) ∈ arm σ (t u) u := by
      rw [← hga u hu]
      exact mem_image_of_mem g ((mem_segment_zero_smul (by norm_num)).2 ⟨s, hs0, hs2, rfl⟩)
    obtain ⟨x, hx, hxz⟩ := (ht u hu).mem_image_of_norm_lt hε (hD u hu) hclose h1 hz1
    refine ⟨x, ?_, hxz⟩
    obtain ⟨r, hr0, -, rfl⟩ := (mem_segment_zero_smul
      (by linarith [((ht u hu).le hε).1])).1 hx
    exact ⟨u, hu, r, hr0, Complex.real_smul⟩
  · exfalso
    have h1 : ‖s • u‖ = s := by
      rw [norm_smul, (ht u hu).norm_eq, mul_one, Real.norm_of_nonneg hs0]
    rw [hg2 _ (by rw [h1]; exact hs2.le), h1] at hz1
    linarith

/-! ### Rescaling -/

/-- The conjugate of a homeomorphism of the plane by the multiplication by `2`. -/
def conjTwo (H : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ :=
  ((Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).symm.trans H).trans
    (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero)

theorem conjTwo_apply (H : ℂ ≃ₜ ℂ) (z : ℂ) : conjTwo H z = (2 : ℝ) • H ((2 : ℝ)⁻¹ • z) :=
  rfl

theorem conjTwo_of_apply_eq {H : ℂ ≃ₜ ℂ} {z : ℂ} (h : H ((2 : ℝ)⁻¹ • z) = (2 : ℝ)⁻¹ • z) :
    conjTwo H z = z := by
  rw [conjTwo_apply, h, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]

theorem image_inv_two_smul_segment (u : ℂ) :
    (fun z : ℂ => (2 : ℝ)⁻¹ • z) '' segment ℝ 0 ((2 : ℝ) • u) = segment ℝ 0 u := by
  have key : ∀ s : ℝ, (2 : ℝ)⁻¹ • s • (2 : ℝ) • u = s • u := fun s => by
    rw [smul_smul, smul_smul, show (2 : ℝ)⁻¹ * s * 2 = s by ring]
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_zero.1 hy
    exact mem_segment_zero.2 ⟨s, hs0, hs1, (key s).symm⟩
  · intro hz
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_zero.1 hz
    exact ⟨s • (2 : ℝ) • u, mem_segment_zero.2 ⟨s, hs0, hs1, rfl⟩, key s⟩

/-- If `H` carries the segment from `0` to `u` onto the half of a set `A`, its conjugate by the
multiplication by `2` carries the segment from `0` to `2 u` onto `A`. -/
theorem conjTwo_image_segment {H : ℂ ≃ₜ ℂ} {u : ℂ} {A : Set ℂ}
    (h : H '' segment ℝ 0 u = (fun z : ℂ => (2 : ℝ)⁻¹ • z) '' A) :
    conjTwo H '' segment ℝ 0 ((2 : ℝ) • u) = A := by
  have h1 : (conjTwo H : ℂ → ℂ) = (fun z : ℂ => (2 : ℝ) • z) ∘ H ∘ fun z : ℂ => (2 : ℝ)⁻¹ • z :=
    rfl
  rw [h1, image_comp, image_comp, image_inv_two_smul_segment, h, image_image]
  have h2 : ∀ z : ℂ, (2 : ℝ) • (2 : ℝ)⁻¹ • z = z := fun z => by
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  simp only [h2, image_id']

/-- The half of an arc is an arc. -/
theorem isArc_image_inv_two_smul {A : Set ℂ} {p q : ℂ} (h : Jordan.IsArc A p q) :
    Jordan.IsArc ((fun z : ℂ => (2 : ℝ)⁻¹ • z) '' A) ((2 : ℝ)⁻¹ • p) ((2 : ℝ)⁻¹ • q) :=
  h.image (by fun_prop) (smul_right_injective ℂ (inv_ne_zero two_ne_zero)).injOn

end VertexArcs

end MarkedSurface
