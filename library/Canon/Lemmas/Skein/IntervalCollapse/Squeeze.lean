/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Surface.HalfSpaceIsotopy
import Canon.Lemmas.SurfaceDiagram.PlaneChart
import Canon.Skein.Stated

/-!
# Squeezing a segment of the boundary of the half-plane to its midpoint

For `0 < δ` and a parameter `τ` the map `Skein.IntervalCollapse.segmentSqueeze δ τ` of the plane keeps the first
coordinate and multiplies the distance `u = x₁ + 1/2` from the midpoint of the segment
`K = {0} × [-1, 0]` by a factor `1 - τ (1 - κ) (1 - λ)`, where `κ` vanishes for `x₀ ≤ 0` and is
`1` for `δ ≤ x₀`, and `λ` vanishes for `|u| ≤ 1/2` and is `1` for `1/4 + δ ≤ u²`.  At `τ = 0` it
is the identity.  For `τ` in `[0, 1]` it is the identity outside a small box around `K`, it is
injective with positive Jacobian determinant off `K`, and at `τ = 1` it maps the complement of
`K` in the half-plane onto the complement of the midpoint, and `K` to the midpoint.

## Main definitions and results

* `Skein.IntervalCollapse.segmentSqueeze δ τ`, `Skein.IntervalCollapse.halfSegmentSqueeze δ τ`: the map of the plane and of the
  half-plane.
* `Skein.IntervalCollapse.injOn_halfSegmentSqueeze`, `Skein.IntervalCollapse.exists_halfSegmentSqueeze_eq`: the complement of the
  segment goes injectively, at `τ = 1` onto the complement of the midpoint.
* `Skein.IntervalCollapse.preservesAt_halfSegmentSqueeze`: it preserves orientation off the segment.
-/

open scoped Manifold ContDiff Topology
open Set Function Real

noncomputable section

namespace Skein.IntervalCollapse

/-- The distance of a point of the plane from the midpoint of the segment `{0} × [-1, 0]`, along
the boundary line, with sign. -/
def segmentCoord (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1 + 1 / 2

/-- The factor of the squeeze. -/
def squeezeFactor (δ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - τ * ((1 - smoothTransition (x 0 / δ)) *
    (1 - smoothTransition ((segmentCoord x ^ 2 - 1 / 4) / δ)))

/-- The squeeze of the segment `{0} × [-1, 0]` of the plane to its midpoint, at the parameter
`τ`. -/
def segmentSqueeze (δ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0, squeezeFactor δ τ x * segmentCoord x - 1 / 2]

/-- The squeeze as a map of the half-plane. -/
def halfSegmentSqueeze (δ τ : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨segmentSqueeze δ τ x.1, by
    have : (segmentSqueeze δ τ x.1) 0 = x.1 0 := by simp [segmentSqueeze]
    exact this.symm ▸ x.2⟩

/-- The segment `{0} × [-1, 0]` of the boundary line of the half-plane. -/
def boundarySegment : Set (EuclideanHalfSpace 2) :=
  {x | x.1 0 = 0 ∧ segmentCoord x.1 ^ 2 ≤ 1 / 4}

/-- The midpoint `(0, -1/2)` of the segment. -/
def segmentMidpoint : EuclideanHalfSpace 2 := ⟨!₂[0, -(1 / 2)], by simp⟩

/-- The open box around the segment in which the squeeze takes place. -/
def squeezeBox (δ : ℝ) : Set (EuclideanHalfSpace 2) :=
  {x | x.1 0 < 2 * δ ∧ segmentCoord x.1 ^ 2 < 1 / 4 + 2 * δ}

/-- The closed box outside which the squeeze is the identity. -/
def squeezeSupport (δ : ℝ) : Set (EuclideanHalfSpace 2) :=
  {x | x.1 0 ≤ δ ∧ segmentCoord x.1 ^ 2 ≤ 1 / 4 + δ}

variable {δ τ : ℝ}

@[simp] theorem segmentSqueeze_zero_coord (x : EuclideanSpace ℝ (Fin 2)) :
    segmentSqueeze δ τ x 0 = x 0 := by simp [segmentSqueeze]

@[simp] theorem segmentCoord_segmentSqueeze (x : EuclideanSpace ℝ (Fin 2)) :
    segmentCoord (segmentSqueeze δ τ x) = squeezeFactor δ τ x * segmentCoord x := by
  simp [segmentCoord, segmentSqueeze]

theorem halfSegmentSqueeze_val (x : EuclideanHalfSpace 2) :
    (halfSegmentSqueeze δ τ x).1 = segmentSqueeze δ τ x.1 := rfl

/-- Two points of the half-plane with the same coordinates are equal. -/
theorem halfPlane_eq_of_coord {x y : EuclideanHalfSpace 2} (h0 : x.1 0 = y.1 0)
    (h1 : segmentCoord x.1 = segmentCoord y.1) : x = y := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact h0
  · simpa [segmentCoord] using h1

/-- Without squeezing nothing moves. -/
theorem halfSegmentSqueeze_zero (x : EuclideanHalfSpace 2) : halfSegmentSqueeze δ 0 x = x :=
  halfPlane_eq_of_coord (by simp [halfSegmentSqueeze_val])
    (by simp [halfSegmentSqueeze_val, squeezeFactor])

theorem segmentMidpoint_mem : segmentMidpoint ∈ boundarySegment := by
  simp [boundarySegment, segmentMidpoint, segmentCoord]

theorem continuous_coord (i : Fin 2) : Continuous fun x : EuclideanHalfSpace 2 => x.1 i :=
  (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)

theorem continuous_segmentCoord :
    Continuous fun x : EuclideanHalfSpace 2 => segmentCoord x.1 :=
  (continuous_coord 1).add continuous_const

theorem isOpen_squeezeBox : IsOpen (squeezeBox δ) := by
  exact IsOpen.inter (isOpen_lt (continuous_coord 0) continuous_const)
    (isOpen_lt (continuous_segmentCoord.pow 2) continuous_const)

theorem squeezeSupport_subset_squeezeBox (hδ : 0 < δ) : squeezeSupport δ ⊆ squeezeBox δ :=
  fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem boundarySegment_subset_squeezeSupport (hδ : 0 < δ) :
    boundarySegment ⊆ squeezeSupport δ :=
  fun _ hx => ⟨hx.1.le.trans hδ.le, by linarith [hx.2]⟩

/-- Every point of the box outside which the squeeze is the identity has coordinates bounded by
`δ` and `1/2 + δ`. -/
theorem abs_segmentCoord_le (hδ : 0 < δ) {x : EuclideanHalfSpace 2}
    (hx : x ∈ squeezeSupport δ) : |segmentCoord x.1| ≤ 1 / 2 + δ :=
  abs_le_of_sq_le_sq (by nlinarith [hx.2, sq_nonneg δ]) (by linarith)

theorem isCompact_squeezeSupport (hδ : 0 < δ) : IsCompact (squeezeSupport δ) := by
  have hc : IsClosed (squeezeSupport δ) := by
    exact IsClosed.inter (isClosed_le (continuous_coord 0) continuous_const)
      (isClosed_le (continuous_segmentCoord.pow 2) continuous_const)
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * δ + 2)).of_isClosed_subset ?_ ?_
  · exact (IsClosed.isClosedEmbedding_subtypeVal
      (isClosed_le continuous_const
        ((continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)))).isClosedMap _ hc
  · rintro _ ⟨x, hx, rfl⟩
    have h0 : |x.1 0| ≤ δ := by rw [abs_of_nonneg x.2]; exact hx.1
    have h1 : |x.1 1| ≤ 1 + δ := by
      have := abs_le.1 (abs_segmentCoord_le hδ hx)
      simp only [segmentCoord] at this
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (x.1 0), abs_nonneg (x.1 1)]

/-! ### The factor -/

theorem squeezeFactor_le_one (hτ : τ ∈ Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    squeezeFactor δ τ x ≤ 1 := by
  have h : 0 ≤ τ * ((1 - smoothTransition (x 0 / δ)) *
      (1 - smoothTransition ((segmentCoord x ^ 2 - 1 / 4) / δ))) :=
    mul_nonneg hτ.1 (mul_nonneg (sub_nonneg.2 (smoothTransition.le_one _))
      (sub_nonneg.2 (smoothTransition.le_one _)))
  unfold squeezeFactor
  linarith

theorem squeezeFactor_nonneg (hτ : τ ∈ Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ squeezeFactor δ τ x :=
  sub_nonneg.2 (mul_le_one₀ hτ.2
    (mul_nonneg (sub_nonneg.2 (smoothTransition.le_one _))
      (sub_nonneg.2 (smoothTransition.le_one _)))
    (mul_le_one₀ (sub_le_self _ (smoothTransition.nonneg _))
      (sub_nonneg.2 (smoothTransition.le_one _)) (sub_le_self _ (smoothTransition.nonneg _))))

/-- Off the segment the factor is positive. -/
theorem squeezeFactor_pos (hδ : 0 < δ) (hτ : τ ∈ Icc (0 : ℝ) 1) {x : EuclideanHalfSpace 2}
    (hx : τ < 1 ∨ x ∉ boundarySegment) : 0 < squeezeFactor δ τ x.1 := by
  have hκ := smoothTransition.le_one (x.1 0 / δ)
  have hκ' := smoothTransition.nonneg (x.1 0 / δ)
  have hl := smoothTransition.le_one ((segmentCoord x.1 ^ 2 - 1 / 4) / δ)
  have hl' := smoothTransition.nonneg ((segmentCoord x.1 ^ 2 - 1 / 4) / δ)
  refine sub_pos.2 ?_
  rcases hx with h | h
  · exact (mul_le_of_le_one_right hτ.1 (mul_le_one₀ (by linarith) (by linarith)
      (by linarith))).trans_lt h
  · refine (mul_le_of_le_one_left (mul_nonneg (by linarith) (by linarith)) hτ.2).trans_lt ?_
    rcases lt_or_eq_of_le x.2 with h0 | h0
    · have := smoothTransition.pos_of_pos (div_pos h0 hδ)
      exact (mul_le_of_le_one_right (by linarith) (by linarith)).trans_lt (by linarith)
    · have h1 : 1 / 4 < segmentCoord x.1 ^ 2 := lt_of_not_ge fun h1 => h ⟨h0.symm, h1⟩
      have := smoothTransition.pos_of_pos (div_pos (sub_pos.2 h1) hδ)
      exact (mul_le_of_le_one_left (by linarith) (by linarith)).trans_lt (by linarith)

/-- Outside the closed box the factor is `1`. -/
theorem squeezeFactor_eq_one (hδ : 0 < δ) {x : EuclideanHalfSpace 2}
    (hx : x ∉ squeezeSupport δ) : squeezeFactor δ τ x.1 = 1 := by
  rw [squeezeSupport, mem_ofPred_eq, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · rw [squeezeFactor, smoothTransition.one_of_one_le ((one_le_div hδ).2 h.le)]
    simp
  · rw [squeezeFactor, smoothTransition.one_of_one_le
      (x := (segmentCoord x.1 ^ 2 - 1 / 4) / δ) ((one_le_div hδ).2 (by linarith))]
    simp

/-- On the segment the factor is `1 - τ`. -/
theorem squeezeFactor_of_mem (hδ : 0 < δ) {x : EuclideanHalfSpace 2} (hx : x ∈ boundarySegment) :
    squeezeFactor δ τ x.1 = 1 - τ := by
  rw [squeezeFactor, hx.1, zero_div, smoothTransition.zero,
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hδ.le)]
  ring

/-! ### The set maps -/

theorem halfSegmentSqueeze_of_notMem (hδ : 0 < δ) {x : EuclideanHalfSpace 2}
    (hx : x ∉ squeezeSupport δ) : halfSegmentSqueeze δ τ x = x :=
  halfPlane_eq_of_coord (by simp [halfSegmentSqueeze_val])
    (by simp [halfSegmentSqueeze_val, squeezeFactor_eq_one hδ hx])

theorem sq_segmentCoord_halfSegmentSqueeze_le (hτ : τ ∈ Icc (0 : ℝ) 1)
    (x : EuclideanHalfSpace 2) :
    segmentCoord (halfSegmentSqueeze δ τ x).1 ^ 2 ≤ segmentCoord x.1 ^ 2 := by
  rw [halfSegmentSqueeze_val, segmentCoord_segmentSqueeze, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (squeezeFactor_nonneg hτ _) (squeezeFactor_le_one hτ _))

theorem mapsTo_halfSegmentSqueeze_squeezeBox (hτ : τ ∈ Icc (0 : ℝ) 1) :
    MapsTo (halfSegmentSqueeze δ τ) (squeezeBox δ) (squeezeBox δ) := fun x hx =>
  ⟨by rw [halfSegmentSqueeze_val, segmentSqueeze_zero_coord]; exact hx.1,
    (sq_segmentCoord_halfSegmentSqueeze_le hτ x).trans_lt hx.2⟩

theorem mapsTo_halfSegmentSqueeze_segment (hτ : τ ∈ Icc (0 : ℝ) 1) :
    MapsTo (halfSegmentSqueeze δ τ) boundarySegment boundarySegment := fun x hx =>
  ⟨by rw [halfSegmentSqueeze_val, segmentSqueeze_zero_coord]; exact hx.1,
    (sq_segmentCoord_halfSegmentSqueeze_le hτ x).trans hx.2⟩

/-- At `τ = 1` the segment goes to its midpoint. -/
theorem halfSegmentSqueeze_one_of_mem (hδ : 0 < δ) {x : EuclideanHalfSpace 2}
    (hx : x ∈ boundarySegment) : halfSegmentSqueeze δ 1 x = segmentMidpoint :=
  halfPlane_eq_of_coord (by simp [halfSegmentSqueeze_val, segmentMidpoint, hx.1])
    (by rw [halfSegmentSqueeze_val, segmentCoord_segmentSqueeze, squeezeFactor_of_mem hδ hx]
        simp [segmentMidpoint, segmentCoord])

theorem squeezeFactor_mono (hδ : 0 < δ) (hτ : τ ∈ Icc (0 : ℝ) 1)
    {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0)
    (h1 : segmentCoord x ^ 2 ≤ segmentCoord y ^ 2) :
    squeezeFactor δ τ x ≤ squeezeFactor δ τ y := by
  have hmono := smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h1 (1 / 4)) hδ.le)
  unfold squeezeFactor
  rw [h0]
  have hk : 0 ≤ 1 - smoothTransition (y 0 / δ) := sub_nonneg.2 (smoothTransition.le_one _)
  gcongr
  exact hτ.1

/-- Off the segment the squeeze is injective. -/
theorem injOn_halfSegmentSqueeze (hδ : 0 < δ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    InjOn (halfSegmentSqueeze δ τ) {x | τ < 1 ∨ x ∉ boundarySegment} := by
  have key : ∀ x y : EuclideanHalfSpace 2, (τ < 1 ∨ x ∉ boundarySegment) → x.1 0 = y.1 0 →
      |segmentCoord x.1| < |segmentCoord y.1| →
      |squeezeFactor δ τ x.1 * segmentCoord x.1| <
        |squeezeFactor δ τ y.1 * segmentCoord y.1| := fun x y hx h0 h1 => by
    rw [abs_mul, abs_mul, abs_of_nonneg (squeezeFactor_nonneg hτ _),
      abs_of_nonneg (squeezeFactor_nonneg hτ _)]
    calc squeezeFactor δ τ x.1 * |segmentCoord x.1|
        < squeezeFactor δ τ x.1 * |segmentCoord y.1| :=
          mul_lt_mul_of_pos_left h1 (squeezeFactor_pos hδ hτ hx)
      _ ≤ squeezeFactor δ τ y.1 * |segmentCoord y.1| :=
          mul_le_mul_of_nonneg_right (squeezeFactor_mono hδ hτ h0 (sq_le_sq.2 h1.le))
            (abs_nonneg _)
  intro x hx y hy hxy
  have hval := congrArg Subtype.val hxy
  rw [halfSegmentSqueeze_val, halfSegmentSqueeze_val] at hval
  have h0 : x.1 0 = y.1 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hval
  have h1 := congrArg segmentCoord hval
  rw [segmentCoord_segmentSqueeze, segmentCoord_segmentSqueeze] at h1
  refine halfPlane_eq_of_coord h0 ?_
  rcases lt_trichotomy |segmentCoord x.1| |segmentCoord y.1| with h | h | h
  · exact absurd (congrArg abs h1) (key x y hx h0 h).ne
  · rcases abs_eq_abs.1 h with h | h
    · exact h
    · have hf : squeezeFactor δ τ x.1 = squeezeFactor δ τ y.1 :=
        le_antisymm (squeezeFactor_mono hδ hτ h0 (by rw [h, neg_sq]))
          (squeezeFactor_mono hδ hτ h0.symm (by rw [h, neg_sq]))
      rw [hf] at h1
      exact mul_left_cancel₀ (squeezeFactor_pos hδ hτ hy).ne' h1
  · exact absurd (congrArg abs h1) (key y x hy h0.symm h).ne'

/-- The complement of the segment goes to the complement of the midpoint. -/
theorem halfSegmentSqueeze_ne_midpoint (hδ : 0 < δ) (hτ : τ ∈ Icc (0 : ℝ) 1)
    {x : EuclideanHalfSpace 2} (hx : x ∉ boundarySegment) :
    halfSegmentSqueeze δ τ x ≠ segmentMidpoint := fun h => by
  have h1 : squeezeFactor δ τ x.1 * segmentCoord x.1 = 0 := by
    rw [← segmentCoord_segmentSqueeze, ← halfSegmentSqueeze_val, h]
    simp [segmentMidpoint, segmentCoord]
  have h0 : x.1 0 = 0 := by
    rw [← segmentSqueeze_zero_coord (δ := δ) (τ := τ), ← halfSegmentSqueeze_val, h]
    simp [segmentMidpoint]
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact (squeezeFactor_pos hδ hτ (Or.inr hx)).ne' h2
  · exact hx ⟨h0, by rw [h2]; norm_num⟩

/-- At `τ = 1` every point other than the midpoint is the image of a point off the segment. -/
theorem exists_halfSegmentSqueeze_eq (hδ : 0 < δ) {y : EuclideanHalfSpace 2}
    (hy : y ≠ segmentMidpoint) :
    ∃ x, x ∉ boundarySegment ∧ halfSegmentSqueeze δ 1 x = y := by
  let pt : ℝ → EuclideanHalfSpace 2 := fun u => ⟨!₂[y.1 0, u - 1 / 2], by simpa using y.2⟩
  have hpt : ∀ u, segmentCoord (pt u).1 = u := fun u => by simp [pt, segmentCoord]
  have hpt0 : ∀ u, (pt u).1 0 = y.1 0 := fun u => by simp [pt]
  let g : ℝ → ℝ := fun u => squeezeFactor δ 1 (pt u).1 * u
  have hst : Continuous smoothTransition := smoothTransition.continuous
  have hg : Continuous g := by
    simp only [g, squeezeFactor, hpt, hpt0]
    fun_prop
  set c := segmentCoord y.1
  set M : ℝ := |c| + δ + 1
  have hM : ∀ u, M ≤ |u| → g u = u := fun u hu => by
    have : pt u ∉ squeezeSupport δ := fun hmem => by
      have := abs_segmentCoord_le hδ hmem
      rw [hpt] at this
      linarith [abs_nonneg c]
    simp only [g, squeezeFactor_eq_one hδ this, one_mul]
  have hMn : 0 ≤ M := by positivity
  obtain ⟨u, -, hu⟩ : c ∈ g '' Icc (-M) M := by
    refine intermediate_value_Icc (by linarith) hg.continuousOn ?_
    rw [hM _ (by rw [abs_neg]; exact le_abs_self M), hM _ (le_abs_self M)]
    exact ⟨by linarith [neg_abs_le c], by linarith [le_abs_self c]⟩
  have heq : halfSegmentSqueeze δ 1 (pt u) = y := halfPlane_eq_of_coord
    (by rw [halfSegmentSqueeze_val, segmentSqueeze_zero_coord, hpt0])
    (by rw [halfSegmentSqueeze_val, segmentCoord_segmentSqueeze, hpt]; exact hu)
  exact ⟨pt u, fun hmem => hy (heq ▸ halfSegmentSqueeze_one_of_mem hδ hmem), heq⟩

/-! ### Smoothness and orientation -/

theorem contDiff_squeezeFactor :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => squeezeFactor δ q.1 q.2 := by
  have hst : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have h : ∀ k : Fin 2, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => q.2 k :=
    fun k => (contDiff_euclidean.1 contDiff_id k).comp contDiff_snd
  unfold squeezeFactor segmentCoord
  exact contDiff_const.sub (contDiff_fst.mul ((contDiff_const.sub
    (hst.comp ((h 0).div_const δ))).mul (contDiff_const.sub
    (hst.comp (((((h 1).add contDiff_const).pow 2).sub contDiff_const).div_const δ)))))

theorem contDiff_segmentSqueeze :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => segmentSqueeze δ q.1 q.2 := by
  have h : ∀ k : Fin 2, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => q.2 k :=
    fun k => (contDiff_euclidean.1 contDiff_id k).comp contDiff_snd
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [segmentSqueeze] using h 0
  · simpa [segmentSqueeze, segmentCoord] using
      (contDiff_squeezeFactor.mul ((h 1).add contDiff_const)).sub contDiff_const

/-- The squeeze is smooth in the parameter and the point. -/
theorem contMDiff_halfSegmentSqueeze :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun p : ℝ × EuclideanHalfSpace 2 => halfSegmentSqueeze δ p.1 p.2 :=
  Surface.HalfSpace.contMDiff_prod_of_contDiffOn
    (F := fun t x => halfSegmentSqueeze δ t x) contDiff_segmentSqueeze.contDiffOn fun _ _ => rfl

theorem contDiff_segmentSqueeze_left : ContDiff ℝ ∞ (segmentSqueeze δ τ) :=
  contDiff_segmentSqueeze.comp (contDiff_const.prodMk contDiff_id)

theorem contMDiff_halfSegmentSqueeze_left :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (halfSegmentSqueeze δ τ) :=
  contMDiff_halfSegmentSqueeze.comp (contMDiff_const.prodMk contMDiff_id)

/-- The differential of the squeeze of the half-plane is that of the squeeze of the plane. -/
theorem mfderiv_halfSegmentSqueeze (x : EuclideanHalfSpace 2) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (halfSegmentSqueeze δ τ) x = fderiv ℝ (segmentSqueeze δ τ) x.1 := by
  refine HasMFDerivAt.mfderiv ⟨contMDiff_halfSegmentSqueeze_left.continuous.continuousAt, ?_⟩
  have h : HasFDerivWithinAt (segmentSqueeze δ τ) (fderiv ℝ (segmentSqueeze δ τ) x.1)
      (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) x x) :=
    ((contDiff_segmentSqueeze_left.differentiable (by simp)) x.1).hasFDerivAt.hasFDerivWithinAt
  have hw : ∀ y ∈ range (𝓡∂ 2),
      writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) x (halfSegmentSqueeze δ τ) y = segmentSqueeze δ τ y := by
    rintro _ ⟨z, rfl⟩
    simp only [writtenInExtChartAt, extChartAt_self_eq, Function.comp_apply]
    rw [extChartAt, OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
      (𝓡∂ 2).left_inv]
    rfl
  exact h.congr hw (hw _ (mem_range_self _))

/-- The differential of the squeeze keeps the first coordinate. -/
theorem fderiv_segmentSqueeze_zero_coord (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (segmentSqueeze δ τ) x v 0 = v 0 := by
  have h := ((contDiff_segmentSqueeze_left (δ := δ) (τ := τ)).differentiable (by simp)
    x).hasFDerivAt
  have h' := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp
    x h
  have h'' : HasFDerivAt (fun y => (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (segmentSqueeze δ τ y))
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := by
    simpa using (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)
  simpa using congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) (h'.unique h'')

/-- The second diagonal entry of the differential of the squeeze is at least the factor. -/
theorem squeezeFactor_le_fderiv (hδ : 0 < δ) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    squeezeFactor δ τ x ≤ fderiv ℝ (segmentSqueeze δ τ) x (EuclideanSpace.single 1 1) 1 := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  set u := segmentCoord x
  set k := 1 - smoothTransition (x 0 / δ)
  set d := deriv smoothTransition ((u ^ 2 - 1 / 4) / δ)
  have hline : HasDerivAt (fun t : ℝ => segmentSqueeze δ τ (x + t • e) 1)
      (fderiv ℝ (segmentSqueeze δ τ) x e 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have h2 := ((contDiff_segmentSqueeze_left (δ := δ) (τ := τ)).differentiable (by simp)
      (x + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 h1
    have h3 := (EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h2
    simpa [Function.comp_def] using h3
  have hu : HasDerivAt (fun t : ℝ => u + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add u
  have hsq : HasDerivAt (fun t : ℝ => ((u + t) ^ 2 - 1 / 4) / δ) (2 * u / δ) 0 := by
    exact (((hu.pow 2).sub_const (1 / 4)).div_const δ).congr_deriv (by simp)
  have hd : HasDerivAt smoothTransition d (((u + 0) ^ 2 - 1 / 4) / δ) := by
    rw [add_zero]
    exact ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hformula : HasDerivAt
      (fun t : ℝ => (1 - τ * (k * (1 - smoothTransition (((u + t) ^ 2 - 1 / 4) / δ)))) * (u + t)
        - 1 / 2)
      ((τ * (k * (d * (2 * u / δ)))) * u + squeezeFactor δ τ x) 0 := by
    have := ((((((hd.comp 0 hsq).const_sub 1).const_mul k).const_mul τ).const_sub 1).mul
      hu).sub_const (1 / 2)
    simpa [squeezeFactor, Function.comp_def, u, k] using this
  have hfun : (fun t : ℝ => segmentSqueeze δ τ (x + t • e) 1) = fun t : ℝ =>
      (1 - τ * (k * (1 - smoothTransition (((u + t) ^ 2 - 1 / 4) / δ)))) * (u + t) - 1 / 2 := by
    funext t
    simp [segmentSqueeze, squeezeFactor, segmentCoord, e, u, k, add_right_comm]
  rw [hfun] at hline
  rw [hline.unique hformula]
  have hk : 0 ≤ k := sub_nonneg.2 (smoothTransition.le_one _)
  have hd0 : 0 ≤ d := smoothTransition.monotone.deriv_nonneg
  have : 0 ≤ τ * (k * (d * (2 * u / δ))) * u := by
    have e1 : τ * (k * (d * (2 * u / δ))) * u = τ * k * d * (2 / δ) * u ^ 2 := by ring
    rw [e1]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hτ.1 hk) hd0) (by positivity))
      (sq_nonneg u)
  linarith

/-- Off the segment the Jacobian determinant of the squeeze is positive. -/
theorem det_fderiv_segmentSqueeze_pos (hδ : 0 < δ) (hτ : τ ∈ Icc (0 : ℝ) 1)
    {x : EuclideanHalfSpace 2} (hx : τ < 1 ∨ x ∉ boundarySegment) :
    0 < (fderiv ℝ (segmentSqueeze δ τ) x.1).det := by
  have h := (squeezeFactor_pos hδ hτ hx).trans_le (squeezeFactor_le_fderiv hδ hτ x.1)
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
    fderiv_segmentSqueeze_zero_coord]
  simpa using h

/-- Off the segment the squeeze preserves the orientation of the half-plane. -/
theorem preservesAt_halfSegmentSqueeze (hδ : 0 < δ) (hτ : τ ∈ Icc (0 : ℝ) 1)
    {x : EuclideanHalfSpace 2} (hx : τ < 1 ∨ x ∉ boundarySegment) :
    halfPlaneOrientation.PreservesAt halfPlaneOrientation (halfSegmentSqueeze δ τ) x := by
  have hdet := det_fderiv_segmentSqueeze_pos hδ hτ hx
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.equivOfDetNeZero
      (fderiv ℝ (segmentSqueeze δ τ) x.1 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) hdet.ne'
  have hA : (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      fderiv ℝ (segmentSqueeze δ τ) x.1 := LinearEquiv.coe_ofIsUnitDet _
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [mfderiv_halfSegmentSqueeze]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _ => L v) hA
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    exact (_root_.Orientation.map_eq_iff_det_pos _ A (by simp)).mpr (by rw [hA]; exact hdet)

/-- Off the segment the squeeze is a local diffeomorphism of the half-plane. -/
theorem isLocalDiffeomorphAt_halfSegmentSqueeze (hδ : 0 < δ) (hτ : τ ∈ Icc (0 : ℝ) 1)
    {x : EuclideanHalfSpace 2} (hx : τ < 1 ∨ x ∉ boundarySegment) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (halfSegmentSqueeze δ τ) x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary
    contMDiff_halfSegmentSqueeze_left ?_ (Filter.Eventually.of_forall fun y hy => ?_)
  · obtain ⟨A, hA, -⟩ := preservesAt_halfSegmentSqueeze hδ hτ hx
    exact (funext hA : ⇑A = _) ▸ A.bijective
  · refine (SurfaceDiagram.isBoundaryPoint_halfSpace_iff _).2 ?_
    rw [halfSegmentSqueeze_val, segmentSqueeze_zero_coord]
    exact (SurfaceDiagram.isBoundaryPoint_halfSpace_iff y).1 hy

end Skein.IntervalCollapse
