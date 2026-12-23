/-
Homeomorphisms of the closed unit disc that fix its boundary circle: the Alexander trick as an
ambient isotopy, and a shear that straightens a circular arc.
-/
import Canon.Lemmas.MarkedSurface.DiscLens
import Canon.Lemmas.Topology.AlexanderTrick
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Homeomorphisms of the closed unit disc that fix the unit circle

* `MarkedSurface.ambientIsotopic_image_of_forall_norm_eq_one`: by the Alexander trick, a
  homeomorphism of the closed unit disc that fixes every point of the unit circle carries every
  subset to an ambient isotopic one, for marked points on the unit circle.
* `MarkedSurface.discShear c`: the closed unit disc without the point `-1` is the closed upper
  half-plane in the chart `x ↦ i (1 - x) / (1 + x)`; the shear `z ↦ z + c im z` of the half-plane
  is a homeomorphism of the disc that fixes every point of the unit circle.
* `MarkedSurface.discShear_image_circleArc`: the shear with `c = -3 / 4` carries the circular arc
  through `1`, `i / 3` and `-1` onto the real diameter.
-/

open Topology Metric Complex

namespace MarkedSurface

/-- **The Alexander trick as an ambient isotopy.**  On the closed unit disc with marked points on
the unit circle, a homeomorphism that fixes every point of the unit circle carries every subset
to an ambient isotopic one. -/
theorem ambientIsotopic_image_of_forall_norm_eq_one {M : Set (closedBall (0 : ℂ) 1)}
    (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) (h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (hfix : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → h x = x)
    (K : Set (closedBall (0 : ℂ) 1)) : AmbientIsotopic M K (h '' K) := by
  obtain ⟨F, h0, h1, hF, hFfix⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one h hfix
  refine ⟨fun t => (hF t).homeomorph _, ?_, ?_, fun t x hx => hFfix t x (hM x hx), ?_⟩
  · exact F.continuous
  · ext x
    exact congrArg Subtype.val (h0 x)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (h1 x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, h1 x⟩

/-- The shear `z ↦ z + c im z` of the closed upper half-plane, which fixes every point of the
real line. -/
noncomputable def halfPlaneShear (c : ℝ) : {z : ℂ | 0 ≤ z.im} ≃ₜ {z : ℂ | 0 ≤ z.im} where
  toFun z := ⟨(z : ℂ) + ((c * (z : ℂ).im : ℝ) : ℂ), by
    change 0 ≤ ((z : ℂ) + ((c * (z : ℂ).im : ℝ) : ℂ)).im
    rw [add_im, ofReal_im, add_zero]
    exact z.2⟩
  invFun z := ⟨(z : ℂ) - ((c * (z : ℂ).im : ℝ) : ℂ), by
    change 0 ≤ ((z : ℂ) - ((c * (z : ℂ).im : ℝ) : ℂ)).im
    rw [sub_im, ofReal_im, sub_zero]
    exact z.2⟩
  left_inv z := by
    apply Subtype.ext
    change (z : ℂ) + ((c * (z : ℂ).im : ℝ) : ℂ) -
      ((c * ((z : ℂ) + ((c * (z : ℂ).im : ℝ) : ℂ)).im : ℝ) : ℂ) = z
    rw [add_im, ofReal_im, add_zero, add_sub_cancel_right]
  right_inv z := by
    apply Subtype.ext
    change (z : ℂ) - ((c * (z : ℂ).im : ℝ) : ℂ) +
      ((c * ((z : ℂ) - ((c * (z : ℂ).im : ℝ) : ℂ)).im : ℝ) : ℂ) = z
    rw [sub_im, ofReal_im, sub_zero, sub_add_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The value of the shear of the half-plane. -/
theorem coe_halfPlaneShear (c : ℝ) (z : {z : ℂ | 0 ≤ z.im}) :
    (halfPlaneShear c z : ℂ) = (z : ℂ) + ((c * (z : ℂ).im : ℝ) : ℂ) := rfl

/-- The inverse of the half-plane chart of the closed unit disc at `1` is an embedding of the
closed upper half-plane. -/
theorem isEmbedding_diskHalfChart_symm :
    IsEmbedding (diskHalfChart 1 norm_one).symm :=
  ((diskHalfChart 1 norm_one).symm.isOpenEmbedding rfl).isEmbedding

/-- The inverse of the half-plane chart of the closed unit disc at `1` misses exactly the point
`-1` of the disc. -/
theorem range_diskHalfChart_symm (h : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1) :
    Set.range (diskHalfChart 1 norm_one).symm = {(⟨-1, h⟩ : closedBall (0 : ℂ) 1)}ᶜ := by
  have h1 : Set.range (diskHalfChart 1 norm_one).symm = (diskHalfChart 1 norm_one).source := by
    rw [← Set.image_univ]
    exact (diskHalfChart 1 norm_one).symm.image_source_eq_target
  rw [h1]
  ext x
  change (x : ℂ) ≠ -1 ↔ x ≠ ⟨-1, h⟩
  rw [Ne, Ne, Subtype.ext_iff]

/-- The point `-1` of the closed unit disc. -/
theorem neg_one_mem_closedBall : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp

/-- The closed unit disc is compact. -/
theorem compactSpace_closedBall : CompactSpace (closedBall (0 : ℂ) 1) :=
  isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)

/-- The shear of the closed unit disc: in the half-plane chart `x ↦ i (1 - x) / (1 + x)` of the
disc without the point `-1` it is the shear `z ↦ z + c im z`, and it fixes `-1`. -/
noncomputable def discShear (c : ℝ) : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  haveI := compactSpace_closedBall
  (OnePoint.equivOfIsEmbeddingOfRangeEq (⟨-1, neg_one_mem_closedBall⟩ : closedBall (0 : ℂ) 1)
    _ isEmbedding_diskHalfChart_symm (range_diskHalfChart_symm _)).symm.trans
    ((halfPlaneShear c).onePointCongr.trans
      (OnePoint.equivOfIsEmbeddingOfRangeEq (⟨-1, neg_one_mem_closedBall⟩ : closedBall (0 : ℂ) 1)
        _ isEmbedding_diskHalfChart_symm (range_diskHalfChart_symm _)))

/-- The shear of the disc at a point other than `-1`, in the half-plane chart. -/
theorem discShear_apply_of_ne (c : ℝ) {x : closedBall (0 : ℂ) 1} (hx : (x : ℂ) ≠ -1) :
    discShear c x =
      (diskHalfChart 1 norm_one).symm (halfPlaneShear c (diskHalfChart 1 norm_one x)) := by
  have := compactSpace_closedBall
  have hxs : x ∈ (diskHalfChart 1 norm_one).source := hx
  have h1 : (OnePoint.equivOfIsEmbeddingOfRangeEq
      (⟨-1, neg_one_mem_closedBall⟩ : closedBall (0 : ℂ) 1) _ isEmbedding_diskHalfChart_symm
      (range_diskHalfChart_symm _)).symm x = ((diskHalfChart 1 norm_one x : {z : ℂ | 0 ≤ z.im}) :
        OnePoint {z : ℂ | 0 ≤ z.im}) := by
    rw [Homeomorph.symm_apply_eq, OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe]
    exact ((diskHalfChart 1 norm_one).left_inv hxs).symm
  change (OnePoint.equivOfIsEmbeddingOfRangeEq
      (⟨-1, neg_one_mem_closedBall⟩ : closedBall (0 : ℂ) 1) _ isEmbedding_diskHalfChart_symm
      (range_diskHalfChart_symm _)) ((halfPlaneShear c).onePointCongr
        ((OnePoint.equivOfIsEmbeddingOfRangeEq
          (⟨-1, neg_one_mem_closedBall⟩ : closedBall (0 : ℂ) 1) _ isEmbedding_diskHalfChart_symm
          (range_diskHalfChart_symm _)).symm x)) = _
  rw [h1]
  rfl

/-- The shear of the disc fixes the point `-1`. -/
theorem discShear_apply_of_eq (c : ℝ) {x : closedBall (0 : ℂ) 1} (hx : (x : ℂ) = -1) :
    discShear c x = x := by
  have := compactSpace_closedBall
  have hx' : x = ⟨-1, neg_one_mem_closedBall⟩ := Subtype.ext hx
  have h1 : (OnePoint.equivOfIsEmbeddingOfRangeEq
      (⟨-1, neg_one_mem_closedBall⟩ : closedBall (0 : ℂ) 1) _ isEmbedding_diskHalfChart_symm
      (range_diskHalfChart_symm _)).symm x = (OnePoint.infty : OnePoint {z : ℂ | 0 ≤ z.im}) := by
    rw [Homeomorph.symm_apply_eq, OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty, hx']
  change (OnePoint.equivOfIsEmbeddingOfRangeEq
      (⟨-1, neg_one_mem_closedBall⟩ : closedBall (0 : ℂ) 1) _ isEmbedding_diskHalfChart_symm
      (range_diskHalfChart_symm _)) ((halfPlaneShear c).onePointCongr
        ((OnePoint.equivOfIsEmbeddingOfRangeEq
          (⟨-1, neg_one_mem_closedBall⟩ : closedBall (0 : ℂ) 1) _ isEmbedding_diskHalfChart_symm
          (range_diskHalfChart_symm _)).symm x)) = _
  rw [h1, hx']
  rfl

/-- The shear of the disc fixes every point of the unit circle. -/
theorem discShear_apply_of_norm_eq_one (c : ℝ) {x : closedBall (0 : ℂ) 1}
    (hx : ‖(x : ℂ)‖ = 1) : discShear c x = x := by
  by_cases h : (x : ℂ) = -1
  · exact discShear_apply_of_eq c h
  · rw [discShear_apply_of_ne c h]
    have him : (diskHalfChart 1 norm_one x : ℂ).im = 0 := by
      rw [coe_diskHalfChart]
      exact (im_I_mul_sub_div_add_eq_zero_iff norm_one h).2 hx
    have hs : halfPlaneShear c (diskHalfChart 1 norm_one x) = diskHalfChart 1 norm_one x := by
      apply Subtype.ext
      rw [coe_halfPlaneShear, him, mul_zero, ofReal_zero, add_zero]
    rw [hs]
    exact (diskHalfChart 1 norm_one).left_inv h

/-- A point `y ≠ -1` of the plane is real exactly if `i (1 - y) / (1 + y)` is purely
imaginary. -/
theorem re_I_mul_one_sub_div_one_add_eq_zero_iff {y : ℂ} (hy : y ≠ -1) :
    (I * (1 - y) / (1 + y)).re = 0 ↔ y.im = 0 := by
  have hN : normSq (1 + y) ≠ 0 := fun h => hy (by linear_combination normSq_eq_zero.1 h)
  rw [re_I_mul_sub_div_add, div_eq_zero_iff]
  simp [hN]

/-- The shear of the disc with `c = -3 / 4` carries a point to a real point exactly if the point
lies on the circle `3 |x|² + 8 im x = 3`, the circle through `1`, `i / 3` and `-1`. -/
theorem im_discShear_eq_zero_iff (x : closedBall (0 : ℂ) 1) :
    (discShear (-3 / 4) x : ℂ).im = 0 ↔
      3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3 := by
  by_cases h : (x : ℂ) = -1
  · rw [discShear_apply_of_eq _ h, h]
    norm_num
  · rw [discShear_apply_of_ne _ h]
    have hy1 : (((diskHalfChart 1 norm_one).symm
        (halfPlaneShear (-3 / 4) (diskHalfChart 1 norm_one x)) : closedBall (0 : ℂ) 1) : ℂ) ≠ -1 :=
      (diskHalfChart 1 norm_one).map_target (Set.mem_univ _)
    have hyw : diskHalfChart 1 norm_one ((diskHalfChart 1 norm_one).symm
        (halfPlaneShear (-3 / 4) (diskHalfChart 1 norm_one x))) =
        halfPlaneShear (-3 / 4) (diskHalfChart 1 norm_one x) :=
      (diskHalfChart 1 norm_one).right_inv (Set.mem_univ _)
    have key := four_mul_re_I_mul_sub_div_add_eq_iff (σ := 1) (by norm_num) (x := (x : ℂ))
      (by rwa [ofReal_one])
    rw [ofReal_one, mul_one] at key
    rw [← re_I_mul_one_sub_div_one_add_eq_zero_iff hy1, ← coe_diskHalfChart 1 norm_one, hyw,
      coe_halfPlaneShear, add_re, ofReal_re, ← key, ← coe_diskHalfChart 1 norm_one x]
    constructor <;> intro h' <;> linarith

/-- The shear of the disc with `c = -3 / 4` carries the circular arc through `1`, `i / 3` and
`-1` onto the real diameter. -/
theorem discShear_image_circleArc :
    discShear (-3 / 4) '' {x : closedBall (0 : ℂ) 1 |
        3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3} =
      {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (im_discShear_eq_zero_iff x).2 hx
  · intro hy
    refine ⟨(discShear (-3 / 4)).symm y, ?_, (discShear (-3 / 4)).apply_symm_apply y⟩
    refine (im_discShear_eq_zero_iff _).1 ?_
    rw [Homeomorph.apply_symm_apply]
    exact hy

end MarkedSurface
