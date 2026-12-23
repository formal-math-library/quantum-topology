/-
Two smooth simple closed curves that cross are not a smooth multicurve: a circle and an ellipse
about the puncture of the half-plane.
-/
import Canon.Lemmas.Surface.SmoothPrimitive
import Canon.Lemmas.Surface.SmoothMulticurveExamples

/-!
# Crossing curves are not a smooth multicurve

In the half-plane without the point `(2, 0)` the unit circle about the puncture and the ellipse
`4 (x - 2) ^ 2 + y ^ 2 = 4`, its image under the diffeomorphism `(x, y) ↦ (x, 2 y)`, are smooth
simple closed curves that bound no smooth disc.  They meet at the points `(1, 0)` and `(3, 0)`, and
together they are not a smooth multicurve: the curves of a smooth multicurve are disjoint.

## Main results

* `Surface.not_isSmoothMulticurve_union`: two different smooth simple closed curves that meet are
  together not a smooth multicurve.
* `Surface.isSmoothSimpleClosedCurve_ellipse`, `Surface.not_boundsSmoothDisk_ellipse`: the ellipse
  about the puncture is a smooth simple closed curve that bounds no smooth disc.
* `Surface.not_isSmoothMulticurve_core_union_ellipse`: the circle and the ellipse about the
  puncture are together not a smooth multicurve.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

open Skein.SurfaceDiagram

/-- Two different smooth simple closed curves of a surface that meet are together not a smooth
multicurve. -/
theorem not_isSmoothMulticurve_union {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {C D : Set F}
    (hC : IsSmoothSimpleClosedCurve C) (hD : IsSmoothSimpleClosedCurve D) (hCD : C ≠ D)
    (hmeet : (C ∩ D).Nonempty) : ¬ IsSmoothMulticurve (C ∪ D) := by
  intro h
  have hu := (h.of_isConnected (hC.isConnected.union hmeet hD.isConnected)).1
  exact hCD ((hu.eq_of_subset hC Set.subset_union_left).trans
    (hu.eq_of_subset hD Set.subset_union_right).symm)

/-- The map `(x, y) ↦ (x, c y)` of the half-plane. -/
def stretch (c : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨!₂[x.1 0, c * x.1 1], by simpa using x.2⟩

/-- The map `(x, y) ↦ (x, c y)` of the half-plane is smooth. -/
theorem contMDiff_stretch (c : ℝ) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (stretch c) := by
  have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
      (!₂[v 0, c * v 1] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 0
      fun_prop
    · change ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => c * v 1
      fun_prop
  refine ((ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp_contMDiff
    (h1.contMDiff.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 2))) fun x => ?_).congr fun x => ?_
  · exact ⟨stretch c x, rfl⟩
  · exact ((𝓡∂ 2).left_inv (stretch c x)).symm

/-- The maps `(x, y) ↦ (x, c y)` and `(x, y) ↦ (x, d y)` of the half-plane are inverse to each other
when `c d = 1`. -/
theorem stretch_stretch {c d : ℝ} (h : c * d = 1) (x : EuclideanHalfSpace 2) :
    stretch c (stretch d x) = x := by
  apply Subtype.ext
  ext i
  fin_cases i
  · rfl
  · show c * (d * x.1 1) = x.1 1
    rw [← mul_assoc, h, one_mul]

/-- The map `(x, y) ↦ (x, c y)`, with `c` not zero, preserves the punctured half-plane. -/
theorem stretch_mem_surface {c : ℝ} (hc : c ≠ 0) (x : PuncturedPlane.surface) :
    stretch c x.1 ∈ PuncturedPlane.surface := by
  intro h
  refine x.2 ?_
  rw [← stretch_stretch (inv_mul_cancel₀ hc) x.1, h]
  apply Subtype.ext
  ext i
  fin_cases i
  · rfl
  · exact mul_zero _

/-- The map `(x, y) ↦ (x, 2 y)` as a diffeomorphism of the punctured half-plane. -/
def stretchDiffeomorph : PuncturedPlane.surface ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ PuncturedPlane.surface where
  toFun x := ⟨stretch 2 x.1, stretch_mem_surface two_ne_zero x⟩
  invFun x := ⟨stretch 2⁻¹ x.1, stretch_mem_surface (inv_ne_zero two_ne_zero) x⟩
  left_inv x := Subtype.ext (stretch_stretch (inv_mul_cancel₀ two_ne_zero) x.1)
  right_inv x := Subtype.ext (stretch_stretch (mul_inv_cancel₀ two_ne_zero) x.1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff PuncturedPlane.surface _).1
    ((contMDiff_stretch 2).comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff PuncturedPlane.surface _).1
    ((contMDiff_stretch 2⁻¹).comp contMDiff_subtype_val)

/-- The diffeomorphism `(x, y) ↦ (x, 2 y)` carries the unit circle about the puncture onto the
ellipse `4 (x - 2) ^ 2 + y ^ 2 = 4`. -/
theorem image_stretchDiffeomorph_core :
    stretchDiffeomorph '' (Subtype.val ⁻¹' Circle.circle 0) =
      {x : PuncturedPlane.surface | 4 * (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 4} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : (y.1.1 0 - 2) ^ 2 + (y.1.1 1 - 0) ^ 2 = 1 := hy
    show 4 * (y.1.1 0 - 2) ^ 2 + (2 * y.1.1 1) ^ 2 = 4
    linarith
  · intro hx
    have hx' : 4 * (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 4 := hx
    refine ⟨stretchDiffeomorph.symm x, ?_, stretchDiffeomorph.apply_symm_apply x⟩
    show (x.1.1 0 - 2) ^ 2 + (2⁻¹ * x.1.1 1 - 0) ^ 2 = 1
    linarith

/-- The ellipse about the puncture is a smooth simple closed curve of the punctured half-plane. -/
theorem isSmoothSimpleClosedCurve_ellipse :
    IsSmoothSimpleClosedCurve
      {x : PuncturedPlane.surface | 4 * (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 4} := by
  rw [← image_stretchDiffeomorph_core, isSmoothSimpleClosedCurve_image_iff]
  exact isSmoothSimpleClosedCurve_core

/-- The ellipse about the puncture bounds no smooth disc in the punctured half-plane. -/
theorem not_boundsSmoothDisk_ellipse :
    ¬ BoundsSmoothDisk
      {x : PuncturedPlane.surface | 4 * (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 4} := by
  rw [← image_stretchDiffeomorph_core, boundsSmoothDisk_image_iff]
  exact not_boundsSmoothDisk_core

/-- The unit circle and the ellipse about the puncture, which meet, are together not a smooth
multicurve of the punctured half-plane, although each of them is one. -/
theorem not_isSmoothMulticurve_core_union_ellipse :
    ¬ IsSmoothMulticurve ((Subtype.val ⁻¹' Circle.circle 0) ∪
      {x : PuncturedPlane.surface | 4 * (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 4}) := by
  have hp : (⟨!₂[3, 0], by simp⟩ : EuclideanHalfSpace 2) ∈ PuncturedPlane.surface := by
    intro h
    have h0 : (3 : ℝ) = 2 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) h
    norm_num at h0
  have hq : (⟨!₂[2, 1], by simp⟩ : EuclideanHalfSpace 2) ∈ PuncturedPlane.surface := by
    intro h
    have h0 : (1 : ℝ) = 0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h
    norm_num at h0
  refine not_isSmoothMulticurve_union isSmoothSimpleClosedCurve_core
    isSmoothSimpleClosedCurve_ellipse (fun h => ?_) ⟨⟨_, hp⟩, ?_, ?_⟩
  · have h1 : (⟨_, hq⟩ : PuncturedPlane.surface) ∈
        (Subtype.val ⁻¹' Circle.circle 0 : Set PuncturedPlane.surface) := by
      show ((2 : ℝ) - 2) ^ 2 + (1 - 0) ^ 2 = 1
      norm_num
    rw [h] at h1
    have h2 : 4 * ((2 : ℝ) - 2) ^ 2 + 1 ^ 2 = 4 := h1
    norm_num at h2
  · show ((3 : ℝ) - 2) ^ 2 + (0 - 0) ^ 2 = 1
    norm_num
  · show 4 * ((3 : ℝ) - 2) ^ 2 + 0 ^ 2 = 4
    norm_num

end Surface
