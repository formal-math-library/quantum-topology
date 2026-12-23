/-
Strips of three-space in cylinder coordinates.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.AxisTwist
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Strips in cylinder coordinates

A point of `ℝ³` is given by its first coordinate, the height, and by its last two coordinates,
read as a complex number, the cross-section coordinate.  A *strip* is the set swept out by a
segment of the cross-section whose midpoint `q y` and half-width vector `d y` depend on the
height `y`; a *slab* is the set of the points whose height lies in a given set.

This file computes the images of strips under the maps which are affine in the cross-section
and translate the height, and under the twists `Surface.axisTwist`, and it gives the criterion
for two strips to be disjoint over a set of heights.

## Main definitions

* `Skein.StripTube.cx`, `Skein.StripTube.pt`: the cross-section coordinate, and the point with
  given height and cross-section coordinate.
* `Skein.StripTube.strip q d`, `Skein.StripTube.slab J`: strips and slabs.
* `Skein.StripTube.aff y₀ z₀ a`: the map `(y, z) ↦ (y₀ + y, z₀ + a z)`.
-/

open Set
open Complex (I exp)

noncomputable section

namespace Skein.StripTube

/-- The cross-section coordinate of a point of `ℝ³`: its last two coordinates, as a complex
number. -/
def cx (p : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨p 1, p 2⟩

/-- The point of `ℝ³` with height `y` and cross-section coordinate `z`. -/
def pt (y : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[y, z.re, z.im]

/-- The height of the point `pt y z` is `y`. -/
@[simp]
theorem pt_apply_zero (y : ℝ) (z : ℂ) : pt y z 0 = y := rfl

/-- The cross-section coordinate of the point `pt y z` is `z`. -/
@[simp]
theorem cx_pt (y : ℝ) (z : ℂ) : cx (pt y z) = z := rfl

/-- A point is the point with its own height and its own cross-section coordinate. -/
@[simp]
theorem pt_cx (p : EuclideanSpace ℝ (Fin 3)) : pt (p 0) (cx p) = p := by
  ext i
  fin_cases i <;> rfl

/-- A point is determined by its height and its cross-section coordinate. -/
theorem ext_iff {p p' : EuclideanSpace ℝ (Fin 3)} : p = p' ↔ p 0 = p' 0 ∧ cx p = cx p' := by
  refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ => ?_⟩
  rw [← pt_cx p, ← pt_cx p', h0, h1]

/-- The twist about the first axis multiplies the cross-section coordinate by a unit complex
number depending on the height. -/
theorem axisTwist_eq (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    Surface.axisTwist θ p = pt (p 0) (exp (θ (p 0) * I) * cx p) := by
  rw [Surface.axisTwist_apply]
  ext i
  fin_cases i
  · rfl
  · simp [pt, cx, Complex.exp_re, Complex.exp_im, Complex.mul_re]
  · simp [pt, cx, Complex.exp_re, Complex.exp_im, Complex.mul_im]
    ring

/-- The strip with centre line `q` and half-width vector `d`: over the height `y` it is the
segment from `q y - d y` to `q y + d y` of the cross-section. -/
def strip (q d : ℝ → ℂ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ t : ℝ, |t| ≤ 1 ∧ cx p = q (p 0) + t * d (p 0)}

/-- The slab of the points with height in `J`. -/
def slab (J : Set ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ J}

/-- A point lies in a strip exactly when its cross-section coordinate lies on the segment of the
strip over its height. -/
theorem mem_strip {q d : ℝ → ℂ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ strip q d ↔ ∃ t : ℝ, |t| ≤ 1 ∧ cx p = q (p 0) + t * d (p 0) := Iff.rfl

/-- A point lies in the slab over `J` exactly when its height lies in `J`. -/
theorem mem_slab {J : Set ℝ} {p : EuclideanSpace ℝ (Fin 3)} : p ∈ slab J ↔ p 0 ∈ J := Iff.rfl

/-- A strip depends only on its centre line and on its half-width vector up to sign, over the
heights considered. -/
theorem strip_inter_slab_congr {q d q' d' : ℝ → ℂ} {J : Set ℝ} (hq : ∀ y ∈ J, q y = q' y)
    (hd : ∀ y ∈ J, d y = d' y ∨ d y = -d' y) : strip q d ∩ slab J = strip q' d' ∩ slab J := by
  ext p
  simp only [mem_inter_iff, mem_strip, mem_slab]
  refine ⟨fun ⟨⟨t, ht, h⟩, hp⟩ => ⟨?_, hp⟩, fun ⟨⟨t, ht, h⟩, hp⟩ => ⟨?_, hp⟩⟩
  · rcases hd _ hp with h1 | h1
    · exact ⟨t, ht, by rw [h, hq _ hp, h1]⟩
    · exact ⟨-t, by rwa [abs_neg], by rw [h, hq _ hp, h1]; push_cast; ring⟩
  · rcases hd _ hp with h1 | h1
    · exact ⟨t, ht, by rw [h, hq _ hp, h1]⟩
    · exact ⟨-t, by rwa [abs_neg], by rw [h, hq _ hp, h1]; push_cast; ring⟩

/-- Two strips whose centre lines are farther apart than the sum of their half-widths are
disjoint. -/
theorem disjoint_strip {q d q' d' : ℝ → ℂ} {J : Set ℝ}
    (h : ∀ y ∈ J, ‖d y‖ + ‖d' y‖ < ‖q y - q' y‖) :
    Disjoint (strip q d ∩ slab J) (strip q' d' ∩ slab J) := by
  rw [Set.disjoint_left]
  rintro p ⟨⟨t, ht, htp⟩, hJ⟩ ⟨⟨t', ht', htp'⟩, -⟩
  have h1 : ‖(t : ℂ) * d (p 0)‖ ≤ ‖d (p 0)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  have h2 : ‖(t' : ℂ) * d' (p 0)‖ ≤ ‖d' (p 0)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht'
  have h3 : q (p 0) - q' (p 0) = t' * d' (p 0) - t * d (p 0) := by
    have := htp.symm.trans htp'
    linear_combination this
  have h4 : ‖q (p 0) - q' (p 0)‖ ≤ ‖(t' : ℂ) * d' (p 0)‖ + ‖(t : ℂ) * d (p 0)‖ := by
    rw [h3]
    exact norm_sub_le _ _
  linarith [h _ hJ]

/-- The map `(y, z) ↦ (y₀ + y, z₀ + a z)` of `ℝ³`: a translation of the height and a similarity
of the cross-section. -/
def aff (y₀ : ℝ) (z₀ a : ℂ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  pt (y₀ + p 0) (z₀ + a * cx p)

/-- The map `aff y₀ z₀ a` translates the heights by `y₀`. -/
@[simp]
theorem aff_apply_zero (y₀ : ℝ) (z₀ a : ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    aff y₀ z₀ a p 0 = y₀ + p 0 := rfl

/-- The map `aff y₀ z₀ a` acts on the cross-section coordinate by `z ↦ z₀ + a z`. -/
@[simp]
theorem cx_aff (y₀ : ℝ) (z₀ a : ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    cx (aff y₀ z₀ a p) = z₀ + a * cx p := rfl

/-- The inverse of the map `aff y₀ z₀ a`, for `a ≠ 0`. -/
theorem aff_aff_inv {y₀ : ℝ} {z₀ a : ℂ} (ha : a ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    aff y₀ z₀ a (aff (-y₀) (-(a⁻¹ * z₀)) a⁻¹ p) = p := by
  rw [ext_iff]
  refine ⟨by simp, ?_⟩
  simp only [cx_aff]
  field_simp
  ring

/-- The map `aff (-y₀) (-(a⁻¹ z₀)) a⁻¹` undoes the map `aff y₀ z₀ a`, for `a ≠ 0`. -/
theorem aff_inv_aff {y₀ : ℝ} {z₀ a : ℂ} (ha : a ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    aff (-y₀) (-(a⁻¹ * z₀)) a⁻¹ (aff y₀ z₀ a p) = p := by
  rw [ext_iff]
  refine ⟨by simp, ?_⟩
  simp only [cx_aff]
  field_simp
  ring

/-- The map `aff y₀ z₀ a` is injective, for `a ≠ 0`. -/
theorem aff_injective {y₀ : ℝ} {z₀ a : ℂ} (ha : a ≠ 0) : Function.Injective (aff y₀ z₀ a) :=
  Function.LeftInverse.injective (aff_inv_aff ha)

/-- The image of a strip under the map `aff y₀ z₀ a`. -/
theorem aff_image_strip {y₀ : ℝ} {z₀ a : ℂ} (ha : a ≠ 0) (q d : ℝ → ℂ) :
    aff y₀ z₀ a '' strip q d =
      strip (fun y => z₀ + a * q (y - y₀)) fun y => a * d (y - y₀) := by
  ext p
  constructor
  · rintro ⟨p', ⟨t, ht, htp⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    simp only [cx_aff, aff_apply_zero, add_sub_cancel_left, htp]
    ring
  · rintro ⟨t, ht, htp⟩
    refine ⟨aff (-y₀) (-(a⁻¹ * z₀)) a⁻¹ p, ⟨t, ht, ?_⟩, aff_aff_inv ha p⟩
    simp only [cx_aff, aff_apply_zero, htp]
    rw [show -y₀ + p 0 = p 0 - y₀ by ring]
    field_simp
    ring

/-- The image of a strip under a twist about the first axis. -/
theorem axisTwist_image_strip (θ : ℝ → ℝ) (q d : ℝ → ℂ) :
    Surface.axisTwist θ '' strip q d =
      strip (fun y => exp (θ y * I) * q y) fun y => exp (θ y * I) * d y := by
  ext p
  constructor
  · rintro ⟨p', ⟨t, ht, htp⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [axisTwist_eq]
    simp only [cx_pt, pt_apply_zero, htp]
    ring
  · rintro ⟨t, ht, htp⟩
    refine ⟨Surface.axisTwist (fun y => -θ y) p, ⟨t, ht, ?_⟩,
      Surface.axisTwist_axisTwist_neg θ p⟩
    rw [axisTwist_eq]
    simp only [cx_pt, pt_apply_zero, htp]
    have h1 : exp (((-θ (p 0) : ℝ) : ℂ) * I) * exp (θ (p 0) * I) = 1 := by
      rw [← Complex.exp_add]
      push_cast
      rw [show -(θ (p 0) : ℂ) * I + θ (p 0) * I = 0 by ring, Complex.exp_zero]
    linear_combination (q (p 0) + t * d (p 0)) * h1

end Skein.StripTube
