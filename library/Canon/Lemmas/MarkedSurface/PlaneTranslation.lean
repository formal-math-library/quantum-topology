/-
The translation isotopies of the plane.
-/
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment

/-!
# Translations of the plane as isotopies

The translations `z ↦ z + t * b`, for `0 ≤ t ≤ 1`, form an isotopy of the plane `ℂ` from the
identity to the translation by `b`.  It fixes no point unless `b = 0`, so it is an isotopy of
the marked plane only when there are no marked points.  A translation carries round circles to
round circles and segments to segments, and a circle of radius `1` determines its centre.
-/

namespace MarkedSurface

/-- For every complex number `b` there is an isotopy of the plane that ends at the translation
`z ↦ z + b`: the maps `z ↦ z + t * b`, jointly continuous in `t` and `z`, the identity at
`t = 0`. -/
theorem exists_isotopy_plane_add (b : ℂ) :
    ∃ h : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun x : unitInterval × ℂ => h x.1 x.2) ∧
      h 0 = Homeomorph.refl ℂ ∧ ∀ z : ℂ, h 1 z = z + b := by
  refine ⟨fun t => Homeomorph.addRight (((t : ℝ) : ℂ) * b), ?_, ?_, ?_⟩
  · change Continuous fun x : unitInterval × ℂ => x.2 + (((x.1 : ℝ) : ℂ) * b)
    fun_prop
  · ext z
    simp
  · intro z
    simp

/-- The image of a subset of the plane under the end of the translation isotopy is its
translate. -/
theorem image_add_sphere (a b : ℂ) (r : ℝ) :
    (fun z : ℂ => z + b) '' Metric.sphere a r = Metric.sphere (a + b) r := by
  ext z
  simp only [Set.mem_image, mem_sphere_iff_norm]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [add_sub_add_right_eq_sub]
  · intro hz
    exact ⟨z - b, by rwa [sub_sub, add_comm b a], sub_add_cancel z b⟩

/-- A circle of radius `1` in the plane determines its centre. -/
theorem sphere_one_injective {a b : ℂ} (h : Metric.sphere a 1 = Metric.sphere b 1) : a = b := by
  have h1 : a + 1 ∈ Metric.sphere b 1 := h ▸ (by simp)
  have h2 : a - 1 ∈ Metric.sphere b 1 := h ▸ (by simp)
  rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
    Complex.normSq_apply] at h1 h2
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im,
    Complex.one_im, add_zero, sub_zero] at h1 h2
  have hre : a.re = b.re := by nlinarith
  have him : a.im = b.im := by
    rw [hre] at h1
    have : (a.im - b.im) * (a.im - b.im) = 0 := by nlinarith
    exact sub_eq_zero.1 (mul_self_eq_zero.1 this)
  exact Complex.ext hre him

/-- The image of a segment of the plane under a translation is the segment between the
translated end points. -/
theorem image_add_segment (a c b : ℂ) :
    (fun z : ℂ => z + b) '' segment ℝ a c = segment ℝ (a + b) (c + b) := by
  have e : (fun z : ℂ => z + b) = fun z => b + z := funext fun z => add_comm z b
  rw [e, segment_translate_image, add_comm b a, add_comm b c]

end MarkedSurface
