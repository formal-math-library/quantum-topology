/-
An annular neighbourhood of the unit circle of the plane.
-/
import Canon.MarkedSurface.LoopBracelet
import Mathlib.Topology.Separation.Hausdorff

/-!
# An annulus of the plane

The map `(a, t) ↦ (1 + t / 2) a` of `Circle × ℝ` to the plane embeds the annulus
`Circle × [-1, 1]` as the annulus `1/2 ≤ |z| ≤ 3/2` around the unit circle.

* `MarkedSurface.planeAnnulus`: the map.
* `MarkedSurface.isEmbedding_planeAnnulus`, `MarkedSurface.isOpen_image_planeAnnulus`,
  `MarkedSurface.image_planeAnnulus_core`: it embeds the closed annulus, maps the open annulus
  onto an open set, and maps the core `Circle × {0}` onto the unit circle.
* `MarkedSurface.zero_notMem_image_planeAnnulus`: the origin is not in the annulus.
* `MarkedSurface.isAnnularNeighbourhood_planeAnnulus`: the annulus is an annular neighbourhood
  of the unit circle when no point other than the origin is marked.
-/

open Set Topology

namespace MarkedSurface

/-- The map `(a, t) ↦ (1 + t / 2) a` of `Circle × ℝ` to the plane. -/
noncomputable def planeAnnulus (q : Circle × ℝ) : ℂ := ((1 + q.2 / 2 : ℝ) : ℂ) * (q.1 : ℂ)

/-- The distance to the origin of a point of the annulus. -/
theorem norm_planeAnnulus {q : Circle × ℝ} (hq : q.2 ∈ Icc (-1 : ℝ) 1) :
    ‖planeAnnulus q‖ = 1 + q.2 / 2 := by
  rw [planeAnnulus, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [hq.1])]

/-- Every point of the plane other than the origin is the image of the point of the circle with
the same direction at the height given by its distance to the origin. -/
theorem planeAnnulus_exp_arg (z : ℂ) :
    planeAnnulus (Circle.exp z.arg, 2 * (‖z‖ - 1)) = z := by
  rw [planeAnnulus, Circle.coe_exp]
  have h : (1 + 2 * (‖z‖ - 1) / 2 : ℝ) = ‖z‖ := by ring
  rw [h]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- The closed annulus `Circle × [-1, 1]` is embedded in the plane. -/
theorem isEmbedding_planeAnnulus :
    IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict planeAnnulus) := by
  have hcomp : CompactSpace ↥((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
  have hcont : Continuous planeAnnulus := by
    unfold planeAnnulus
    fun_prop
  refine (Continuous.isClosedEmbedding (hcont.comp continuous_subtype_val) ?_).isEmbedding
  rintro ⟨q, hq⟩ ⟨q', hq'⟩ h
  have h' : planeAnnulus q = planeAnnulus q' := h
  have h2 : q.2 = q'.2 := by
    have hn : ‖planeAnnulus q‖ = ‖planeAnnulus q'‖ := by rw [h']
    rw [norm_planeAnnulus hq.2, norm_planeAnnulus hq'.2] at hn
    linarith
  have h1 : q.1 = q'.1 := by
    have hne : ((1 + q'.2 / 2 : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 1 + q'.2 / 2 := by linarith [hq'.2.1]
      exact_mod_cast this.ne'
    unfold planeAnnulus at h'
    rw [h2] at h'
    exact Circle.ext (mul_left_cancel₀ hne h')
  exact Subtype.ext (Prod.ext h1 h2)

/-- The image of the open annulus `Circle × (-1, 1)` is open in the plane. -/
theorem isOpen_image_planeAnnulus : IsOpen (planeAnnulus '' univ ×ˢ Ioo (-1 : ℝ) 1) := by
  have h : planeAnnulus '' univ ×ˢ Ioo (-1 : ℝ) 1 = {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3 / 2} := by
    ext z
    constructor
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      change 1 / 2 < ‖planeAnnulus q‖ ∧ ‖planeAnnulus q‖ < 3 / 2
      rw [norm_planeAnnulus (Ioo_subset_Icc_self hq)]
      constructor <;> linarith [hq.1, hq.2]
    · rintro ⟨h1, h2⟩
      exact ⟨_, ⟨mem_univ _, by constructor <;> linarith⟩, planeAnnulus_exp_arg z⟩
  rw [h]
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

/-- The core of the annulus is the unit circle. -/
theorem image_planeAnnulus_core :
    planeAnnulus '' univ ×ˢ {0} = Metric.sphere (0 : ℂ) 1 := by
  ext z
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨q, ⟨-, hq⟩, rfl⟩
    have hq0 : q.2 = 0 := hq
    rw [norm_planeAnnulus (by rw [hq0]; simp), hq0]
    simp
  · intro h
    refine ⟨(Circle.exp z.arg, 0), ⟨mem_univ _, rfl⟩, ?_⟩
    have h' := planeAnnulus_exp_arg z
    rwa [h, sub_self, mul_zero] at h'

/-- The origin does not lie in the annulus. -/
theorem zero_notMem_image_planeAnnulus :
    (0 : ℂ) ∉ planeAnnulus '' univ ×ˢ Icc (-1 : ℝ) 1 := by
  rintro ⟨q, ⟨-, hq⟩, h⟩
  have hn := norm_planeAnnulus hq
  rw [h, norm_zero] at hn
  linarith [hq.1]

/-- The annulus `1/2 ≤ |z| ≤ 3/2` is an annular neighbourhood of the unit circle of the plane,
when no point other than the origin is marked. -/
theorem isAnnularNeighbourhood_planeAnnulus {M : Set ℂ} (hM : M ⊆ {0}) :
    IsAnnularNeighbourhood M (Metric.sphere (0 : ℂ) 1) planeAnnulus :=
  ⟨isEmbedding_planeAnnulus, isOpen_image_planeAnnulus,
    disjoint_left.2 fun _ hz hzM => zero_notMem_image_planeAnnulus (hM hzM ▸ hz),
    image_planeAnnulus_core⟩

end MarkedSurface
