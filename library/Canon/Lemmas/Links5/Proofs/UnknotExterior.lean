/-
The two homeomorphisms from the exterior of the unknot to the solid torus.
-/
import Canon.Lemmas.Manifold3.UnknotExterior
import Canon.Published5.UnknotExterior

/-!
# The exterior of the unknot as a solid torus, in two ways

With complex coordinates `z` and `w` of the 3-sphere, the exterior of the unknot `w = 0` is the set
of the points with `|w|² ≥ 1/2`.  `Published5.unknotExteriorHomeomorph` sends `(z, w)` to
`(z / |w|, w / |w|)`, and `Manifold3.UnknotExterior.homeomorph` sends it to `(√2 z, w / |w|)`.
The first is the second followed by the radial map `a ↦ a / √(2 - |a|²)` of the disc, which keeps
every point of its rim.

## Main definitions

* `Links5.discStretch`: the radial map of the disc.

## Main results

* `Links5.unknotExterior_eq`: the exterior is the same set.
* `Links5.unknotExteriorHomeomorph_eq`: the homeomorphisms differ by the radial map.
* `Links5.unknotExteriorHomeomorph_eq_of_mem_boundary`: they agree on the boundary torus.
-/

open Metric Manifold3 Surgery.Unknot

namespace Links5

/-- The second complex coordinate has the length `√(x₂² + x₃²)`. -/
theorem norm_wCoord (x : EuclideanSpace ℝ (Fin 4)) : ‖Published5.wCoord x‖ = rad x := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
  rw [Real.sq_sqrt (by positivity), norm_sq_complex]
  simp [Published5.wCoord]

/-- The exterior of the unknot is the same set in both presentations. -/
theorem unknotExterior_eq : Published5.unknotExterior = UnknotExterior.carrier := by
  ext x
  have h : x ∈ Published5.unknotExterior ↔ 1 / 2 ≤ ‖Published5.wCoord x‖ ^ 2 := not_lt (α := ℝ)
  rw [h, norm_wCoord, rad_sq]
  rfl

/-- The radial map `a ↦ a / √(2 - |a|²)` of the disc. -/
noncomputable def discStretch (a : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨a / √(2 - ‖(a : ℂ)‖ ^ 2), by
    have h := mem_closedBall_zero_iff.1 a.2
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg
      (Real.sqrt_nonneg _)]
    refine div_le_one_of_le₀ (h.trans (Real.one_le_sqrt.2 ?_)) (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg (a : ℂ)]⟩

/-- The radial map keeps the points of the rim. -/
theorem discStretch_of_norm_eq_one {a : closedBall (0 : ℂ) 1} (h : ‖(a : ℂ)‖ = 1) :
    discStretch a = a := by
  apply Subtype.ext
  simp only [discStretch, h]
  norm_num

/-- **The two homeomorphisms differ by the radial map of the disc.** -/
theorem unknotExteriorHomeomorph_eq (x : Published5.unknotExterior) :
    Published5.unknotExteriorHomeomorph x = Prod.map discStretch id
      (UnknotExterior.homeomorph (Homeomorph.setCongr unknotExterior_eq x)) := by
  have hw := norm_wCoord x.1.1
  have h0 := Published5.norm_wCoord_pos x
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show Published5.zCoord x.1 / (‖Published5.wCoord x.1‖ : ℂ) =
      (⟨√2 * x.1.1 0, √2 * x.1.1 1⟩ : ℂ) / (√(2 - ‖(⟨√2 * x.1.1 0, √2 * x.1.1 1⟩ : ℂ)‖ ^ 2) : ℝ)
    have e : (⟨√2 * x.1.1 0, √2 * x.1.1 1⟩ : ℂ) = (√2 : ℝ) * Published5.zCoord x.1 := by
      apply Complex.ext <;> simp [Published5.zCoord]
    have h1 := Published5.norm_sq_add_norm_sq x.1
    have h2 : √(2 - ‖(√2 : ℝ) * Published5.zCoord x.1‖ ^ 2) = √2 * ‖Published5.wCoord x.1‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
        Real.sq_sqrt zero_le_two, Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity)]
      nlinarith [Real.mul_self_sqrt (zero_le_two (α := ℝ))]
    rw [e, h2, Complex.ofReal_mul, mul_div_mul_left]
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pos)
  · show Published5.wCoord x.1 / (‖Published5.wCoord x.1‖ : ℂ) =
      (⟨x.1.1 2 / rad x.1.1, x.1.1 3 / rad x.1.1⟩ : ℂ)
    rw [hw]
    apply Complex.ext <;> simp [Published5.wCoord]

/-- The two homeomorphisms agree on the boundary torus. -/
theorem unknotExteriorHomeomorph_eq_of_mem_boundary {x : Published5.unknotExterior}
    (hx : Homeomorph.setCongr unknotExterior_eq x ∈ UnknotExterior.boundary) :
    Published5.unknotExteriorHomeomorph x =
      UnknotExterior.homeomorph (Homeomorph.setCongr unknotExterior_eq x) := by
  rw [unknotExteriorHomeomorph_eq]
  exact Prod.ext (discStretch_of_norm_eq_one
    ((UnknotExterior.toSolidTorus_mem_boundary_iff _).2 hx)) rfl

end Links5
