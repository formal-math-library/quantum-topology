import Canon.Lemmas.Surgery.UnknotSolidTorus
import Canon.Published3.Topology.CliffordTorus

/-!
# The exterior of the unknot and the Clifford torus

Proofs about surgery on the unknot of the 3-sphere use the region `x₂² + x₃² ≥ 1/2`, its boundary
torus, and a parametrisation of the region by the solid torus.  The region is the first solid torus
of the official decomposition along the Clifford torus, and its boundary is the Clifford torus.  The
two parametrisations have the same circle coordinate; the disc coordinates differ by a radial
homeomorphism of the disc, which fixes the centre and the boundary circle.

## Main results

* `Published3.Links.range_exterior_eq_cliffordLower`
* `Published3.Links.image_boundaryTorus_eq_cliffordTorus`
* `Published3.Links.exists_cliffordLowerHomeomorph_exteriorHomeo`
-/

open Metric Set

namespace Published3.Links

/-- The squares of the coordinates of a point of the unit sphere add up to one. -/
private theorem sum_sq_eq_one (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + (x.1 2 ^ 2 + x.1 3 ^ 2) = 1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
  simpa [add_assoc] using h

/-- The exterior of the standard tube of the unknot is the first solid torus of the decomposition
of the 3-sphere along the Clifford torus. -/
theorem range_exterior_eq_cliffordLower :
    range (Subtype.val : Surgery.Unknot.Exterior → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      cliffordLower := by
  rw [Subtype.range_coe_subtype]
  ext x
  have h := sum_sq_eq_one x
  show 1 / 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2 ↔ x.1 0 ^ 2 + x.1 1 ^ 2 ≤ 1 / 2
  exact ⟨fun hx => by linarith, fun hx => by linarith⟩

/-- The boundary torus of the exterior of the standard tube of the unknot is the Clifford torus. -/
theorem image_boundaryTorus_eq_cliffordTorus :
    Subtype.val '' Surgery.Unknot.boundaryTorus = cliffordTorus := by
  ext x
  have h := sum_sq_eq_one x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y.1.1 2 ^ 2 + y.1.1 3 ^ 2 = 1 / 2 := hy
    exact ⟨by linarith, hy'⟩
  · exact fun hx => ⟨⟨x, hx.2.ge⟩, hx.2, rfl⟩

/-- The exterior of the standard tube, as it stands in the parametrisation by the solid torus, is
the first solid torus of the decomposition. -/
private theorem exterior_tube_eq_cliffordLower :
    (Knot.SphereTube.tube 0).exterior = cliffordLower := by
  rw [← range_exterior_eq_cliffordLower, Subtype.range_coe_subtype,
    ← Surgery.Unknot.range_cliffordInner_eq_exterior, Surgery.Unknot.range_cliffordInner]

/-- The official parametrisation of the first solid torus, applied to the point that the exterior's
parametrisation gives for `(z, v)`, is the circle coordinate `v` and the disc coordinate
`z / √(2 - |z|²)`. -/
private theorem cliffordLowerHomeomorph_cliffordInner (x : closedBall (0 : ℂ) 1 × Circle)
    (h : Complex.cliffordInner x ∈ cliffordLower) :
    (cliffordLowerHomeomorph ⟨Complex.cliffordInner x, h⟩).1 = x.2 ∧
      ((cliffordLowerHomeomorph ⟨Complex.cliffordInner x, h⟩).2 : ℂ) =
        x.1 / √(2 - ‖(x.1 : ℂ)‖ ^ 2) := by
  set r := Complex.cliffordRadius x.1
  have hr : 0 < r := Complex.cliffordRadius_pos x.1
  have h1 : (((x.1 : ℂ) / (√2 : ℝ)).re + ((x.1 : ℂ) / (√2 : ℝ)).im * Complex.I : ℂ) =
      x.1 / (√2 : ℝ) := Complex.re_add_im _
  have h2 : (((r : ℂ) * x.2).re + ((r : ℂ) * x.2).im * Complex.I : ℂ) = r * x.2 :=
    Complex.re_add_im _
  have h3 : ‖(r : ℂ) * x.2‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have h4 : √(2 - ‖(x.1 : ℂ)‖ ^ 2) = √2 * r := by
    rw [← Real.sqrt_sq hr.le, ← Real.sqrt_mul zero_le_two, Complex.cliffordRadius_sq]
    congr 1
    ring
  constructor
  · refine Circle.ext ?_
    show (((r : ℂ) * x.2).re + ((r : ℂ) * x.2).im * Complex.I : ℂ) /
      ‖(((r : ℂ) * x.2).re + ((r : ℂ) * x.2).im * Complex.I : ℂ)‖ = x.2
    rw [h2, h3, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  · show (((x.1 : ℂ) / (√2 : ℝ)).re + ((x.1 : ℂ) / (√2 : ℝ)).im * Complex.I : ℂ) /
      ‖(((r : ℂ) * x.2).re + ((r : ℂ) * x.2).im * Complex.I : ℂ)‖ = _
    rw [h1, h2, h3, h4, div_div, Complex.ofReal_mul]

/-- The exterior's parametrisation by the solid torus is the official one up to a radial
homeomorphism `z ↦ z / √(2 - |z|²)` of the disc. -/
theorem exists_cliffordLowerHomeomorph_exteriorHomeo :
    ∃ ρ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z, (ρ z : ℂ) = z / √(2 - ‖(z : ℂ)‖ ^ 2)) ∧
      ∀ x, ∃ h : (Surgery.Unknot.exteriorHomeo x).1 ∈ cliffordLower,
        cliffordLowerHomeomorph ⟨Surgery.Unknot.exteriorHomeo x, h⟩ = (x.2, ρ x.1) := by
  let Φ : closedBall (0 : ℂ) 1 × Circle ≃ₜ Circle × closedBall (0 : ℂ) 1 :=
    Surgery.Unknot.exteriorHomeo.trans
      ((Homeomorph.setCongr exterior_tube_eq_cliffordLower).trans cliffordLowerHomeomorph)
  have hΦ : ∀ x, (Φ x).1 = x.2 ∧ ((Φ x).2 : ℂ) = x.1 / √(2 - ‖(x.1 : ℂ)‖ ^ 2) := fun x =>
    cliffordLowerHomeomorph_cliffordInner x _
  have h1 : ∀ x, Φ x = (x.2, (Φ (x.1, 1)).2) := fun x =>
    Prod.ext (hΦ x).1 (Subtype.ext ((hΦ x).2.trans (hΦ (x.1, 1)).2.symm))
  refine ⟨⟨⟨fun z => (Φ (z, 1)).2, fun w => (Φ.symm (1, w)).1, fun z => ?_, fun w => ?_⟩,
    by fun_prop, by fun_prop⟩, fun z => (hΦ (z, 1)).2, fun x =>
      ⟨exterior_tube_eq_cliffordLower.subset (Surgery.Unknot.exteriorHomeo x).2, h1 x⟩⟩
  · have : Φ.symm (1, (Φ (z, 1)).2) = (z, 1) := by rw [Φ.symm_apply_eq, h1 (z, 1)]
    exact congrArg Prod.fst this
  · have h2 := h1 (Φ.symm (1, w))
    rw [Φ.apply_symm_apply] at h2
    exact (congrArg Prod.snd h2).symm

end Published3.Links
