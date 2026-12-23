/-
A small circle and a pair of pants on the Heegaard torus of the product of the 2-sphere and the
circle.
-/
import Canon.Lemmas.Manifold3.SphereCircleAnnulus
import Canon.Lemmas.Manifold3.PantsDegree

/-!
# A pair of pants on the Heegaard torus of the product of the 2-sphere and the circle

The annulus map `Manifold3.SphereCircle.annulusMap` carries the plane annulus `1 / 4 ≤ ‖z‖ ≤ 3`
onto one half of the Heegaard torus of the product of the 2-sphere and the circle.  Its boundary
circles go to the equators over the points `-i` and `i` of the circle, and the circle of radius
`r` about `1` goes to a small circle `hole r` on the torus, which bounds a disc there.  The disc
with two holes, which lies in the annulus, goes to a pair of pants on the torus bounded by the
two equators and the circle `hole (1 / 4)`.

## Main definitions and results

* `Manifold3.SphereCircle.hole r`: the image of the circle of radius `r` about `1`.
* `Manifold3.SphereCircle.mem_range_hole_iff`: the points of this circle, through the inverse of
  the annulus map.
* `Manifold3.SphereCircle.torusPants`: the pair of pants, with
  `Manifold3.SphereCircle.isEmbedding_torusPants` and its three boundary circles
  `Manifold3.SphereCircle.torusPants_image_outer`, `Manifold3.SphereCircle.torusPants_image_zero`
  and `Manifold3.SphereCircle.torusPants_image_one`.
-/

noncomputable section

namespace Manifold3

namespace SphereCircle

open Set Metric Topology

/-! ### The small circle -/

/-- A complex number at distance at most `r` from `1` has norm between `1 - r` and `1 + r`. -/
theorem norm_mem_Icc_of_norm_sub_one_le {z : ℂ} {r : ℝ} (h : ‖z - 1‖ ≤ r) :
    ‖z‖ ∈ Icc (1 - r) (1 + r) := by
  have h1 := norm_sub_norm_le (1 : ℂ) z
  have h2 := norm_add_le (1 : ℂ) (z - 1)
  rw [norm_one, norm_sub_rev] at h1
  rw [norm_one, add_sub_cancel] at h2
  exact ⟨by linarith, by linarith⟩

/-- The distance from `1` of the point `1 + r u`, for a point `u` of the circle. -/
theorem norm_one_add_mul_coe_sub_one {r : ℝ} (hr : 0 ≤ r) (u : Circle) :
    ‖(1 : ℂ) + (r : ℂ) * (u : ℂ) - 1‖ = r := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg hr]

/-- A complex number at distance `r` from `1` is `1 + r u` for the direction `u` in which it is
seen from `1`. -/
theorem eq_one_add_mul_dir {z : ℂ} {r : ℝ} (h : ‖z - 1‖ = r) :
    z = 1 + (r : ℂ) * (dir (z - 1) : ℂ) := by
  rw [← h, norm_mul_dir]
  ring

/-- The image on the Heegaard torus of the circle of radius `r` about `1` of the annulus. -/
def hole (r : ℝ) (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  annulusMap (1 + (r : ℂ) * (u : ℂ))

/-- The small circle lies on the Heegaard torus. -/
theorem hole_mem (r : ℝ) (u : Circle) : hole r u ∈ lower ∩ upper :=
  annulusMap_mem _

/-- The inverse of the annulus map on the small circle. -/
theorem annulusInv_hole {r : ℝ} (hr : 0 ≤ r) (hr' : r < 3 / 4) (u : Circle) :
    annulusInv (hole r u) = 1 + (r : ℂ) * (u : ℂ) := by
  have h := norm_mem_Icc_of_norm_sub_one_le (norm_one_add_mul_coe_sub_one hr u).le
  exact annulusInv_annulusMap (by linarith [h.1]) (by linarith [h.2])

/-- The small circle is a simple closed curve. -/
theorem isEmbedding_hole {r : ℝ} (hr : 0 < r) (hr' : r < 3 / 4) : IsEmbedding (hole r) := by
  have hc : Continuous (hole r) := by
    refine continuous_annulusMap_comp (by fun_prop) fun u h0 => ?_
    have h := norm_mem_Icc_of_norm_sub_one_le (norm_one_add_mul_coe_sub_one hr.le u).le
    rw [h0, norm_zero] at h
    linarith [h.1]
  refine (hc.isClosedEmbedding fun u v h => ?_).isEmbedding
  have h1 : (1 : ℂ) + (r : ℂ) * (u : ℂ) = 1 + (r : ℂ) * (v : ℂ) := by
    rw [← annulusInv_hole hr.le hr' u, h, annulusInv_hole hr.le hr' v]
  exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (add_left_cancel h1))

/-- A point of the annulus is sent to the small circle exactly when it is at distance `r` from
`1`. -/
theorem annulusMap_mem_range_hole_iff {r : ℝ} (hr : 0 ≤ r) (hr' : r < 3 / 4) {z : ℂ}
    (h1 : 1 / 4 ≤ ‖z‖) (h3 : ‖z‖ ≤ 3) : annulusMap z ∈ range (hole r) ↔ ‖z - 1‖ = r := by
  constructor
  · rintro ⟨u, hu⟩
    have h := congrArg annulusInv hu
    rw [annulusInv_hole hr hr', annulusInv_annulusMap h1 h3] at h
    rw [← h]
    exact norm_one_add_mul_coe_sub_one hr u
  · intro h
    exact ⟨dir (z - 1), by rw [hole, ← eq_one_add_mul_dir h]⟩

/-- The points of the small circle, among the points of the Heegaard torus: they lie over the
open right half of the circle, and the inverse of the annulus map sends them to distance `r`
from `1`. -/
theorem mem_range_hole_iff {r : ℝ} (hr : 0 ≤ r) (hr' : r < 3 / 4)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle} (hp : p ∈ lower ∩ upper) :
    p ∈ range (hole r) ↔ 0 < (p.2 : ℂ).re ∧ ‖annulusInv p - 1‖ = r := by
  constructor
  · rintro ⟨u, rfl⟩
    have h := norm_mem_Icc_of_norm_sub_one_le (norm_one_add_mul_coe_sub_one hr u).le
    refine ⟨re_annulusMap_snd_pos (by linarith [h.1]) (by linarith [h.2]), ?_⟩
    rw [annulusInv_hole hr hr']
    exact norm_one_add_mul_coe_sub_one hr u
  · rintro ⟨h0, h⟩
    have hI := norm_annulusInv_mem_Icc hp
    rw [← annulusMap_annulusInv hp h0.le]
    exact (annulusMap_mem_range_hole_iff hr hr' hI.1 hI.2).2 h

/-! ### The pair of pants -/

/-- The pair of pants on the Heegaard torus: the annulus map on the disc with two holes. -/
def torusPants : C(discWithHoles 2, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
  ⟨fun z => annulusMap z,
    continuous_annulusMap_comp continuous_subtype_val ne_zero_of_mem_discWithHoles_two⟩

/-- The pair of pants at a point. -/
theorem torusPants_apply (z : discWithHoles 2) : torusPants z = annulusMap z := rfl

/-- The inverse of the annulus map takes a point of the pair of pants back to its parameter. -/
theorem annulusInv_torusPants (z : discWithHoles 2) : annulusInv (torusPants z) = z :=
  annulusInv_annulusMap (mem_discWithHoles_two_iff.1 z.2).2.1 (mem_discWithHoles_two_iff.1 z.2).1

/-- The pair of pants is embedded. -/
theorem isEmbedding_torusPants : IsEmbedding torusPants := by
  refine IsEmbedding.of_comp torusPants.continuous continuous_annulusInv ?_
  have h : annulusInv ∘ torusPants = Subtype.val := funext annulusInv_torusPants
  rw [h]
  exact IsEmbedding.subtypeVal

/-- The pair of pants lies on the Heegaard torus. -/
theorem range_torusPants_subset : range torusPants ⊆ lower ∩ upper := by
  rintro _ ⟨z, rfl⟩
  exact annulusMap_mem _

/-- The outer boundary circle of the pair of pants is the equator over the point `i` of the
circle. -/
theorem torusPants_image_outer :
    torusPants '' {z | ‖(z : ℂ)‖ = 3} = range (equator (Circle.exp (Real.pi / 2))) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ‖(z : ℂ)‖ = 3 := hz
    refine ⟨dir z, ?_⟩
    rw [← annulusMap_three, torusPants_apply, ← hz', norm_mul_dir]
  · rintro ⟨u, rfl⟩
    refine ⟨pantsOuter u, ?_, annulusMap_three u⟩
    change ‖((3 : ℝ) : ℂ) * (u : ℂ)‖ = 3
    rw [norm_mul, Complex.norm_real, Circle.norm_coe]
    norm_num

/-- The boundary circle of the pair of pants about `0` is the equator over the point `-i` of
the circle. -/
theorem torusPants_image_zero :
    torusPants '' {z | ‖(z : ℂ)‖ = 1 / 4} = range (equator (Circle.exp (-(Real.pi / 2)))) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ‖(z : ℂ)‖ = 1 / 4 := hz
    refine ⟨dir z, ?_⟩
    rw [← annulusMap_quarter, torusPants_apply, ← hz', norm_mul_dir]
  · rintro ⟨u, rfl⟩
    refine ⟨pantsInner₀ u, ?_, annulusMap_quarter u⟩
    change ‖((1 / 4 : ℝ) : ℂ) * (u : ℂ)‖ = 1 / 4
    rw [norm_mul, Complex.norm_real, Circle.norm_coe]
    norm_num

/-- The boundary circle of the pair of pants about `1` is the small circle of radius `1 / 4`. -/
theorem torusPants_image_one :
    torusPants '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} = range (hole (1 / 4)) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ‖(z : ℂ) - 1‖ = 1 / 4 := hz
    obtain ⟨h3, h1, -⟩ := mem_discWithHoles_two_iff.1 z.2
    exact (annulusMap_mem_range_hole_iff (by norm_num) (by norm_num) h1 h3).2 hz'
  · rintro ⟨u, rfl⟩
    refine ⟨pantsInner₁ u, ?_, ?_⟩
    · change ‖(1 : ℂ) + ((1 / 4 : ℝ) : ℂ) * (u : ℂ) - 1‖ = 1 / 4
      exact norm_one_add_mul_coe_sub_one (by norm_num) u
    · rfl

/-- The norm of the complex number `41 / 20`. -/
theorem norm_basepoint : ‖(41 / 20 : ℂ)‖ = 41 / 20 := by
  rw [show (41 / 20 : ℂ) = ((41 / 20 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by norm_num)]

/-- The distance from `1` of the complex number `41 / 20`. -/
theorem norm_basepoint_sub_one : ‖(41 / 20 : ℂ) - 1‖ = 21 / 20 := by
  rw [show (41 / 20 : ℂ) - 1 = ((21 / 20 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (by norm_num)]

/-- The image of the point `41 / 20` of the annulus lies on the pair of pants. -/
theorem annulusMap_mem_range_torusPants : annulusMap (41 / 20) ∈ range torusPants := by
  refine ⟨⟨41 / 20, mem_discWithHoles_two_iff.2 ?_⟩, rfl⟩
  rw [norm_basepoint, norm_basepoint_sub_one]
  norm_num

end SphereCircle

end Manifold3
