/-
A plane annulus on the Heegaard torus of the product of the 2-sphere and the circle.
-/
import Canon.Lemmas.Manifold3.SphereCircleEquator

/-!
# A plane annulus on the Heegaard torus of the product of the 2-sphere and the circle

The Heegaard torus of the product of the 2-sphere and the circle is the product of the equator
of the sphere and the circle.  The closed annulus `1 / 4 ≤ ‖z‖ ≤ 3` of the complex plane is
mapped onto the half of this torus that lies over the right half `0 ≤ re ψ` of the circle: the
direction of `z` gives the point of the equator, and the norm of `z` gives the height `im ψ`
of the point `ψ` of the circle, through an increasing polynomial.  The inverse map is a
polynomial map, defined on the whole space.

## Main definitions and results

* `Manifold3.SphereCircle.radius`, `Manifold3.SphereCircle.height`: the norm as a function of
  the height, and the height as a function of the norm.
* `Manifold3.SphereCircle.annulusMap`: the map from the plane annulus to the torus.
* `Manifold3.SphereCircle.annulusInv`: its inverse, a continuous map on the whole space.
* `Manifold3.SphereCircle.annulusInv_annulusMap`,
  `Manifold3.SphereCircle.annulusMap_annulusInv`: the two maps are inverse to each other,
  between the closed annulus and the half of the torus over the right half of the circle.
* `Manifold3.SphereCircle.mirror`: the reflection of the circle factor that exchanges the two
  halves of the torus.
-/

noncomputable section

namespace Manifold3

namespace SphereCircle

open Set Metric Topology

/-! ### The norm and the height -/

/-- The norm of the points of the annulus that are sent to the height `y`. -/
def radius (y : ℝ) : ℝ := 1 + 11 / 8 * y + 5 / 8 * y ^ 2

/-- The height to which the points of norm `t` of the annulus are sent. -/
def height (t : ℝ) : ℝ := (√(160 * t - 39) - 11) / 10

/-- The norm at the height of the norm `t` is `t`. -/
theorem radius_height {t : ℝ} (ht : 1 / 4 ≤ t) : radius (height t) = t := by
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 160 * t - 39)
  have h : radius (height t) = (√(160 * t - 39) ^ 2 + 39) / 160 := by
    unfold radius height
    ring
  rw [h, hs]
  ring

/-- The height of the norm at the height `y` is `y`. -/
theorem height_radius {y : ℝ} (hy : -1 ≤ y) : height (radius y) = y := by
  have h : 160 * radius y - 39 = (11 + 10 * y) ^ 2 := by
    unfold radius
    ring
  rw [height, h, Real.sqrt_sq (by linarith)]
  ring

/-- The heights of the norms between `1 / 4` and `3` lie between `-1` and `1`. -/
theorem height_mem_Icc {t : ℝ} (h1 : 1 / 4 ≤ t) (h3 : t ≤ 3) : height t ∈ Icc (-1 : ℝ) 1 := by
  have hs1 : 1 ≤ √(160 * t - 39) := by
    rw [Real.one_le_sqrt]
    linarith
  have hs2 : √(160 * t - 39) ≤ 21 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  unfold height
  constructor <;> linarith

/-- The norms at the heights between `-1` and `1` lie between `1 / 4` and `3`. -/
theorem radius_mem_Icc {y : ℝ} (h1 : -1 ≤ y) (h2 : y ≤ 1) : radius y ∈ Icc (1 / 4 : ℝ) 3 := by
  unfold radius
  constructor <;> nlinarith

/-- The height is a continuous function of the norm. -/
theorem continuous_height : Continuous height := by
  unfold height
  fun_prop

/-- The height `-1` belongs to the norm `1 / 4` only. -/
theorem height_eq_neg_one_iff {t : ℝ} (ht : 1 / 4 ≤ t) : height t = -1 ↔ t = 1 / 4 := by
  constructor
  · intro h
    rw [← radius_height ht, h]
    norm_num [radius]
  · rintro rfl
    rw [show (1 / 4 : ℝ) = radius (-1) by norm_num [radius], height_radius le_rfl]

/-- The height `1` belongs to the norm `3` only. -/
theorem height_eq_one_iff {t : ℝ} (ht : 1 / 4 ≤ t) : height t = 1 ↔ t = 3 := by
  constructor
  · intro h
    rw [← radius_height ht, h]
    norm_num [radius]
  · rintro rfl
    rw [show (3 : ℝ) = radius 1 by norm_num [radius], height_radius (by norm_num)]

/-! ### The direction of a complex number -/

/-- The direction `z / ‖z‖` of a complex number, as a point of the circle; the direction of `0`
is `1`. -/
def dir (z : ℂ) : Circle := Circle.exp (Complex.arg z)

/-- A complex number is its norm times its direction. -/
theorem norm_mul_dir (z : ℂ) : (‖z‖ : ℂ) * (dir z : ℂ) = z := by
  rw [dir, Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- The direction of a non-zero complex number `z` is `z / ‖z‖`. -/
theorem coe_dir {z : ℂ} (hz : z ≠ 0) : (dir z : ℂ) = z / ‖z‖ := by
  rw [eq_div_iff (by simpa using hz), mul_comm]
  exact norm_mul_dir z

/-- The direction of a positive multiple of a point of the circle is that point. -/
theorem dir_mul_coe {r : ℝ} (hr : 0 < r) (u : Circle) : dir ((r : ℂ) * (u : ℂ)) = u := by
  have h0 : (r : ℂ) * (u : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero u)
  refine Circle.ext ?_
  rw [coe_dir h0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe,
    mul_one, mul_div_assoc, mul_comm, div_mul_cancel₀]
  exact Complex.ofReal_ne_zero.2 hr.ne'

/-- The direction is continuous off `0`. -/
theorem continuousOn_dir : ContinuousOn dir {0}ᶜ := by
  refine Circle.isEmbedding_coe.continuousOn_iff.2 ?_
  have h : ContinuousOn (fun z : ℂ => z / (‖z‖ : ℂ)) {0}ᶜ :=
    continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      fun z hz => by simpa using hz
  exact h.congr fun z hz => coe_dir hz

/-! ### The annulus and its inverse -/

/-- The map from the annulus `1 / 4 ≤ ‖z‖ ≤ 3` of the plane to the Heegaard torus: the point of
the equator in the direction of `z`, over the point of the right half of the circle at the
height of `‖z‖`. -/
def annulusMap (z : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  equator (Circle.exp (Real.arcsin (height ‖z‖))) (dir z)

/-- The inverse of the annulus map, as a map on the whole space: the complex number formed by
the first two coordinates of the point of the sphere, times the norm that belongs to the height
of the point of the circle. -/
def annulusInv (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) : ℂ :=
  (radius (p.2 : ℂ).im : ℂ) *
    ⟨(p.1 : EuclideanSpace ℝ (Fin 3)) 0, (p.1 : EuclideanSpace ℝ (Fin 3)) 1⟩

/-- The annulus lies on the Heegaard torus. -/
theorem annulusMap_mem (z : ℂ) : annulusMap z ∈ lower ∩ upper :=
  equator_mem _ _

/-- The point of the circle under a point of the annulus. -/
theorem annulusMap_snd (z : ℂ) :
    (annulusMap z).2 = Circle.exp (Real.arcsin (height ‖z‖)) := rfl

/-- The point of the circle under a point of the annulus lies in the right half. -/
theorem re_annulusMap_snd_nonneg (z : ℂ) : 0 ≤ ((annulusMap z).2 : ℂ).re := by
  rw [annulusMap_snd, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  exact Real.cos_arcsin_nonneg _

/-- The height of the point of the circle under a point of the annulus. -/
theorem im_annulusMap_snd {z : ℂ} (h1 : 1 / 4 ≤ ‖z‖) (h3 : ‖z‖ ≤ 3) :
    ((annulusMap z).2 : ℂ).im = height ‖z‖ := by
  rw [annulusMap_snd, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
    Real.sin_arcsin (height_mem_Icc h1 h3).1 (height_mem_Icc h1 h3).2]

/-- The point of the circle under a point of the open annulus lies in the open right half. -/
theorem re_annulusMap_snd_pos {z : ℂ} (h1 : 1 / 4 < ‖z‖) (h3 : ‖z‖ < 3) :
    0 < ((annulusMap z).2 : ℂ).re := by
  have hy := height_mem_Icc h1.le h3.le
  have hy1 : height ‖z‖ ≠ -1 := fun h => h1.ne' ((height_eq_neg_one_iff h1.le).1 h)
  have hy2 : height ‖z‖ ≠ 1 := fun h => h3.ne ((height_eq_one_iff h1.le).1 h)
  rw [annulusMap_snd, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]
  refine Real.sqrt_pos.2 ?_
  have h4 : -1 < height ‖z‖ := lt_of_le_of_ne hy.1 (Ne.symm hy1)
  have h5 : height ‖z‖ < 1 := lt_of_le_of_ne hy.2 hy2
  nlinarith

/-- The inverse of the annulus map is continuous. -/
theorem continuous_annulusInv : Continuous annulusInv := by
  have h0 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
      (p.1 : EuclideanSpace ℝ (Fin 3)) := continuous_subtype_val.comp continuous_fst
  have hc : ∀ i : Fin 3, Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
      (p.1 : EuclideanSpace ℝ (Fin 3)) i := fun i => (PiLp.continuous_apply 2 _ i).comp h0
  have him : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
      (p.2 : ℂ).im := Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
  have hr : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
      radius (p.2 : ℂ).im := by
    unfold radius
    fun_prop
  have h1 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
      (radius (p.2 : ℂ).im : ℂ) * (((p.1 : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
        ((p.1 : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp hr).mul ((Complex.continuous_ofReal.comp (hc 0)).add
      ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const))
  refine h1.congr fun p => ?_
  rw [annulusInv]
  congr 1
  apply Complex.ext <;> simp

/-- The inverse of the annulus map takes a point of the annulus back to itself. -/
theorem annulusInv_annulusMap {z : ℂ} (h1 : 1 / 4 ≤ ‖z‖) (h3 : ‖z‖ ≤ 3) :
    annulusInv (annulusMap z) = z := by
  have h : (⟨((annulusMap z).1 : EuclideanSpace ℝ (Fin 3)) 0,
      ((annulusMap z).1 : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) = (dir z : ℂ) := by
    rw [annulusMap, coe_equator_fst]
    apply Complex.ext <;> simp
  rw [annulusInv, im_annulusMap_snd h1 h3, radius_height h1, h]
  exact norm_mul_dir z

/-- The inverse of the annulus map takes values in the annulus, on the points of the torus. -/
theorem norm_annulusInv {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hp : p ∈ lower ∩ upper) : ‖annulusInv p‖ = radius (p.2 : ℂ).im := by
  have hy := Complex.abs_im_le_norm (p.2 : ℂ)
  rw [Circle.norm_coe, abs_le] at hy
  rw [annulusInv, norm_mul, norm_eq_one_of_mem hp, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [(radius_mem_Icc hy.1 hy.2).1])]

/-- The norm of the value of the inverse of the annulus map at a point of the torus lies between
`1 / 4` and `3`. -/
theorem norm_annulusInv_mem_Icc {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hp : p ∈ lower ∩ upper) : ‖annulusInv p‖ ∈ Icc (1 / 4 : ℝ) 3 := by
  have hy := Complex.abs_im_le_norm (p.2 : ℂ)
  rw [Circle.norm_coe, abs_le] at hy
  rw [norm_annulusInv hp]
  exact radius_mem_Icc hy.1 hy.2

/-- A point of the Heegaard torus is the point of the equator over its point of the circle at
its angle. -/
theorem equator_angle {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hp : p ∈ lower ∩ upper) : equator p.2 (angle p) = p := by
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [coe_equator_fst, coe_angle hp]
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact (le_antisymm hp.1 hp.2).symm

/-- The equator over the point `a` of the circle consists of the points of the Heegaard torus
over `a`. -/
theorem mem_range_equator_iff {a : Circle}
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle} :
    p ∈ range (equator a) ↔ p ∈ lower ∩ upper ∧ p.2 = a := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨equator_mem a u, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨angle p, equator_angle hp⟩

/-- The annulus map takes the value of its inverse at a point of the torus over the right half
of the circle back to that point. -/
theorem annulusMap_annulusInv {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hp : p ∈ lower ∩ upper) (h : 0 ≤ (p.2 : ℂ).re) : annulusMap (annulusInv p) = p := by
  have hy := Complex.abs_im_le_norm (p.2 : ℂ)
  rw [Circle.norm_coe, abs_le] at hy
  have hr := radius_mem_Icc hy.1 hy.2
  have hd : dir (annulusInv p) = angle p := by
    have h1 : annulusInv p = (radius (p.2 : ℂ).im : ℂ) * (angle p : ℂ) := by
      rw [annulusInv, coe_angle hp]
    rw [h1]
    exact dir_mul_coe (by linarith [hr.1]) _
  have hψ : Circle.exp (Real.arcsin (height ‖annulusInv p‖)) = p.2 := by
    rw [norm_annulusInv hp, height_radius hy.1]
    refine Circle.ext (Complex.ext ?_ ?_)
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]
      have hsq : (p.2 : ℂ).re ^ 2 + (p.2 : ℂ).im ^ 2 = 1 := by
        have := Circle.normSq_coe p.2
        rw [Complex.normSq_apply] at this
        linarith
      rw [show 1 - (p.2 : ℂ).im ^ 2 = (p.2 : ℂ).re ^ 2 by linarith, Real.sqrt_sq h]
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin hy.1 hy.2]
  rw [annulusMap, hd, hψ]
  exact equator_angle hp

/-- The annulus map is injective on the annulus. -/
theorem annulusMap_injOn : InjOn annulusMap {z : ℂ | 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 3} := by
  intro z hz z' hz' h
  rw [← annulusInv_annulusMap hz.1 hz.2, h, annulusInv_annulusMap hz'.1 hz'.2]

/-- The annulus map is continuous off `0`. -/
theorem continuousOn_annulusMap : ContinuousOn annulusMap {0}ᶜ := by
  have h1 : ContinuousOn (fun z : ℂ => (Circle.exp (Real.arcsin (height ‖z‖)), dir z)) {0}ᶜ :=
    (Circle.exp.continuous.comp (Real.continuous_arcsin.comp
      (continuous_height.comp continuous_norm))).continuousOn.prodMk continuousOn_dir
  exact continuous_equator.comp_continuousOn h1

/-- The annulus map along a continuous family of non-zero complex numbers is continuous. -/
theorem continuous_annulusMap_comp {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) : Continuous fun x => annulusMap (f x) :=
  continuousOn_annulusMap.comp_continuous hf h0

/-- The annulus map on the circle of radius `r` about `0` is an equator. -/
theorem annulusMap_mul_coe {r : ℝ} (hr : 0 < r) (u : Circle) :
    annulusMap ((r : ℂ) * (u : ℂ)) = equator (Circle.exp (Real.arcsin (height r))) u := by
  rw [annulusMap, dir_mul_coe hr, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Circle.norm_coe, mul_one]

/-- The annulus map takes the inner boundary circle of the annulus to the equator over the
lowest point `-i` of the circle. -/
theorem annulusMap_quarter (u : Circle) :
    annulusMap (((1 / 4 : ℝ) : ℂ) * (u : ℂ)) = equator (Circle.exp (-(Real.pi / 2))) u := by
  rw [annulusMap_mul_coe (by norm_num), (height_eq_neg_one_iff le_rfl).2 rfl,
    Real.arcsin_neg_one]

/-- The annulus map takes the outer boundary circle of the annulus to the equator over the
highest point `i` of the circle. -/
theorem annulusMap_three (u : Circle) :
    annulusMap (((3 : ℝ) : ℂ) * (u : ℂ)) = equator (Circle.exp (Real.pi / 2)) u := by
  rw [annulusMap_mul_coe (by norm_num), (height_eq_one_iff (by norm_num)).2 rfl,
    Real.arcsin_one]

/-! ### The other half of the torus -/

/-- The reflection of the circle factor in the imaginary axis, `ψ ↦ -ψ⁻¹`: it exchanges the
halves of the space over the right half and over the left half of the circle. -/
def mirror (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  (p.1, -p.2⁻¹)

/-- The reflection does not change the point of the sphere. -/
theorem mirror_fst (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    (mirror p).1 = p.1 := rfl

/-- The reflection changes the sign of the real part of the point of the circle. -/
theorem re_mirror_snd (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    ((mirror p).2 : ℂ).re = -(p.2 : ℂ).re := by
  simp [mirror]

/-- The reflection keeps the height of the point of the circle. -/
theorem im_mirror_snd (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    ((mirror p).2 : ℂ).im = (p.2 : ℂ).im := by
  simp [mirror]

/-- The reflection is an involution. -/
theorem mirror_mirror (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    mirror (mirror p) = p := by
  refine Prod.ext rfl (Circle.ext (Complex.ext ?_ ?_))
  · rw [re_mirror_snd, re_mirror_snd, neg_neg]
  · rw [im_mirror_snd, im_mirror_snd]

/-- The reflection is continuous. -/
theorem continuous_mirror : Continuous mirror :=
  continuous_fst.prodMk (continuous_snd.inv.neg)

/-- The reflection preserves the Heegaard torus. -/
theorem mirror_mem {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hp : p ∈ lower ∩ upper) : mirror p ∈ lower ∩ upper := hp

/-- The inverse of the annulus map does not see the reflection. -/
theorem annulusInv_mirror (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    annulusInv (mirror p) = annulusInv p := by
  rw [annulusInv, annulusInv, im_mirror_snd, mirror_fst]

/-- A point of the torus over the left half of the circle is the reflection of the point of the
annulus given by the inverse of the annulus map. -/
theorem mirror_annulusMap_annulusInv {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hp : p ∈ lower ∩ upper) (h : (p.2 : ℂ).re ≤ 0) :
    mirror (annulusMap (annulusInv p)) = p := by
  have h1 := annulusMap_annulusInv (mirror_mem hp) (by rw [re_mirror_snd]; linarith)
  rw [annulusInv_mirror] at h1
  rw [h1, mirror_mirror]

end SphereCircle

end Manifold3
