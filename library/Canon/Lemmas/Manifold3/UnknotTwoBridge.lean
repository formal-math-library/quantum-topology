/-
An unknot of the 3-sphere that meets the equatorial 2-sphere four times, and the four discs that
push it into that sphere off the two great circles of a diagram with two basepoints.
-/
import Canon.Lemmas.Manifold3.UnknotDiagram
import Canon.Lemmas.Manifold3.PointedEquator
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Manifold3.UnknotTwoBridge.Core

/-!
# An unknot with two bridges and its diagram with one lower and one upper circle

The unit sphere of `ℝ⁴` is split into the hemispheres `0 ≤ x₃` and `x₃ ≤ 0`.  The curve

`t ↦ (cos t · cos d, sin t · cos d, 0, - sin d)`, with `d = cos² t - sin² t = cos 2t`,

is the great circle `(cos t, sin t, 0, 0)` of the equatorial 2-sphere `x₃ = 0`, pushed into the
hemisphere `0 ≤ x₃` over the two arcs around `(0, 1, 0, 0)` and `(0, -1, 0, 0)` and into the
hemisphere `x₃ ≤ 0` over the two arcs around `(1, 0, 0, 0)` and `(-1, 0, 0, 0)`.  It crosses the
equatorial sphere at the four points `(± √2 / 2, ± √2 / 2, 0, 0)`.  The two arcs in the hemisphere
`0 ≤ x₃` bound discs with arcs of the equatorial sphere on which `x₁ ≠ 0`, so these discs miss
the great circle `x₁ = 0`; the two arcs in the other hemisphere bound discs that miss the great
circle `x₀ = 0`.  No such discs exist with the two great circles exchanged.  The two great circles
still form a pointed Heegaard diagram when they are exchanged, since each bounds a disc in either
hemisphere.

All four discs are parametrised by the unit disc of the complex plane, so that the lower half of
the unit circle goes to the arc of the knot and the upper half to the arc of the equatorial
sphere.

## Main definitions

* `Manifold3.UnknotTwoBridge.lower`, `Manifold3.UnknotTwoBridge.upper`: the two hemispheres.
* `Manifold3.UnknotTwoBridge.knot`: the curve, as a knot.
* `Manifold3.UnknotTwoBridge.wPt`, `Manifold3.UnknotTwoBridge.zPt`: the four crossing points.
* `Manifold3.UnknotTwoBridge.lowerDisc`, `Manifold3.UnknotTwoBridge.upperDisc`: the four discs.
-/

noncomputable section

namespace Manifold3

open Set Metric Topology

open scoped Manifold RealInnerProductSpace ContDiff

/-! ### Exchanging the two families of circles -/

section Exchange

variable {M : Type*} [TopologicalSpace M]

/-- If every upper circle of a pointed Heegaard diagram also bounds a disc in the lower
handlebody and every lower circle a disc in the upper handlebody, the two families of circles
may be exchanged. -/
theorem IsPointedHeegaardDiagram.swap_circles [T2Space M] {g k : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w)
    (hβ : ∀ j, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₁ ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ H₂ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = β j u)
    (hα : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₂ ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ H₁ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = α i u) :
    IsPointedHeegaardDiagram g k H₁ H₂ β α w where
  isHeegaardSplitting := h.isHeegaardSplitting
  lower_isEmbedding := h.upper_isEmbedding
  upper_isEmbedding := h.lower_isEmbedding
  lower_subset := h.upper_subset
  upper_subset := h.lower_subset
  lower_disjoint := h.upper_disjoint
  upper_disjoint := h.lower_disjoint
  lower_bounds := hβ
  upper_bounds := hα
  transverse := fun p hp => (h.transverse p ⟨hp.2, hp.1⟩).elim fun _ hc => hc.exists_swap
  basepoint_pos := h.basepoint_pos
  basepoint_injective := h.basepoint_injective
  basepoint_mem := fun i => by
    rw [union_comm]
    exact h.basepoint_mem i
  lower_component := h.upper_component
  upper_component := h.lower_component

end Exchange

namespace UnknotTwoBridge

open UnknotDiagram (rad rad_nonneg sq_rad abs_im_le_rad rad_eq_im_iff rad_eq_neg_im_iff
  continuous_rad re_sq_add_im_sq_le)

/-- Euclidean four-space has dimension `3 + 1`, in the form used by the charts of its unit
sphere. -/
theorem fact_finrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank

/-! ### The hemispheres -/

/-- The hemisphere `0 ≤ x₃` of the unit sphere of `ℝ⁴`, the lower handlebody. -/
def lower : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | 0 ≤ ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫}

/-- The hemisphere `x₃ ≤ 0` of the unit sphere of `ℝ⁴`, the upper handlebody. -/
def upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫ ≤ 0}

/-- The lower hemisphere in coordinates. -/
theorem mem_lower_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ lower ↔ 0 ≤ x.1 3 := by
  simp [lower, EuclideanSpace.inner_single_right]

/-- The upper hemisphere in coordinates. -/
theorem mem_upper_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ upper ↔ x.1 3 ≤ 0 := by
  simp [upper, EuclideanSpace.inner_single_right]

/-- The equatorial sphere in coordinates. -/
theorem mem_lower_inter_upper_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ lower ∩ upper ↔ x.1 3 = 0 := by
  rw [mem_inter_iff, mem_lower_iff, mem_upper_iff]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-! ### Sines and cosines of numbers between `-1` and `1` -/

/-- The cosine of a number between `-1` and `1` is positive. -/
theorem cos_pos_of_abs_le_one {d : ℝ} (hd : |d| ≤ 1) : 0 < Real.cos d := by
  have h := abs_le.1 hd
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

/-- The sine of a number between `-1` and `1` has the sign of the number. -/
theorem sin_nonneg_iff_of_abs_le_one {d : ℝ} (hd : |d| ≤ 1) : 0 ≤ Real.sin d ↔ 0 ≤ d := by
  have h := abs_le.1 hd
  constructor
  · intro hs
    by_contra hneg
    have h1 : 0 < Real.sin (-d) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
    rw [Real.sin_neg] at h1
    linarith
  · intro h0
    exact Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_gt_three])

/-- The sine of a number between `-1` and `1` has the sign of the number. -/
theorem sin_nonpos_iff_of_abs_le_one {d : ℝ} (hd : |d| ≤ 1) : Real.sin d ≤ 0 ↔ d ≤ 0 := by
  have h := sin_nonneg_iff_of_abs_le_one (d := -d) (by rwa [abs_neg])
  rw [Real.sin_neg] at h
  constructor
  · intro hs
    linarith [h.1 (by linarith)]
  · intro h0
    linarith [h.2 (by linarith)]

/-- The difference of the squares of the coordinates of a point of the unit circle lies between
`-1` and `1`. -/
theorem abs_sq_sub_sq_le_one {p q : ℝ} (h : p ^ 2 + q ^ 2 = 1) : |p ^ 2 - q ^ 2| ≤ 1 :=
  abs_le.2 ⟨by nlinarith [sq_nonneg p, sq_nonneg q], by nlinarith [sq_nonneg p, sq_nonneg q]⟩

/-! ### The knot -/

/-- The point of `ℝ⁴` at the parameter `t` of the curve. -/
def knotVec (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2),
    Real.sin t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2), 0,
    -Real.sin (Real.cos t ^ 2 - Real.sin t ^ 2)]

/-- The number `cos² t - sin² t` lies between `-1` and `1`. -/
theorem abs_cos_sq_sub_sin_sq_le_one (t : ℝ) : |Real.cos t ^ 2 - Real.sin t ^ 2| ≤ 1 :=
  abs_sq_sub_sq_le_one (by linarith [Real.sin_sq_add_cos_sq t])

/-- The curve lies on the unit sphere. -/
theorem norm_knotVec (t : ℝ) : ‖knotVec t‖ = 1 := by
  have h : ‖knotVec t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [knotVec, Real.norm_eq_abs, sq_abs]
    simp
    nlinarith [Real.sin_sq_add_cos_sq t,
      Real.sin_sq_add_cos_sq (Real.cos t ^ 2 - Real.sin t ^ 2)]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The curve is smooth. -/
theorem contDiff_knotVec : ContDiff ℝ ∞ knotVec := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · change ContDiff ℝ ∞ fun t : ℝ => Real.cos t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2)
    fun_prop
  · change ContDiff ℝ ∞ fun t : ℝ => Real.sin t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2)
    fun_prop
  · change ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ)
    fun_prop
  · change ContDiff ℝ ∞ fun t : ℝ => -Real.sin (Real.cos t ^ 2 - Real.sin t ^ 2)
    fun_prop

/-- The curve has period `2 π`. -/
theorem knotVec_add_two_pi (t : ℝ) : knotVec (t + 2 * Real.pi) = knotVec t := by
  simp [knotVec]

/-- Two parameters with the same point differ by a multiple of `2 π`. -/
theorem exists_int_of_knotVec_eq {s t : ℝ} (h : knotVec s = knotVec t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.cos s * Real.cos (Real.cos s ^ 2 - Real.sin s ^ 2) =
      Real.cos t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2) :=
    congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 0) h
  have h1 : Real.sin s * Real.cos (Real.cos s ^ 2 - Real.sin s ^ 2) =
      Real.sin t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2) :=
    congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 1) h
  have h3 : -Real.sin (Real.cos s ^ 2 - Real.sin s ^ 2) =
      -Real.sin (Real.cos t ^ 2 - Real.sin t ^ 2) :=
    congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 3) h
  have hd := eq_of_sin_eq_sin (abs_cos_sq_sub_sin_sq_le_one s) (abs_cos_sq_sub_sin_sq_le_one t)
    (neg_injective h3)
  have hc := cos_pos_of_abs_le_one (abs_cos_sq_sub_sin_sq_le_one t)
  rw [hd] at h0 h1
  have hcos : Real.cos s = Real.cos t := mul_right_cancel₀ hc.ne' h0
  have hsin : Real.sin s = Real.sin t := mul_right_cancel₀ hc.ne' h1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  exact ⟨k, by rw [hk]; ring⟩

/-- The velocity of the curve vanishes nowhere. -/
theorem deriv_knotVec_ne_zero (t : ℝ) : deriv knotVec t ≠ 0 := by
  intro h0
  have hdiff : DifferentiableAt ℝ knotVec t :=
    (contDiff_knotVec.differentiable (by simp)).differentiableAt
  have h1 : HasDerivAt knotVec 0 t := h0 ▸ hdiff.hasDerivAt
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (-Real.sin t) • EuclideanSpace.proj 0 + Real.cos t • EuclideanSpace.proj 1
  have h2 : HasDerivAt (fun s => L (knotVec s)) (L 0) t := L.hasFDerivAt.comp_hasDerivAt t h1
  have h3 : (fun s => L (knotVec s)) = fun s : ℝ =>
      Real.cos (Real.cos s ^ 2 - Real.sin s ^ 2) * Real.sin (s - t) := by
    funext s
    change -Real.sin t * (Real.cos s * Real.cos (Real.cos s ^ 2 - Real.sin s ^ 2)) +
      Real.cos t * (Real.sin s * Real.cos (Real.cos s ^ 2 - Real.sin s ^ 2)) = _
    rw [Real.sin_sub]
    ring
  have h4 : DifferentiableAt ℝ (fun s : ℝ => Real.cos (Real.cos s ^ 2 - Real.sin s ^ 2)) t := by
    fun_prop
  have h5 : HasDerivAt (fun s : ℝ => Real.sin (s - t)) 1 t := by
    have := ((hasDerivAt_id t).sub_const t).sin
    simpa using this
  have h6 := h4.hasDerivAt.mul h5
  rw [h3] at h2
  have h7 := h2.unique h6
  simp only [map_zero, sub_self, Real.sin_zero, mul_zero, mul_one, zero_add] at h7
  exact (cos_pos_of_abs_le_one (abs_cos_sq_sub_sin_sq_le_one t)).ne' h7.symm

/-- The curve `t ↦ (cos t · cos d, sin t · cos d, 0, - sin d)`, with `d = cos² t - sin² t`, as a
knot in the 3-sphere. -/
def knot : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 where
  toFun _ t := ⟨knotVec t, mem_sphere_zero_iff_norm.2 (norm_knotVec t)⟩
  contMDiff' _ := Manifold.contMDiff_sphere_of_contDiff contDiff_knotVec _
  periodic' _ t := Subtype.ext (knotVec_add_two_pi t)
  mfderiv_ne_zero' _ t :=
    Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero
      ((Manifold.contMDiff_sphere_of_contDiff contDiff_knotVec _).mdifferentiableAt (by simp))
      (deriv_knotVec_ne_zero t)
  injective' i j s t h :=
    ⟨Subsingleton.elim _ _, exists_int_of_knotVec_eq (congrArg Subtype.val h)⟩

/-- The point of `ℝ⁴` at the parameter `t` of the knot. -/
theorem coe_knot (i : Fin 1) (t : ℝ) :
    ((knot i t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      knotVec t := rfl

/-- The last coordinate of the knot. -/
theorem knot_three (i : Fin 1) (t : ℝ) :
    (knot i t).1 3 = -Real.sin (Real.cos t ^ 2 - Real.sin t ^ 2) := rfl

/-- The knot is in the lower hemisphere at the parameters with `cos² t ≤ sin² t`. -/
theorem knot_mem_lower_iff (i : Fin 1) (t : ℝ) :
    knot i t ∈ lower ↔ Real.cos t ^ 2 - Real.sin t ^ 2 ≤ 0 := by
  rw [mem_lower_iff, knot_three, neg_nonneg,
    sin_nonpos_iff_of_abs_le_one (abs_cos_sq_sub_sin_sq_le_one t)]

/-- The knot is in the upper hemisphere at the parameters with `sin² t ≤ cos² t`. -/
theorem knot_mem_upper_iff (i : Fin 1) (t : ℝ) :
    knot i t ∈ upper ↔ 0 ≤ Real.cos t ^ 2 - Real.sin t ^ 2 := by
  rw [mem_upper_iff, knot_three, neg_nonpos,
    sin_nonneg_iff_of_abs_le_one (abs_cos_sq_sub_sin_sq_le_one t)]

/-! ### The base disc -/

/-- The angle by which the point `x` of the unit disc is lifted off the equatorial sphere: zero on
the upper half of the unit circle, and `1 - (re x)²` on the lower half. -/
def tilt (x : ℂ) : ℝ :=
  rad x * (rad x - x.im) / 2

/-- The first horizontal coordinate at the point `x` of the unit disc. -/
def hor (x : ℂ) : ℝ :=
  x.re / √2

/-- The second horizontal coordinate at the point `x` of the unit disc. -/
def ver (x : ℂ) : ℝ :=
  √(1 - x.re ^ 2 / 2)

/-- The real part of a point of the unit disc. -/
theorem re_sq_le_one {x : ℂ} (hx : ‖x‖ ≤ 1) : x.re ^ 2 ≤ 1 := by
  nlinarith [re_sq_add_im_sq_le hx, sq_nonneg x.im]

/-- The half-width at a point of the unit disc is at most one. -/
theorem rad_le_one {x : ℂ} (hx : ‖x‖ ≤ 1) : rad x ≤ 1 := by
  nlinarith [sq_rad hx, rad_nonneg x, sq_nonneg x.re]

/-- The tilt is not negative. -/
theorem tilt_nonneg {x : ℂ} (hx : ‖x‖ ≤ 1) : 0 ≤ tilt x := by
  have h1 := rad_nonneg x
  have h2 := (abs_le.1 (abs_im_le_rad hx)).2
  unfold tilt
  nlinarith

/-- The tilt is at most one. -/
theorem tilt_le_one {x : ℂ} (hx : ‖x‖ ≤ 1) : tilt x ≤ 1 := by
  have h1 := rad_nonneg x
  have h2 := (abs_le.1 (abs_im_le_rad hx)).1
  have h3 := rad_le_one hx
  unfold tilt
  nlinarith

/-- The tilt lies between `-1` and `1`. -/
theorem abs_tilt_le_one {x : ℂ} (hx : ‖x‖ ≤ 1) : |tilt x| ≤ 1 :=
  abs_le.2 ⟨by linarith [tilt_nonneg hx], tilt_le_one hx⟩

/-- The tilt vanishes exactly on the upper half of the unit circle. -/
theorem tilt_eq_zero_iff {x : ℂ} (hx : ‖x‖ ≤ 1) : tilt x = 0 ↔ ‖x‖ = 1 ∧ 0 ≤ x.im := by
  rw [← rad_eq_im_iff hx]
  have h1 := rad_nonneg x
  have h2 := abs_le.1 (abs_im_le_rad hx)
  unfold tilt
  constructor
  · intro h
    have h3 : rad x * (rad x - x.im) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rw [h4] at h2
      linarith [h2.1, h2.2]
    · linarith
  · intro h
    rw [h]
    ring

/-- The tilt is `1 - (re x)²` exactly on the lower half of the unit circle. -/
theorem tilt_eq_iff {x : ℂ} (hx : ‖x‖ ≤ 1) :
    tilt x = 1 - x.re ^ 2 ↔ ‖x‖ = 1 ∧ x.im ≤ 0 := by
  rw [← rad_eq_neg_im_iff hx, ← sq_rad hx]
  have h1 := rad_nonneg x
  have h2 := abs_le.1 (abs_im_le_rad hx)
  unfold tilt
  constructor
  · intro h
    have h3 : rad x * (rad x + x.im) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rw [h4] at h2
      linarith [h2.1, h2.2]
    · linarith
  · intro h
    rw [show x.im = -rad x by linarith]
    ring

/-- The square of the first horizontal coordinate. -/
theorem sq_hor (x : ℂ) : hor x ^ 2 = x.re ^ 2 / 2 := by
  rw [hor, div_pow, Real.sq_sqrt (by norm_num)]

/-- The square of the second horizontal coordinate at a point of the unit disc. -/
theorem sq_ver {x : ℂ} (hx : ‖x‖ ≤ 1) : ver x ^ 2 = 1 - x.re ^ 2 / 2 :=
  Real.sq_sqrt (by linarith [re_sq_le_one hx])

/-- The second horizontal coordinate is positive on the unit disc. -/
theorem ver_pos {x : ℂ} (hx : ‖x‖ ≤ 1) : 0 < ver x :=
  Real.sqrt_pos.2 (by linarith [re_sq_le_one hx])

/-- The tilt is continuous. -/
theorem continuous_tilt : Continuous tilt := by
  have h := continuous_rad
  unfold tilt
  fun_prop

/-- The first horizontal coordinate is continuous. -/
theorem continuous_hor : Continuous hor := by
  unfold hor
  fun_prop

/-- The second horizontal coordinate is continuous. -/
theorem continuous_ver : Continuous ver :=
  Real.continuous_sqrt.comp (by fun_prop)

/-- The cosine of the tilt is positive on the unit disc. -/
theorem cos_tilt_pos {x : ℂ} (hx : ‖x‖ ≤ 1) : 0 < Real.cos (tilt x) :=
  cos_pos_of_abs_le_one (abs_tilt_le_one hx)

/-- A point of the unit disc is determined by its first horizontal coordinate, scaled by the
cosine of the tilt, and the sine of the tilt. -/
theorem eq_of_hor_eq_of_sin_eq {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h0 : hor x * Real.cos (tilt x) = hor y * Real.cos (tilt y))
    (h2 : Real.sin (tilt x) = Real.sin (tilt y)) : x = y := by
  have ht := eq_of_sin_eq_sin (abs_tilt_le_one hx) (abs_tilt_le_one hy) h2
  rw [ht] at h0
  have hh : hor x = hor y := mul_right_cancel₀ (cos_tilt_pos hy).ne' h0
  have hre : x.re = y.re := by
    have h2' : (√2 : ℝ) ≠ 0 := by positivity
    exact (div_left_inj' h2').1 hh
  have hrad : rad x = rad y := by
    unfold rad
    rw [hre]
  have h1 := rad_nonneg x
  have h3 := abs_le.1 (abs_im_le_rad hx)
  have h4 := abs_le.1 (abs_im_le_rad hy)
  refine Complex.ext hre ?_
  unfold tilt at ht
  rw [← hrad] at ht h4
  have h5 : rad x * (x.im - y.im) = 0 := by linarith
  rcases mul_eq_zero.1 h5 with h6 | h6
  · rw [h6] at h3 h4
    linarith [h3.1, h3.2, h4.1, h4.2]
  · linarith

/-- The base disc meets the base curve `(p cos d, q cos d, - sin d)`, `d = p² - q²`, exactly
along the lower half of the unit circle, at the point with horizontal coordinates `(p, q)`. -/
theorem base_eq_iff {x : ℂ} (hx : ‖x‖ ≤ 1) {p q : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) :
    (hor x * Real.cos (tilt x) = p * Real.cos (p ^ 2 - q ^ 2) ∧
      ver x * Real.cos (tilt x) = q * Real.cos (p ^ 2 - q ^ 2) ∧
      Real.sin (tilt x) = -Real.sin (p ^ 2 - q ^ 2)) ↔
      (‖x‖ = 1 ∧ x.im ≤ 0) ∧ p = hor x ∧ q = ver x := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hd : tilt x = -(p ^ 2 - q ^ 2) :=
      eq_of_sin_eq_sin (abs_tilt_le_one hx) (by rw [abs_neg]; exact abs_sq_sub_sq_le_one hpq)
        (by rw [Real.sin_neg]; exact h2)
    have hc : Real.cos (p ^ 2 - q ^ 2) = Real.cos (tilt x) := by rw [hd, Real.cos_neg]
    rw [hc] at h0 h1
    have hp : p = hor x := (mul_right_cancel₀ (cos_tilt_pos hx).ne' h0).symm
    have hq : q = ver x := (mul_right_cancel₀ (cos_tilt_pos hx).ne' h1).symm
    refine ⟨(tilt_eq_iff hx).1 ?_, hp, hq⟩
    rw [hd, hp, hq, sq_hor, sq_ver hx]
    ring
  · rintro ⟨hlow, rfl, rfl⟩
    have hd : hor x ^ 2 - ver x ^ 2 = -tilt x := by
      rw [(tilt_eq_iff hx).2 hlow, sq_hor, sq_ver hx]
      ring
    rw [hd, Real.cos_neg, Real.sin_neg, neg_neg]
    exact ⟨rfl, rfl, rfl⟩

/-- Every point of the unit circle with positive second coordinate, whose first coordinate is
the smaller one in absolute value, is the pair of horizontal coordinates of a point of the lower
half of the unit circle. -/
theorem exists_hor_eq_ver_eq {p q : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) (hq : 0 < q)
    (hle : p ^ 2 ≤ q ^ 2) : ∃ x : ℂ, (‖x‖ = 1 ∧ x.im ≤ 0) ∧ p = hor x ∧ q = ver x := by
  have h2 : (0 : ℝ) ≤ 1 - 2 * p ^ 2 := by linarith
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : (√2 : ℝ) ≠ 0 := by positivity
  refine ⟨⟨√2 * p, -√(1 - 2 * p ^ 2)⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    have h3 := Real.sq_sqrt h2
    nlinarith
  · change -√(1 - 2 * p ^ 2) ≤ 0
    linarith [Real.sqrt_nonneg (1 - 2 * p ^ 2)]
  · change p = √2 * p / √2
    field_simp
  · change q = √(1 - (√2 * p) ^ 2 / 2)
    rw [mul_pow, hs, show 1 - 2 * p ^ 2 / 2 = q ^ 2 by linarith, Real.sqrt_sq hq.le]

/-- Every point of the unit circle is `(cos t, sin t)` for some `t`. -/
theorem exists_cos_eq_sin_eq {p q : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) :
    ∃ t : ℝ, Real.cos t = p ∧ Real.sin t = q := by
  have hn : ‖(⟨p, q⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linarith
  have h0 : (⟨p, q⟩ : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  exact ⟨Complex.arg ⟨p, q⟩, by rw [Complex.cos_arg h0, hn, div_one],
    by rw [Complex.sin_arg, hn, div_one]⟩

/-! ### The four discs -/

/-- The point of `ℝ⁴` at the point `x` of the unit disc, for the disc in the lower hemisphere
on the side `0 < σ x₁`. -/
def lowerVec (σ : ℝ) (x : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-σ * (hor x * Real.cos (tilt x)), σ * (ver x * Real.cos (tilt x)), 0, Real.sin (tilt x)]

/-- The point of `ℝ⁴` at the point `x` of the unit disc, for the disc in the upper hemisphere
on the side `0 < σ x₀`. -/
def upperVec (σ : ℝ) (x : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[σ * (ver x * Real.cos (tilt x)), σ * (hor x * Real.cos (tilt x)), 0, -Real.sin (tilt x)]

/-- The discs in the lower hemisphere lie on the unit sphere. -/
theorem norm_lowerVec {σ : ℝ} (hσ : σ ^ 2 = 1) {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖lowerVec σ x‖ = 1 := by
  have h : ‖lowerVec σ x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [lowerVec, Real.norm_eq_abs, sq_abs]
    simp
    have h1 := sq_hor x
    have h2 := sq_ver hx
    have h3 := Real.sin_sq_add_cos_sq (tilt x)
    have h4 : hor x ^ 2 + ver x ^ 2 = 1 := by linarith
    calc (σ * (hor x * Real.cos (tilt x))) ^ 2 + (σ * (ver x * Real.cos (tilt x))) ^ 2 +
          Real.sin (tilt x) ^ 2 =
          σ ^ 2 * (hor x ^ 2 + ver x ^ 2) * Real.cos (tilt x) ^ 2 + Real.sin (tilt x) ^ 2 := by
          ring
      _ = 1 := by rw [hσ, h4]; linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The discs in the upper hemisphere lie on the unit sphere. -/
theorem norm_upperVec {σ : ℝ} (hσ : σ ^ 2 = 1) {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖upperVec σ x‖ = 1 := by
  have h : ‖upperVec σ x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [upperVec, Real.norm_eq_abs, sq_abs]
    simp
    have h1 := sq_hor x
    have h2 := sq_ver hx
    have h3 := Real.sin_sq_add_cos_sq (tilt x)
    have h4 : hor x ^ 2 + ver x ^ 2 = 1 := by linarith
    calc (σ * (ver x * Real.cos (tilt x))) ^ 2 + (σ * (hor x * Real.cos (tilt x))) ^ 2 +
          Real.sin (tilt x) ^ 2 =
          σ ^ 2 * (hor x ^ 2 + ver x ^ 2) * Real.cos (tilt x) ^ 2 + Real.sin (tilt x) ^ 2 := by
          ring
      _ = 1 := by rw [hσ, h4]; linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The parametrisation of the discs in the lower hemisphere is continuous. -/
theorem continuous_lowerVec (σ : ℝ) : Continuous (lowerVec σ) := by
  have h1 := continuous_tilt
  have h2 := continuous_hor
  have h3 := continuous_ver
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun x : ℂ => -σ * (hor x * Real.cos (tilt x))
    fun_prop
  · change Continuous fun x : ℂ => σ * (ver x * Real.cos (tilt x))
    fun_prop
  · exact continuous_const
  · change Continuous fun x : ℂ => Real.sin (tilt x)
    fun_prop

/-- The parametrisation of the discs in the upper hemisphere is continuous. -/
theorem continuous_upperVec (σ : ℝ) : Continuous (upperVec σ) := by
  have h1 := continuous_tilt
  have h2 := continuous_hor
  have h3 := continuous_ver
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun x : ℂ => σ * (ver x * Real.cos (tilt x))
    fun_prop
  · change Continuous fun x : ℂ => σ * (hor x * Real.cos (tilt x))
    fun_prop
  · exact continuous_const
  · change Continuous fun x : ℂ => -Real.sin (tilt x)
    fun_prop

/-- The disc in the lower hemisphere on the side `0 < σ x₁`: it is bounded by the arc of the
knot in that part and by an arc of the equatorial sphere. -/
def lowerDisc (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨lowerVec σ x, mem_sphere_zero_iff_norm.2 (norm_lowerVec hσ (mem_closedBall_zero_iff.1 x.2))⟩

/-- The disc in the upper hemisphere on the side `0 < σ x₀`: it is bounded by the arc of the
knot in that part and by an arc of the equatorial sphere. -/
def upperDisc (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨upperVec σ x, mem_sphere_zero_iff_norm.2 (norm_upperVec hσ (mem_closedBall_zero_iff.1 x.2))⟩

/-- A sign is not zero. -/
theorem ne_zero_of_sq_eq_one {σ : ℝ} (hσ : σ ^ 2 = 1) : σ ≠ 0 := by
  rintro rfl
  norm_num at hσ

/-- The discs in the lower hemisphere are embedded. -/
theorem isEmbedding_lowerDisc (σ : ℝ) (hσ : σ ^ 2 = 1) : IsEmbedding (lowerDisc σ hσ) := by
  have hc : Continuous (lowerDisc σ hσ) :=
    ((continuous_lowerVec σ).comp continuous_subtype_val).subtype_mk _
  refine (hc.isClosedEmbedding fun x y h => Subtype.ext ?_).isEmbedding
  have h' : lowerVec σ x = lowerVec σ y := congrArg Subtype.val h
  have h0 : -σ * (hor x * Real.cos (tilt x)) = -σ * (hor y * Real.cos (tilt y)) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h'
  have h3 : Real.sin (tilt x) = Real.sin (tilt y) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h'
  exact eq_of_hor_eq_of_sin_eq (mem_closedBall_zero_iff.1 x.2) (mem_closedBall_zero_iff.1 y.2)
    (mul_left_cancel₀ (neg_ne_zero.2 (ne_zero_of_sq_eq_one hσ)) h0) h3

/-- The discs in the upper hemisphere are embedded. -/
theorem isEmbedding_upperDisc (σ : ℝ) (hσ : σ ^ 2 = 1) : IsEmbedding (upperDisc σ hσ) := by
  have hc : Continuous (upperDisc σ hσ) :=
    ((continuous_upperVec σ).comp continuous_subtype_val).subtype_mk _
  refine (hc.isClosedEmbedding fun x y h => Subtype.ext ?_).isEmbedding
  have h' : upperVec σ x = upperVec σ y := congrArg Subtype.val h
  have h1 : σ * (hor x * Real.cos (tilt x)) = σ * (hor y * Real.cos (tilt y)) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h'
  have h3 : -Real.sin (tilt x) = -Real.sin (tilt y) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h'
  exact eq_of_hor_eq_of_sin_eq (mem_closedBall_zero_iff.1 x.2) (mem_closedBall_zero_iff.1 y.2)
    (mul_left_cancel₀ (ne_zero_of_sq_eq_one hσ) h1) (neg_injective h3)

/-- The coordinate `x₁` of a disc in the lower hemisphere has the sign `σ`. -/
theorem lowerDisc_one_pos (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    0 < σ * (lowerDisc σ hσ x).1 1 := by
  have hx := mem_closedBall_zero_iff.1 x.2
  change 0 < σ * (σ * (ver x * Real.cos (tilt x)))
  rw [← mul_assoc, ← sq, hσ, one_mul]
  exact mul_pos (ver_pos hx) (cos_tilt_pos hx)

/-- The coordinate `x₀` of a disc in the upper hemisphere has the sign `σ`. -/
theorem upperDisc_zero_pos (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    0 < σ * (upperDisc σ hσ x).1 0 := by
  have hx := mem_closedBall_zero_iff.1 x.2
  change 0 < σ * (σ * (ver x * Real.cos (tilt x)))
  rw [← mul_assoc, ← sq, hσ, one_mul]
  exact mul_pos (ver_pos hx) (cos_tilt_pos hx)

/-- The discs in the lower hemisphere lie in the lower hemisphere. -/
theorem lowerDisc_mem_lower (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    lowerDisc σ hσ x ∈ lower := by
  have hx := mem_closedBall_zero_iff.1 x.2
  rw [mem_lower_iff]
  change 0 ≤ Real.sin (tilt x)
  exact (sin_nonneg_iff_of_abs_le_one (abs_tilt_le_one hx)).2 (tilt_nonneg hx)

/-- The discs in the upper hemisphere lie in the upper hemisphere. -/
theorem upperDisc_mem_upper (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    upperDisc σ hσ x ∈ upper := by
  have hx := mem_closedBall_zero_iff.1 x.2
  rw [mem_upper_iff]
  change -Real.sin (tilt x) ≤ 0
  linarith [(sin_nonneg_iff_of_abs_le_one (abs_tilt_le_one hx)).2 (tilt_nonneg hx)]

/-- A disc in the lower hemisphere meets the equatorial sphere along the image of the upper half
of the unit circle. -/
theorem lowerDisc_mem_upper_iff (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    lowerDisc σ hσ x ∈ upper ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im := by
  have hx := mem_closedBall_zero_iff.1 x.2
  rw [mem_upper_iff, ← tilt_eq_zero_iff hx]
  change Real.sin (tilt x) ≤ 0 ↔ _
  rw [sin_nonpos_iff_of_abs_le_one (abs_tilt_le_one hx)]
  exact ⟨fun h => le_antisymm h (tilt_nonneg hx), fun h => h.le⟩

/-- A disc in the upper hemisphere meets the equatorial sphere along the image of the upper half
of the unit circle. -/
theorem upperDisc_mem_lower_iff (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    upperDisc σ hσ x ∈ lower ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im := by
  have hx := mem_closedBall_zero_iff.1 x.2
  rw [mem_lower_iff, ← tilt_eq_zero_iff hx]
  change 0 ≤ -Real.sin (tilt x) ↔ _
  rw [neg_nonneg, sin_nonpos_iff_of_abs_le_one (abs_tilt_le_one hx)]
  exact ⟨fun h => le_antisymm h (tilt_nonneg hx), fun h => h.le⟩

/-- A point of a disc in the lower hemisphere is the point of the knot at the parameter `t`
exactly when it comes from the point of the lower half of the unit circle with horizontal
coordinates `(- σ cos t, σ sin t)`. -/
theorem lowerDisc_eq_knot_iff (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) (i : Fin 1)
    (t : ℝ) : lowerDisc σ hσ x = knot i t ↔
      (‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧ -σ * Real.cos t = hor x ∧ σ * Real.sin t = ver x := by
  have hx := mem_closedBall_zero_iff.1 x.2
  have hpq : (-σ * Real.cos t) ^ 2 + (σ * Real.sin t) ^ 2 = 1 := by
    linear_combination (Real.cos t ^ 2 + Real.sin t ^ 2) * hσ + Real.sin_sq_add_cos_sq t
  have hd : (-σ * Real.cos t) ^ 2 - (σ * Real.sin t) ^ 2 = Real.cos t ^ 2 - Real.sin t ^ 2 := by
    linear_combination (Real.cos t ^ 2 - Real.sin t ^ 2) * hσ
  rw [← base_eq_iff hx hpq, hd]
  constructor
  · intro h
    have h' : lowerVec σ x = knotVec t := congrArg Subtype.val h
    have h0 : -σ * (hor x * Real.cos (tilt x)) =
        Real.cos t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h'
    have h1 : σ * (ver x * Real.cos (tilt x)) =
        Real.sin t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h'
    have h3 : Real.sin (tilt x) = -Real.sin (Real.cos t ^ 2 - Real.sin t ^ 2) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h'
    refine ⟨?_, ?_, h3⟩
    · linear_combination (-σ) * h0 - (hor x * Real.cos (tilt x)) * hσ
    · linear_combination σ * h1 - (ver x * Real.cos (tilt x)) * hσ
  · rintro ⟨h0, h1, h3⟩
    refine Subtype.ext ?_
    change lowerVec σ x = knotVec t
    ext j
    fin_cases j
    · change -σ * (hor x * Real.cos (tilt x)) =
        Real.cos t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2)
      linear_combination (-σ) * h0 +
        (Real.cos t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2)) * hσ
    · change σ * (ver x * Real.cos (tilt x)) =
        Real.sin t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2)
      linear_combination σ * h1 +
        (Real.sin t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2)) * hσ
    · rfl
    · exact h3

/-- A point of a disc in the upper hemisphere is the point of the knot at the parameter `t`
exactly when it comes from the point of the lower half of the unit circle with horizontal
coordinates `(σ sin t, σ cos t)`. -/
theorem upperDisc_eq_knot_iff (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) (i : Fin 1)
    (t : ℝ) : upperDisc σ hσ x = knot i t ↔
      (‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧ σ * Real.sin t = hor x ∧ σ * Real.cos t = ver x := by
  have hx := mem_closedBall_zero_iff.1 x.2
  have hpq : (σ * Real.sin t) ^ 2 + (σ * Real.cos t) ^ 2 = 1 := by
    linear_combination (Real.cos t ^ 2 + Real.sin t ^ 2) * hσ + Real.sin_sq_add_cos_sq t
  have hd : (σ * Real.sin t) ^ 2 - (σ * Real.cos t) ^ 2 =
      -(Real.cos t ^ 2 - Real.sin t ^ 2) := by
    linear_combination (Real.sin t ^ 2 - Real.cos t ^ 2) * hσ
  rw [← base_eq_iff hx hpq, hd, Real.cos_neg, Real.sin_neg, neg_neg]
  constructor
  · intro h
    have h' : upperVec σ x = knotVec t := congrArg Subtype.val h
    have h0 : σ * (ver x * Real.cos (tilt x)) =
        Real.cos t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h'
    have h1 : σ * (hor x * Real.cos (tilt x)) =
        Real.sin t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h'
    have h3 : -Real.sin (tilt x) = -Real.sin (Real.cos t ^ 2 - Real.sin t ^ 2) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h'
    refine ⟨?_, ?_, neg_injective h3⟩
    · linear_combination σ * h1 - (hor x * Real.cos (tilt x)) * hσ
    · linear_combination σ * h0 - (ver x * Real.cos (tilt x)) * hσ
  · rintro ⟨h0, h1, h3⟩
    refine Subtype.ext ?_
    change upperVec σ x = knotVec t
    ext j
    fin_cases j
    · change σ * (ver x * Real.cos (tilt x)) =
        Real.cos t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2)
      linear_combination σ * h1 +
        (Real.cos t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2)) * hσ
    · change σ * (hor x * Real.cos (tilt x)) =
        Real.sin t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2)
      linear_combination σ * h0 +
        (Real.sin t * Real.cos (Real.cos t ^ 2 - Real.sin t ^ 2)) * hσ
    · rfl
    · change -Real.sin (tilt x) = -Real.sin (Real.cos t ^ 2 - Real.sin t ^ 2)
      rw [h3]

/-- A disc in the lower hemisphere meets the knot along the image of the lower half of the unit
circle. -/
theorem lowerDisc_mem_carrier_iff (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    lowerDisc σ hσ x ∈ knot.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0 := by
  have hx := mem_closedBall_zero_iff.1 x.2
  constructor
  · intro h
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    exact ((lowerDisc_eq_knot_iff σ hσ x i t).1 ht.symm).1
  · intro h
    have hpq : (-σ * hor x) ^ 2 + (σ * ver x) ^ 2 = 1 := by
      linear_combination (hor x ^ 2 + ver x ^ 2) * hσ + sq_hor x + sq_ver hx
    obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq hpq
    refine mem_iUnion.2 ⟨0, t, ((lowerDisc_eq_knot_iff σ hσ x 0 t).2 ⟨h, ?_, ?_⟩).symm⟩
    · rw [hc]
      linear_combination (hor x) * hσ
    · rw [hs]
      linear_combination (ver x) * hσ

/-- A disc in the upper hemisphere meets the knot along the image of the lower half of the unit
circle. -/
theorem upperDisc_mem_carrier_iff (σ : ℝ) (hσ : σ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    upperDisc σ hσ x ∈ knot.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0 := by
  have hx := mem_closedBall_zero_iff.1 x.2
  constructor
  · intro h
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    exact ((upperDisc_eq_knot_iff σ hσ x i t).1 ht.symm).1
  · intro h
    have hpq : (σ * ver x) ^ 2 + (σ * hor x) ^ 2 = 1 := by
      linear_combination (hor x ^ 2 + ver x ^ 2) * hσ + sq_hor x + sq_ver hx
    obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq hpq
    refine mem_iUnion.2 ⟨0, t, ((upperDisc_eq_knot_iff σ hσ x 0 t).2 ⟨h, ?_, ?_⟩).symm⟩
    · rw [hs]
      linear_combination (hor x) * hσ
    · rw [hc]
      linear_combination (ver x) * hσ

/-! ### The crossing points -/

/-- The sign `1` for the index `0` and `-1` for the index `1`. -/
def sign (i : Fin 2) : ℝ :=
  (-1) ^ (i : ℕ)

/-- The sign of the index `0`. -/
theorem sign_zero : sign 0 = 1 := by
  simp [sign]

/-- The sign of the index `1`. -/
theorem sign_one : sign 1 = -1 := by
  simp [sign]

/-- The square of a sign. -/
theorem sign_sq (i : Fin 2) : sign i ^ 2 = 1 := by
  fin_cases i
  · simp [sign]
  · simp [sign]

/-- The two signs are opposite. -/
theorem sign_eq_neg_of_ne {i j : Fin 2} (h : i ≠ j) : sign j = -sign i := by
  fin_cases i <;> fin_cases j <;> simp [sign] at h ⊢

/-- The point at which the knot passes from the lower to the upper hemisphere for the `i`-th
time: the point of parameter `3 π / 4 + i π`. -/
def wPt (i : Fin 2) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  knot 0 (3 * Real.pi / 4 + (i : ℕ) * Real.pi)

/-- The point at which the knot passes from the upper to the lower hemisphere for the `i`-th
time: the point of parameter `π / 4 + i π`. -/
def zPt (i : Fin 2) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  knot 0 (Real.pi / 4 + (i : ℕ) * Real.pi)

/-- The number `cos² - sin²` near the parameter `3 π / 4 + n π`. -/
theorem cos_sq_sub_sin_sq_three_quarter (n : ℕ) (v : ℝ) :
    Real.cos (3 * Real.pi / 4 + n * Real.pi + v) ^ 2 -
      Real.sin (3 * Real.pi / 4 + n * Real.pi + v) ^ 2 = Real.sin (2 * v) := by
  rw [← Real.cos_two_mul', show 2 * (3 * Real.pi / 4 + n * Real.pi + v) =
    2 * v + Real.pi / 2 + Real.pi + n * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi,
    Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]

/-- The number `cos² - sin²` near the parameter `π / 4 + n π`. -/
theorem cos_sq_sub_sin_sq_quarter (n : ℕ) (v : ℝ) :
    Real.cos (Real.pi / 4 + n * Real.pi + v) ^ 2 -
      Real.sin (Real.pi / 4 + n * Real.pi + v) ^ 2 = -Real.sin (2 * v) := by
  rw [← Real.cos_two_mul', show 2 * (Real.pi / 4 + n * Real.pi + v) =
    2 * v + Real.pi / 2 + n * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi,
    Real.cos_add_pi_div_two]

/-- At a parameter with `cos² t = sin² t` the knot is on the equatorial sphere, at the point
`(cos t, sin t, 0, 0)`. -/
theorem knotVec_of_eq_zero {t : ℝ} (h : Real.cos t ^ 2 - Real.sin t ^ 2 = 0) :
    knotVec t = !₂[Real.cos t, Real.sin t, 0, 0] := by
  unfold knotVec
  rw [h]
  simp

/-- The coordinates of the points where the knot passes from the lower to the upper
hemisphere. -/
theorem coe_wPt (i : Fin 2) :
    (wPt i).1 = !₂[-(sign i * (√2 / 2)), sign i * (√2 / 2), 0, 0] := by
  have h := cos_sq_sub_sin_sq_three_quarter i 0
  rw [add_zero, mul_zero, Real.sin_zero] at h
  have hc : Real.cos (3 * Real.pi / 4) = -(√2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hs : Real.sin (3 * Real.pi / 4) = √2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  change knotVec (3 * Real.pi / 4 + (i : ℕ) * Real.pi) = _
  rw [knotVec_of_eq_zero h, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi, hc, hs, sign,
    mul_neg]

/-- The coordinates of the points where the knot passes from the upper to the lower
hemisphere. -/
theorem coe_zPt (i : Fin 2) :
    (zPt i).1 = !₂[sign i * (√2 / 2), sign i * (√2 / 2), 0, 0] := by
  have h := cos_sq_sub_sin_sq_quarter i 0
  rw [add_zero, mul_zero, Real.sin_zero, neg_zero] at h
  change knotVec (Real.pi / 4 + (i : ℕ) * Real.pi) = _
  rw [knotVec_of_eq_zero h, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi,
    Real.cos_pi_div_four, Real.sin_pi_div_four, sign]

/-- The number `√2 / 2` is positive. -/
theorem sqrt_two_div_two_pos : (0 : ℝ) < √2 / 2 := by
  positivity

/-- At the points `wPt i` the knot passes from the lower to the upper hemisphere, and at the
points `zPt i` from the upper to the lower hemisphere. -/
theorem crosses (i : Fin 2) : ∃ s t ε : ℝ, 0 < ε ∧ knot 0 s = wPt i ∧ knot 0 t = zPt i ∧
    ∀ u ∈ Ioo 0 ε, knot 0 (s - u) ∉ upper ∧ knot 0 (s + u) ∉ lower ∧ knot 0 (t - u) ∉ lower ∧
      knot 0 (t + u) ∉ upper := by
  refine ⟨3 * Real.pi / 4 + (i : ℕ) * Real.pi, Real.pi / 4 + (i : ℕ) * Real.pi, Real.pi / 4,
    by positivity, rfl, rfl, fun u hu => ?_⟩
  have h : 0 < Real.sin (2 * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2, Real.pi_pos])
  have e1 : 3 * Real.pi / 4 + (i : ℕ) * Real.pi - u = 3 * Real.pi / 4 + (i : ℕ) * Real.pi + -u :=
    sub_eq_add_neg _ _
  have e2 : Real.pi / 4 + (i : ℕ) * Real.pi - u = Real.pi / 4 + (i : ℕ) * Real.pi + -u :=
    sub_eq_add_neg _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [knot_mem_upper_iff, e1, cos_sq_sub_sin_sq_three_quarter, mul_neg, Real.sin_neg]
    linarith
  · rw [knot_mem_lower_iff, cos_sq_sub_sin_sq_three_quarter]
    linarith
  · rw [knot_mem_lower_iff, e2, cos_sq_sub_sin_sq_quarter, mul_neg, Real.sin_neg]
    linarith
  · rw [knot_mem_upper_iff, cos_sq_sub_sin_sq_quarter]
    linarith

/-- The four crossing points lie on the equatorial sphere. -/
theorem wPt_three (i : Fin 2) : (wPt i).1 3 = 0 := by
  rw [coe_wPt]
  rfl

/-- The four crossing points lie on the equatorial sphere. -/
theorem zPt_three (i : Fin 2) : (zPt i).1 3 = 0 := by
  rw [coe_zPt]
  rfl

/-- The knot meets the equatorial sphere exactly in the four crossing points. -/
theorem carrier_inter : knot.carrier ∩ (lower ∩ upper) = range wPt ∪ range zPt := by
  ext x
  constructor
  · rintro ⟨hx, hS⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    rw [mem_lower_inter_upper_iff, knot_three, neg_eq_zero] at hS
    have hd : Real.cos t ^ 2 - Real.sin t ^ 2 = 0 :=
      eq_of_sin_eq_sin (abs_cos_sq_sub_sin_sq_le_one t) (by simp) (by rw [hS, Real.sin_zero])
    have h1 := Real.sin_sq_add_cos_sq t
    have hr : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hc : Real.cos t ^ 2 = (√2 / 2) ^ 2 := by rw [hr]; linarith
    have hs : Real.sin t ^ 2 = (√2 / 2) ^ 2 := by rw [hr]; linarith
    have hv : (knot j t).1 = !₂[Real.cos t, Real.sin t, 0, 0] := knotVec_of_eq_zero hd
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc with hc | hc <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with hs | hs
    · refine Or.inr ⟨0, Subtype.ext ?_⟩
      rw [hv, coe_zPt, sign_zero, hc, hs, one_mul]
    · refine Or.inl ⟨1, Subtype.ext ?_⟩
      rw [hv, coe_wPt, sign_one, hc, hs, neg_one_mul, neg_neg]
    · refine Or.inl ⟨0, Subtype.ext ?_⟩
      rw [hv, coe_wPt, sign_zero, hc, hs, one_mul]
    · refine Or.inr ⟨1, Subtype.ext ?_⟩
      rw [hv, coe_zPt, sign_one, hc, hs, neg_one_mul]
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨mem_iUnion.2 ⟨0, mem_range_self _⟩, (mem_lower_inter_upper_iff _).2 (wPt_three i)⟩
    · exact ⟨mem_iUnion.2 ⟨0, mem_range_self _⟩, (mem_lower_inter_upper_iff _).2 (zPt_three i)⟩

/-- No crossing point of the first kind is a crossing point of the second kind. -/
theorem disjoint_range_wPt_zPt : Disjoint (range wPt) (range zPt) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have h := congrArg Subtype.val hj
  rw [coe_wPt, coe_zPt] at h
  have h0 : sign j * (√2 / 2) = -(sign i * (√2 / 2)) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h1 : sign j * (√2 / 2) = sign i * (√2 / 2) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have h2 : sign i * (√2 / 2) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact ne_zero_of_sq_eq_one (sign_sq i) h3
  · exact sqrt_two_div_two_pos.ne' h3

/-! ### The arcs of the knot in the two hemispheres -/

/-- In the lower hemisphere the knot consists of two arcs, each of which bounds a disc together
with an arc of the equatorial sphere; the discs miss every family of circles in the great
2-sphere `x₁ = 0`. -/
theorem lower_arcs {ι : Type*} (α : ι → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hα : ∀ i u, (α i u).1 1 = 0) :
    ∃ D : Fin 2 → closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ lower \ circleSet α) ∧
      (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
      (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ upper ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ i (x : closedBall (0 : ℂ) 1),
        D i x ∈ knot.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      knot.carrier ∩ lower ⊆ ⋃ i, range (D i) := by
  refine ⟨fun i => lowerDisc (sign i) (sign_sq i), fun i => ⟨isEmbedding_lowerDisc _ _, ?_⟩,
    fun i j hij => ?_, fun i x => lowerDisc_mem_upper_iff _ _ x,
    fun i x => lowerDisc_mem_carrier_iff _ _ x, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨lowerDisc_mem_lower _ _ x, fun hx => ?_⟩
    obtain ⟨j, u, hu⟩ := mem_circleSet.1 hx
    have hu' : α j u = lowerDisc (sign i) (sign_sq i) x := hu
    have h := lowerDisc_one_pos (sign i) (sign_sq i) x
    rw [← hu', hα, mul_zero] at h
    exact lt_irrefl _ h
  · change Disjoint (range (lowerDisc (sign i) (sign_sq i)))
      (range (lowerDisc (sign j) (sign_sq j)))
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have h1 := lowerDisc_one_pos (sign i) (sign_sq i) x
    have h2 := lowerDisc_one_pos (sign j) (sign_sq j) y
    rw [hy, sign_eq_neg_of_ne hij] at h2
    linarith
  · rintro y ⟨hy, hl⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
    have hd := (knot_mem_lower_iff j t).1 hl
    have h1 := Real.sin_sq_add_cos_sq t
    have hsin : Real.sin t ≠ 0 := by
      intro h0
      rw [h0] at hd h1
      nlinarith
    rcases lt_or_gt_of_ne hsin with hneg | hpos
    · obtain ⟨x, hlow, hp, hq⟩ := exists_hor_eq_ver_eq (p := Real.cos t) (q := -Real.sin t)
        (by nlinarith) (by linarith) (by nlinarith)
      refine mem_iUnion.2 ⟨1, ⟨x, mem_closedBall_zero_iff.2 hlow.1.le⟩, ?_⟩
      refine (lowerDisc_eq_knot_iff (sign 1) (sign_sq 1) _ j t).2 ⟨hlow, ?_, ?_⟩
      · rw [sign_one, neg_neg, one_mul]
        exact hp
      · rw [sign_one, neg_one_mul]
        exact hq
    · obtain ⟨x, hlow, hp, hq⟩ := exists_hor_eq_ver_eq (p := -Real.cos t) (q := Real.sin t)
        (by nlinarith) hpos (by nlinarith)
      refine mem_iUnion.2 ⟨0, ⟨x, mem_closedBall_zero_iff.2 hlow.1.le⟩, ?_⟩
      refine (lowerDisc_eq_knot_iff (sign 0) (sign_sq 0) _ j t).2 ⟨hlow, ?_, ?_⟩
      · rw [sign_zero, neg_one_mul]
        exact hp
      · rw [sign_zero, one_mul]
        exact hq

/-- In the upper hemisphere the knot consists of two arcs, each of which bounds a disc together
with an arc of the equatorial sphere; the discs miss every family of circles in the great
2-sphere `x₀ = 0`. -/
theorem upper_arcs {ι : Type*} (β : ι → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hβ : ∀ i u, (β i u).1 0 = 0) :
    ∃ D : Fin 2 → closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ upper \ circleSet β) ∧
      (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
      (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ lower ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ i (x : closedBall (0 : ℂ) 1),
        D i x ∈ knot.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      knot.carrier ∩ upper ⊆ ⋃ i, range (D i) := by
  refine ⟨fun i => upperDisc (sign i) (sign_sq i), fun i => ⟨isEmbedding_upperDisc _ _, ?_⟩,
    fun i j hij => ?_, fun i x => upperDisc_mem_lower_iff _ _ x,
    fun i x => upperDisc_mem_carrier_iff _ _ x, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨upperDisc_mem_upper _ _ x, fun hx => ?_⟩
    obtain ⟨j, u, hu⟩ := mem_circleSet.1 hx
    have hu' : β j u = upperDisc (sign i) (sign_sq i) x := hu
    have h := upperDisc_zero_pos (sign i) (sign_sq i) x
    rw [← hu', hβ, mul_zero] at h
    exact lt_irrefl _ h
  · change Disjoint (range (upperDisc (sign i) (sign_sq i)))
      (range (upperDisc (sign j) (sign_sq j)))
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have h1 := upperDisc_zero_pos (sign i) (sign_sq i) x
    have h2 := upperDisc_zero_pos (sign j) (sign_sq j) y
    rw [hy, sign_eq_neg_of_ne hij] at h2
    linarith
  · rintro y ⟨hy, hu⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
    have hd := (knot_mem_upper_iff j t).1 hu
    have h1 := Real.sin_sq_add_cos_sq t
    have hcos : Real.cos t ≠ 0 := by
      intro h0
      rw [h0] at hd h1
      nlinarith
    rcases lt_or_gt_of_ne hcos with hneg | hpos
    · obtain ⟨x, hlow, hp, hq⟩ := exists_hor_eq_ver_eq (p := -Real.sin t) (q := -Real.cos t)
        (by nlinarith) (by linarith) (by nlinarith)
      refine mem_iUnion.2 ⟨1, ⟨x, mem_closedBall_zero_iff.2 hlow.1.le⟩, ?_⟩
      refine (upperDisc_eq_knot_iff (sign 1) (sign_sq 1) _ j t).2 ⟨hlow, ?_, ?_⟩
      · rw [sign_one, neg_one_mul]
        exact hp
      · rw [sign_one, neg_one_mul]
        exact hq
    · obtain ⟨x, hlow, hp, hq⟩ := exists_hor_eq_ver_eq (p := Real.sin t) (q := Real.cos t)
        (by nlinarith) hpos (by nlinarith)
      refine mem_iUnion.2 ⟨0, ⟨x, mem_closedBall_zero_iff.2 hlow.1.le⟩, ?_⟩
      refine (upperDisc_eq_knot_iff (sign 0) (sign_sq 0) _ j t).2 ⟨hlow, ?_, ?_⟩
      · rw [sign_zero, one_mul]
        exact hp
      · rw [sign_zero, one_mul]
        exact hq

/-! ### No discs with the two great circles exchanged -/

/-- The point of the unit circle with real part `s`, cut off to the interval from `-1` to `1`,
and with imaginary part of the sign of `τ`. -/
def arcPt (τ : ℝ) (s : ℝ) : ℂ :=
  ((Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) : ℂ) +
    ((τ * √(1 - (Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I

/-- The real part of a point of the two half circles. -/
theorem arcPt_re (τ s : ℝ) : (arcPt τ s).re = (Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) := by
  simp [arcPt]

/-- The imaginary part of a point of the two half circles. -/
theorem arcPt_im (τ s : ℝ) : (arcPt τ s).im =
    τ * √(1 - (Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) ^ 2) := by
  simp [arcPt]

/-- The points of the two half circles have norm one. -/
theorem norm_arcPt {τ : ℝ} (hτ : τ ^ 2 = 1) (s : ℝ) : ‖arcPt τ s‖ = 1 := by
  have hc := (Set.projIcc (-1 : ℝ) 1 (by norm_num) s).2
  have h : 0 ≤ 1 - (Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) ^ 2 := by
    nlinarith [hc.1, hc.2]
  have h3 := Real.mul_self_sqrt h
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply, arcPt_re,
    arcPt_im]
  calc (Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) * (Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ)
        + τ * √(1 - (Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) ^ 2) *
          (τ * √(1 - (Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) ^ 2)) =
        (Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) ^ 2 + τ ^ 2 *
          (√(1 - (Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) ^ 2) *
            √(1 - (Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) ^ 2)) := by ring
    _ = 1 ^ 2 := by rw [hτ, h3]; ring

/-- The two half circles are continuous paths. -/
theorem continuous_arcPt (τ : ℝ) : Continuous (arcPt τ) := by
  have h1 : Continuous fun s : ℝ => (Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have h2 : Continuous fun s : ℝ =>
      τ * √(1 - (Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) ^ 2) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (h1.pow 2)))
  exact (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp h2).mul continuous_const)

/-- The two half circles end at `1`. -/
theorem arcPt_one (τ : ℝ) : arcPt τ 1 = 1 := by
  have h : (Set.projIcc (-1 : ℝ) 1 (by norm_num) 1 : ℝ) = 1 := by
    rw [Set.projIcc_of_mem _ (by constructor <;> norm_num)]
  refine Complex.ext ?_ ?_
  · rw [arcPt_re, h, Complex.one_re]
  · rw [arcPt_im, h, Complex.one_im]
    norm_num

/-- The two half circles start at `-1`. -/
theorem arcPt_neg_one (τ : ℝ) : arcPt τ (-1) = -1 := by
  have h : (Set.projIcc (-1 : ℝ) 1 (by norm_num) (-1) : ℝ) = -1 := by
    rw [Set.projIcc_of_mem _ (by constructor <;> norm_num)]
  refine Complex.ext ?_ ?_
  · rw [arcPt_re, h, Complex.neg_re, Complex.one_re]
  · rw [arcPt_im, h, Complex.neg_im, Complex.one_im]
    norm_num

/-- Every point of the lower half of the unit circle is on the lower of the two half circles. -/
theorem eq_arcPt_of_im_nonpos {x : ℂ} (hx : ‖x‖ = 1) (him : x.im ≤ 0) :
    x = arcPt (-1) x.re := by
  have hre : x.re ∈ Icc (-1 : ℝ) 1 := by
    have := Complex.abs_re_le_norm x
    rw [hx] at this
    exact abs_le.1 this
  have h : (Set.projIcc (-1 : ℝ) 1 (by norm_num) x.re : ℝ) = x.re := by
    rw [Set.projIcc_of_mem _ hre]
  have h2 : x.re ^ 2 + x.im ^ 2 = 1 := by
    have := Complex.sq_norm x
    rw [hx, Complex.normSq_apply] at this
    linarith
  refine Complex.ext ?_ ?_
  · rw [arcPt_re, h]
  · rw [arcPt_im, h, show 1 - x.re ^ 2 = x.im ^ 2 by linarith, Real.sqrt_sq_eq_abs,
      abs_of_nonpos him]
    ring

/-- The two half circles, as paths in the closed unit disc. -/
def arcBall (τ : ℝ) (hτ : τ ^ 2 = 1) (s : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨arcPt τ s, mem_closedBall_zero_iff.2 (norm_arcPt hτ s).le⟩

/-- The two half circles are continuous paths in the closed unit disc. -/
theorem continuous_arcBall (τ : ℝ) (hτ : τ ^ 2 = 1) : Continuous (arcBall τ hτ) :=
  (continuous_arcPt τ).subtype_mk _

/-- With the lower circles in the great 2-sphere `x₀ = 0` instead of `x₁ = 0`, the arcs of the
knot in the lower hemisphere bound no discs off the lower circles: the arc through the point of
parameter `π / 2` joins the points `wPt 0` and `zPt 0`, which lie on the two sides `x₀ < 0` and
`0 < x₀`, so the arc of the equatorial sphere that closes it up must cross the great circle
`x₀ = 0`. -/
theorem not_exists_lower_discs {ι : Type*}
    (β : ι → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hβ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x.1 0 = 0 → x.1 3 = 0 →
      x ∈ circleSet β) :
    ¬ ∃ D : Fin 2 → closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ lower \ circleSet β) ∧
      (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
      (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ upper ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ i (x : closedBall (0 : ℂ) 1),
        D i x ∈ knot.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      knot.carrier ∩ lower ⊆ ⋃ i, range (D i) := by
  rintro ⟨D, hD, -, hup, hcar, hcov⟩
  have hm : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hP : knot 0 (Real.pi / 2) ∈ knot.carrier ∩ lower :=
    ⟨mem_iUnion.2 ⟨0, mem_range_self _⟩, (knot_mem_lower_iff 0 _).2 (by simp)⟩
  obtain ⟨i, x₀, hx₀⟩ := mem_iUnion.1 (hcov hP)
  have hx₀' : D i x₀ = knot 0 (Real.pi / 2) := hx₀
  have hlow₀ : ‖(x₀ : ℂ)‖ = 1 ∧ (x₀ : ℂ).im ≤ 0 := (hcar i x₀).1 (hx₀' ▸ hP.1)
  have hDc : Continuous (D i) := (hD i).1.continuous
  -- the coordinate `x₁` is positive along the image of the lower half circle
  have hlowarc : ∀ s, ‖(arcBall (-1) hm s : ℂ)‖ = 1 ∧ (arcBall (-1) hm s : ℂ).im ≤ 0 := by
    intro s
    refine ⟨norm_arcPt hm s, ?_⟩
    change (arcPt (-1) s).im ≤ 0
    rw [arcPt_im]
    linarith [Real.sqrt_nonneg (1 - (Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) ^ 2)]
  have hne1 : ∀ s, (D i (arcBall (-1) hm s)).1 1 ≠ 0 := by
    intro s
    have h1 := (hcar i _).2 (hlowarc s)
    have h2 := ((hD i).2 (mem_range_self (arcBall (-1) hm s))).1
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 h1
    have ht' : knot j t = D i (arcBall (-1) hm s) := ht
    rw [← ht'] at h2 ⊢
    have hd := (knot_mem_lower_iff j t).1 h2
    have h1' := Real.sin_sq_add_cos_sq t
    have hsin : Real.sin t ≠ 0 := by
      intro h0
      rw [h0] at hd h1'
      nlinarith
    exact mul_ne_zero hsin (cos_pos_of_abs_le_one (abs_cos_sq_sub_sin_sq_le_one t)).ne'
  have hcont1 : Continuous fun s => (D i (arcBall (-1) hm s)).1 1 :=
    (continuous_sphere_fin_four_apply 1).comp (hDc.comp (continuous_arcBall (-1) hm))
  have hpos1 : ∀ s, 0 < (D i (arcBall (-1) hm s)).1 1 := by
    intro s
    refine HeegaardFloer.pos_of_isPreconnected_of_ne_zero isPreconnected_univ
      hcont1.continuousOn (fun s _ => hne1 s) (mem_univ (x₀ : ℂ).re) (mem_univ s) ?_
    have e : arcBall (-1) hm (x₀ : ℂ).re = x₀ :=
      Subtype.ext (eq_arcPt_of_im_nonpos hlow₀.1 hlow₀.2).symm
    rw [e, hx₀']
    change 0 < Real.sin (Real.pi / 2) *
      Real.cos (Real.cos (Real.pi / 2) ^ 2 - Real.sin (Real.pi / 2) ^ 2)
    exact mul_pos (by rw [Real.sin_pi_div_two]; exact one_pos)
      (cos_pos_of_abs_le_one (abs_cos_sq_sub_sin_sq_le_one _))
  -- the two end points of the half circles go to `wPt 0` and `zPt 0`
  have hmem : ∀ e : closedBall (0 : ℂ) 1, ‖(e : ℂ)‖ = 1 → (e : ℂ).im = 0 → 0 < (D i e).1 1 →
      D i e = wPt 0 ∨ D i e = zPt 0 := by
    intro e hn him hpos
    have h1 : D i e ∈ knot.carrier ∩ (lower ∩ upper) :=
      ⟨(hcar i e).2 ⟨hn, him.le⟩, ((hD i).2 (mem_range_self e)).1, (hup i e).2 ⟨hn, him.ge⟩⟩
    rw [carrier_inter] at h1
    rcases h1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · fin_cases k
      · exact Or.inl hk.symm
      · exfalso
        have hk' : wPt 1 = D i e := hk
        rw [← hk', coe_wPt, sign_one] at hpos
        change 0 < -1 * (√2 / 2) at hpos
        linarith [sqrt_two_div_two_pos]
    · fin_cases k
      · exact Or.inr hk.symm
      · exfalso
        have hk' : zPt 1 = D i e := hk
        rw [← hk', coe_zPt, sign_one] at hpos
        change 0 < -1 * (√2 / 2) at hpos
        linarith [sqrt_two_div_two_pos]
  have hone : ((arcBall (-1) hm 1 : closedBall (0 : ℂ) 1) : ℂ) = 1 := arcPt_one (-1)
  have hneg : ((arcBall (-1) hm (-1) : closedBall (0 : ℂ) 1) : ℂ) = -1 := arcPt_neg_one (-1)
  have hplus := hmem (arcBall (-1) hm 1) (by rw [hone]; simp) (by rw [hone]; simp) (hpos1 1)
  have hminus := hmem (arcBall (-1) hm (-1)) (by rw [hneg]; simp) (by rw [hneg]; simp) (hpos1 (-1))
  have hne : D i (arcBall (-1) hm 1) ≠ D i (arcBall (-1) hm (-1)) := by
    intro h
    have h' := congrArg Subtype.val ((hD i).1.injective h)
    rw [hone, hneg] at h'
    have h'' := congrArg Complex.re h'
    norm_num at h''
  have hprod : (D i (arcBall (-1) hm 1)).1 0 * (D i (arcBall (-1) hm (-1))).1 0 < 0 := by
    have hw : (wPt 0).1 0 = -(√2 / 2) := by
      rw [coe_wPt, sign_zero, one_mul]
      rfl
    have hz : (zPt 0).1 0 = √2 / 2 := by
      rw [coe_zPt, sign_zero, one_mul]
      rfl
    have hr := sqrt_two_div_two_pos
    rcases hplus with hplus | hplus <;> rcases hminus with hminus | hminus
    · exact absurd (hplus.trans hminus.symm) hne
    · rw [hplus, hminus, hw, hz]
      nlinarith
    · rw [hplus, hminus, hw, hz]
      nlinarith
    · exact absurd (hplus.trans hminus.symm) hne
  -- the coordinate `x₀` does not vanish along the image of the upper half circle
  have huparc : ∀ s, ‖(arcBall 1 (one_pow 2) s : ℂ)‖ = 1 ∧
      0 ≤ (arcBall 1 (one_pow 2) s : ℂ).im := by
    intro s
    refine ⟨norm_arcPt (one_pow 2) s, ?_⟩
    change 0 ≤ (arcPt 1 s).im
    rw [arcPt_im, one_mul]
    exact Real.sqrt_nonneg _
  have hne0 : ∀ s, (D i (arcBall 1 (one_pow 2) s)).1 0 ≠ 0 := by
    intro s h0
    have h1 := (hup i _).2 (huparc s)
    have h2 := (hD i).2 (mem_range_self (arcBall 1 (one_pow 2) s))
    exact h2.2 (hβ _ h0 ((mem_lower_inter_upper_iff _).1 ⟨h2.1, h1⟩))
  have hcont0 : Continuous fun s => (D i (arcBall 1 (one_pow 2) s)).1 0 :=
    (continuous_sphere_fin_four_apply 0).comp (hDc.comp (continuous_arcBall 1 (one_pow 2)))
  have e1 : arcBall 1 (one_pow 2) 1 = arcBall (-1) hm 1 :=
    Subtype.ext ((arcPt_one 1).trans (arcPt_one (-1)).symm)
  have e2 : arcBall 1 (one_pow 2) (-1) = arcBall (-1) hm (-1) :=
    Subtype.ext ((arcPt_neg_one 1).trans (arcPt_neg_one (-1)).symm)
  rw [← e1, ← e2] at hprod
  rcases lt_or_gt_of_ne (hne0 1) with hlt | hgt
  · have h := HeegaardFloer.pos_of_isPreconnected_of_ne_zero
      (f := fun s => -(D i (arcBall 1 (one_pow 2) s)).1 0) isPreconnected_univ
      hcont0.neg.continuousOn (fun s _ => neg_ne_zero.2 (hne0 s)) (mem_univ 1)
      (mem_univ (-1)) (by linarith)
    nlinarith
  · have h := HeegaardFloer.pos_of_isPreconnected_of_ne_zero isPreconnected_univ
      hcont0.continuousOn (fun s _ => hne0 s) (mem_univ 1) (mem_univ (-1)) hgt
    nlinarith

/-! ### The two great circles and the two pointed diagrams -/

/-- The lower circle: the great circle `u ↦ (re u, 0, im u, 0)` of the equatorial sphere, in the
great 2-sphere `x₁ = 0`. -/
def lowerCircle (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[(u : ℂ).re, 0, (u : ℂ).im, 0], mem_sphere_fin_four (by
    have h := Complex.sq_norm (u : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linarith)⟩

/-- The upper circle: the great circle `u ↦ (0, re u, im u, 0)` of the equatorial sphere, in the
great 2-sphere `x₀ = 0`. -/
def upperCircle (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[0, (u : ℂ).re, (u : ℂ).im, 0], mem_sphere_fin_four (by
    have h := Complex.sq_norm (u : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linarith)⟩

/-- The points of the upper circle are the points of the equatorial sphere with `x₀ = 0`. -/
theorem mem_circleSet_upperCircle {ι : Type*} [Nonempty ι]
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ circleSet (fun _ : ι => upperCircle) ↔ x.1 0 = 0 ∧ x.1 3 = 0 := by
  rw [mem_circleSet_equator (a := 0) (b := 1) (by norm_num)
    (fun _ u => by rw [zero_mul, one_mul]; rfl), zero_mul, one_mul]

/-- The coordinate `x₀` of the crossing points of the first kind. -/
theorem wPt_zero (i : Fin 2) : (wPt i).1 0 = -(sign i * (√2 / 2)) := by
  rw [coe_wPt]
  rfl

/-- The coordinate `x₁` of the crossing points of the first kind. -/
theorem wPt_one (i : Fin 2) : (wPt i).1 1 = sign i * (√2 / 2) := by
  rw [coe_wPt]
  rfl

/-- The coordinate `x₀` of the crossing points of the second kind. -/
theorem zPt_zero (i : Fin 2) : (zPt i).1 0 = sign i * (√2 / 2) := by
  rw [coe_zPt]
  rfl

/-- The coordinate `x₁` of the crossing points of the second kind. -/
theorem zPt_one (i : Fin 2) : (zPt i).1 1 = sign i * (√2 / 2) := by
  rw [coe_zPt]
  rfl

/-- The two great circles and the two points where the knot passes from the lower to the upper
hemisphere form a pointed Heegaard diagram of genus zero with two basepoints. -/
theorem isPointedHeegaardDiagram_wPt :
    IsPointedHeegaardDiagram 0 2 lower upper (fun _ => lowerCircle) (fun _ => upperCircle)
      wPt := by
  have hr := sqrt_two_div_two_pos
  refine isPointedHeegaardDiagram_greatCircles_of_mul_neg (fun _ _ => rfl) (fun _ _ => rfl)
    wPt_three ?_ ?_
  · rw [wPt_zero, wPt_zero, sign_zero, sign_one]
    nlinarith
  · rw [wPt_one, wPt_one, sign_zero, sign_one]
    nlinarith

/-- The two great circles and the two points where the knot passes from the upper to the lower
hemisphere form a pointed Heegaard diagram of genus zero with two basepoints. -/
theorem isPointedHeegaardDiagram_zPt :
    IsPointedHeegaardDiagram 0 2 lower upper (fun _ => lowerCircle) (fun _ => upperCircle)
      zPt := by
  have hr := sqrt_two_div_two_pos
  refine isPointedHeegaardDiagram_greatCircles_of_mul_neg (fun _ _ => rfl) (fun _ _ => rfl)
    zPt_three ?_ ?_
  · rw [zPt_zero, zPt_zero, sign_zero, sign_one]
    nlinarith
  · rw [zPt_one, zPt_one, sign_zero, sign_one]
    nlinarith

/-- The upper circle also bounds a disc in the lower hemisphere. -/
theorem exists_lower_disc_upperCircle :
    ∃ F : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsEmbedding F ∧
      range F ⊆ lower ∧ (∀ z : closedBall (0 : ℂ) 1, F z ∈ upper ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = upperCircle u := by
  obtain ⟨F, hF, h3, hFu⟩ := exists_equator_disc (a := 0) (b := 1) (σ := 1) (by norm_num)
    (by norm_num) (γ := upperCircle) (fun u => by rw [zero_mul, one_mul]; rfl)
  refine ⟨F, hF, ?_, fun z => ?_, hFu⟩
  · rintro _ ⟨z, rfl⟩
    rw [mem_lower_iff, h3, one_mul]
    exact Real.sqrt_nonneg _
  · rw [mem_upper_iff, h3, one_mul]
    exact sqrt_one_sub_sq_le_zero_iff (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)

/-- The lower circle also bounds a disc in the upper hemisphere. -/
theorem exists_upper_disc_lowerCircle :
    ∃ F : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsEmbedding F ∧
      range F ⊆ upper ∧ (∀ z : closedBall (0 : ℂ) 1, F z ∈ lower ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = lowerCircle u := by
  obtain ⟨F, hF, h3, hFu⟩ := exists_equator_disc (a := 1) (b := 0) (σ := -1) (by norm_num)
    (by norm_num) (γ := lowerCircle) (fun u => by rw [zero_mul, one_mul]; rfl)
  refine ⟨F, hF, ?_, fun z => ?_, hFu⟩
  · rintro _ ⟨z, rfl⟩
    rw [mem_upper_iff, h3]
    linarith [Real.sqrt_nonneg (1 - ‖(z : ℂ)‖ ^ 2)]
  · rw [mem_lower_iff, h3,
      ← sqrt_one_sub_sq_le_zero_iff (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)]
    constructor <;> intro h <;> linarith

/-- With the two great circles exchanged, the crossing points of the first kind still give a
pointed Heegaard diagram: either circle bounds a disc in either hemisphere. -/
theorem isPointedHeegaardDiagram_swap_wPt :
    IsPointedHeegaardDiagram 0 2 lower upper (fun _ => upperCircle) (fun _ => lowerCircle)
      wPt :=
  isPointedHeegaardDiagram_wPt.swap_circles (fun _ => exists_lower_disc_upperCircle)
    fun _ => exists_upper_disc_lowerCircle

/-- With the two great circles exchanged, the crossing points of the second kind still give a
pointed Heegaard diagram. -/
theorem isPointedHeegaardDiagram_swap_zPt :
    IsPointedHeegaardDiagram 0 2 lower upper (fun _ => upperCircle) (fun _ => lowerCircle)
      zPt :=
  isPointedHeegaardDiagram_zPt.swap_circles (fun _ => exists_lower_disc_upperCircle)
    fun _ => exists_upper_disc_lowerCircle

end UnknotTwoBridge

end Manifold3

end
