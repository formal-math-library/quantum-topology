/-
The chart of the thickened torus in real projective three-space.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.CircleSqrt
import Canon.Lemmas.Manifold3.CliffordChart
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Torus.Covering
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The torus chart of projective space

The map `Skein.RP3.torusChart` sends the point `((l, m), t)` of the thickened torus to the point
`[cos θ · a, sin θ · a / m]` of real projective three-space, where `a² = l` and
`θ = Skein.RP3.angle t` runs through the open quarter turn.  This file shows that it is a smooth,
injective, orientation-preserving map onto the complement of the two circles `w = 0` and `z = 0`.

Smoothness and orientation are read in angular coordinates: the covering
`Skein.RP3.angularCover : p ↦ ((e^{2 i p 1}, e^{i (p 1 - p 0)}), p 2)` of the thickened torus by
`ℝ³` preserves orientation and has smooth local sections, and the torus chart composed with it is
the projection of the unit sphere of `ℝ⁴` composed with the map
`Skein.RP3.angularChart : p ↦ (cos θ · e^{i p 1}, sin θ · e^{i p 0})`, `θ = angle (p 2)`, whose
position vector and partial derivatives form a frame of determinant
`cos θ · sin θ / (2 (1 + (p 2)²)) > 0`.

## Main results

* `Skein.RP3.injective_torusChart`: the torus chart is injective.
* `Skein.RP3.range_torusChart`: its range is the complement of the two core circles.
* `Skein.RP3.contMDiff_torusChart`: it is smooth.
* `Skein.RP3.preserves_torusChart`: it carries the orientation of the thickened torus to
  `Skein.RP3.modelOrientation`.
* `Skein.RP3.angularCover`, `Skein.RP3.angularChart`, `Skein.RP3.torusChart_angularCover`: the
  angular coordinates, with `Skein.RP3.preserves_angularCover`,
  `Skein.RP3.hasSmoothSections_angularCover`, `Skein.RP3.contMDiff_angularChart` and
  `Skein.RP3.preserves_angularChart`.
-/

open Metric Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Skein.RP3

/-! ### Points on the lines of the vectors `(cos θ · a, sin θ · b)` -/

/-- The point on the line of a unit vector is the image of the vector. -/
theorem point_eq_projectiveCover {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1) :
    point v = Manifold3.projectiveCover ⟨v, mem_sphere_zero_iff_norm.2 hv⟩ :=
  point_coe ⟨v, mem_sphere_zero_iff_norm.2 hv⟩

/-- The colatitude of a level is positive. -/
theorem angle_pos (t : ℝ) : 0 < angle t := by
  unfold angle
  linarith [Real.neg_pi_div_two_lt_arctan t]

/-- The colatitude of a level is less than a quarter turn. -/
theorem angle_lt (t : ℝ) : angle t < π / 2 := by
  unfold angle
  linarith [Real.arctan_lt_pi_div_two t]

/-- The cosine of the colatitude of a level is positive. -/
theorem cos_angle_pos (t : ℝ) : 0 < Real.cos (angle t) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [angle_pos t, Real.pi_pos], angle_lt t⟩

/-- The sine of the colatitude of a level is positive. -/
theorem sin_angle_pos (t : ℝ) : 0 < Real.sin (angle t) :=
  Real.sin_pos_of_pos_of_lt_pi (angle_pos t) (by linarith [angle_lt t, Real.pi_pos])

/-- Distinct levels have distinct colatitudes. -/
theorem angle_injective : Injective angle := by
  intro t t' h
  unfold angle at h
  exact Real.arctan_injective (by linarith)

/-- Two vectors `(cos θ · a, sin θ · b)` with `θ` in the open quarter turn are equal only if
their parameters are. -/
theorem torusVec_eq {θ θ' : ℝ} {a b a' b' : Circle} (hθ : θ ∈ Ioo 0 (π / 2))
    (hθ' : θ' ∈ Ioo 0 (π / 2)) (h : torusVec θ' a' b' = torusVec θ a b) :
    θ' = θ ∧ a' = a ∧ b' = b := by
  have hπ := Real.pi_pos
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have hc' : 0 < Real.cos θ' := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ'.1], hθ'.2⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
  have ha := Circle.normSq_coe a
  have ha' := Circle.normSq_coe a'
  rw [Complex.normSq_apply] at ha ha'
  have e0 : Real.cos θ' * (a' : ℂ).re = Real.cos θ * (a : ℂ).re := by
    simpa [torusVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have e1 : Real.cos θ' * (a' : ℂ).im = Real.cos θ * (a : ℂ).im := by
    simpa [torusVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have e2 : Real.sin θ' * (b' : ℂ).re = Real.sin θ * (b : ℂ).re := by
    simpa [torusVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have e3 : Real.sin θ' * (b' : ℂ).im = Real.sin θ * (b : ℂ).im := by
    simpa [torusVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  have hsq : Real.cos θ' ^ 2 = Real.cos θ ^ 2 := by
    calc Real.cos θ' ^ 2
        = (Real.cos θ' * (a' : ℂ).re) ^ 2 + (Real.cos θ' * (a' : ℂ).im) ^ 2 := by
          linear_combination (-Real.cos θ' ^ 2) * ha'
      _ = Real.cos θ ^ 2 := by
          rw [e0, e1]
          linear_combination Real.cos θ ^ 2 * ha
  have hcc : Real.cos θ' = Real.cos θ := (pow_left_inj₀ hc'.le hc.le two_ne_zero).1 hsq
  have hθθ : θ' = θ :=
    Real.injOn_cos ⟨hθ'.1.le, by linarith [hθ'.2]⟩ ⟨hθ.1.le, by linarith [hθ.2]⟩ hcc
  subst hθθ
  refine ⟨rfl, Circle.ext (Complex.ext ?_ ?_), Circle.ext (Complex.ext ?_ ?_)⟩
  · exact mul_left_cancel₀ hc.ne' e0
  · exact mul_left_cancel₀ hc.ne' e1
  · exact mul_left_cancel₀ hs.ne' e2
  · exact mul_left_cancel₀ hs.ne' e3

/-- Two vectors `(cos θ · a, sin θ · b)` with `θ` in the open quarter turn span the same line
only if their parameters agree up to the sign of `(a, b)`. -/
theorem point_torusVec_eq {θ θ' : ℝ} {a b a' b' : Circle} (hθ : θ ∈ Ioo 0 (π / 2))
    (hθ' : θ' ∈ Ioo 0 (π / 2)) (h : point (torusVec θ a b) = point (torusVec θ' a' b')) :
    θ' = θ ∧ ((a' = a ∧ b' = b) ∨ (a' = -a ∧ b' = -b)) := by
  rcases (point_eq_point_iff_of_norm_eq_one (norm_torusVec θ a b)
    (norm_torusVec θ' a' b')).1 h with h | h
  · obtain ⟨h1, h2, h3⟩ := torusVec_eq hθ hθ' h
    exact ⟨h1, Or.inl ⟨h2, h3⟩⟩
  · rw [← torusVec_neg] at h
    obtain ⟨h1, h2, h3⟩ := torusVec_eq hθ hθ' h
    exact ⟨h1, Or.inr ⟨h2, h3⟩⟩

/-! ### The torus chart: injectivity and range -/

/-- S1. The torus chart is injective. -/
theorem injective_torusChart : Injective torusChart := by
  rintro ⟨⟨l, m⟩, t⟩ ⟨⟨l', m'⟩, t'⟩ h
  unfold torusChart at h
  simp only at h
  obtain ⟨h1, h2⟩ := point_torusVec_eq ⟨angle_pos t, angle_lt t⟩ ⟨angle_pos t', angle_lt t'⟩ h
  have ht : t' = t := angle_injective h1
  have hl : l' = l ∧ m' = m := by
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · refine ⟨by rw [← circleSqrt_sq l', h3, circleSqrt_sq], ?_⟩
      rw [h3] at h4
      exact div_right_injective h4
    · refine ⟨by rw [← circleSqrt_sq l', h3, neg_sq, circleSqrt_sq], ?_⟩
      rw [h3, neg_div, neg_inj] at h4
      exact div_right_injective h4
  rw [ht, hl.1, hl.2]

/-- The image of the torus chart misses the circle `w = 0`. -/
theorem point_torusVec_notMem_coreA (t : ℝ) (a b : Circle) :
    point (torusVec (angle t) a b) ∉ coreA := by
  rw [point_eq_projectiveCover (norm_torusVec _ _ _)]
  intro h
  have h' := (Manifold3.projectiveCover_mem_image_iff
    (S := {x | (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0})
    (by intro x hx; simpa using hx)).1 h
  have hb := Circle.normSq_coe b
  rw [Complex.normSq_apply] at hb
  obtain ⟨h2, h3⟩ := h'
  have h2' : Real.sin (angle t) * (b : ℂ).re = 0 := by simpa [torusVec] using h2
  have h3' : Real.sin (angle t) * (b : ℂ).im = 0 := by simpa [torusVec] using h3
  have hs := (sin_angle_pos t).ne'
  rw [(mul_eq_zero.1 h2').resolve_left hs, (mul_eq_zero.1 h3').resolve_left hs] at hb
  simp at hb

/-- The image of the torus chart misses the circle `z = 0`. -/
theorem point_torusVec_notMem_coreB (t : ℝ) (a b : Circle) :
    point (torusVec (angle t) a b) ∉ coreB := by
  rw [point_eq_projectiveCover (norm_torusVec _ _ _)]
  intro h
  have h' := (Manifold3.projectiveCover_mem_image_iff
    (S := {x | (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 1 = 0})
    (by intro x hx; simpa using hx)).1 h
  have ha := Circle.normSq_coe a
  rw [Complex.normSq_apply] at ha
  obtain ⟨h0, h1⟩ := h'
  have h0' : Real.cos (angle t) * (a : ℂ).re = 0 := by simpa [torusVec] using h0
  have h1' : Real.cos (angle t) * (a : ℂ).im = 0 := by simpa [torusVec] using h1
  have hc := (cos_angle_pos t).ne'
  rw [(mul_eq_zero.1 h0').resolve_left hc, (mul_eq_zero.1 h1').resolve_left hc] at ha
  simp at ha

/-- Every colatitude in the open quarter turn is the colatitude of a level. -/
theorem exists_angle_eq {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) : ∃ t, angle t = θ := by
  refine ⟨Real.tan (2 * θ - π / 2), ?_⟩
  unfold angle
  rw [Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])]
  ring

/-- S1. The torus chart covers the complement of the two core circles. -/
theorem range_torusChart : range torusChart = (coreA ∪ coreB)ᶜ := by
  ext y
  constructor
  · rintro ⟨⟨⟨l, m⟩, t⟩, rfl⟩
    rintro (h | h)
    · exact point_torusVec_notMem_coreA t _ _ h
    · exact point_torusVec_notMem_coreB t _ _ h
  · intro hy
    obtain ⟨x, rfl⟩ := Manifold3.projectiveCover_surjective y
    set z : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ with hz
    set w : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ with hw
    have hz0 : z ≠ 0 := by
      intro h0
      refine hy (Or.inr (mem_image_of_mem _ ⟨?_, ?_⟩))
      · exact congrArg Complex.re h0
      · exact congrArg Complex.im h0
    have hw0 : w ≠ 0 := by
      intro h0
      refine hy (Or.inl (mem_image_of_mem _ ⟨?_, ?_⟩))
      · exact congrArg Complex.re h0
      · exact congrArg Complex.im h0
    have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hsum : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
      have h1 : ‖(x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by rw [hx, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      linarith
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hρ : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hr1 : ‖z‖ < 1 := by nlinarith
    have hcos : Real.cos (Real.arccos ‖z‖) = ‖z‖ := Real.cos_arccos (by linarith) hr1.le
    have hsin : Real.sin (Real.arccos ‖z‖) = ‖w‖ := by
      rw [Real.sin_arccos, show 1 - ‖z‖ ^ 2 = ‖w‖ ^ 2 by linarith, Real.sqrt_sq hρ.le]
    obtain ⟨t, ht⟩ := exists_angle_eq
      ⟨Real.arccos_pos.2 hr1, Real.arccos_lt_pi_div_two.2 hr⟩
    have hza : (‖z‖ : ℂ) * (Circle.exp (Complex.arg z) : ℂ) = z := by
      rw [Circle.coe_exp]
      exact Complex.norm_mul_exp_arg_mul_I z
    have hwb : (‖w‖ : ℂ) * (Circle.exp (Complex.arg w) : ℂ) = w := by
      rw [Circle.coe_exp]
      exact Complex.norm_mul_exp_arg_mul_I w
    refine ⟨((Circle.exp (Complex.arg z) ^ 2,
      Circle.exp (Complex.arg z) / Circle.exp (Complex.arg w)), t), ?_⟩
    rw [torusChart_sq_div, ht, point_eq_projectiveCover (norm_torusVec _ _ _)]
    congr 1
    apply Subtype.ext
    have e0 : ‖z‖ * (Circle.exp (Complex.arg z) : ℂ).re = (x : EuclideanSpace ℝ (Fin 4)) 0 := by
      rw [← Complex.re_ofReal_mul, hza]
    have e1 : ‖z‖ * (Circle.exp (Complex.arg z) : ℂ).im = (x : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [← Complex.im_ofReal_mul, hza]
    have e2 : ‖w‖ * (Circle.exp (Complex.arg w) : ℂ).re = (x : EuclideanSpace ℝ (Fin 4)) 2 := by
      rw [← Complex.re_ofReal_mul, hwb]
    have e3 : ‖w‖ * (Circle.exp (Complex.arg w) : ℂ).im = (x : EuclideanSpace ℝ (Fin 4)) 3 := by
      rw [← Complex.im_ofReal_mul, hwb]
    ext i
    fin_cases i
    · exact (congrArg (· * (Circle.exp (Complex.arg z) : ℂ).re) hcos).trans e0
    · exact (congrArg (· * (Circle.exp (Complex.arg z) : ℂ).im) hcos).trans e1
    · exact (congrArg (· * (Circle.exp (Complex.arg w) : ℂ).re) hsin).trans e2
    · exact (congrArg (· * (Circle.exp (Complex.arg w) : ℂ).im) hsin).trans e3

/-! ### Angular coordinates -/

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four

/-- The covering of the thickened torus by `ℝ³` in which the torus chart reads
`p ↦ [cos θ · e^{i p 1}, sin θ · e^{i p 0}]`, `θ = angle (p 2)`: the point `p` goes to
`((e^{2 i p 1}, e^{i (p 1 - p 0)}), p 2)`. -/
def angularCover (p : EuclideanSpace ℝ (Fin 3)) : (Circle × Circle) × ℝ :=
  (Prod.map Circle.exp Circle.exp (0 * p 0 + 2 * p 1, -1 * p 0 + 1 * p 1), p 2)

/-- The torus chart in angular coordinates, as a map into `ℝ⁴`:
`p ↦ (cos θ · e^{i p 1}, sin θ · e^{i p 0})` with `θ = angle (p 2)`. -/
def angularMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos (angle (p 2)) * Real.cos (p 1), Real.cos (angle (p 2)) * Real.sin (p 1),
    Real.sin (angle (p 2)) * Real.cos (p 0), Real.sin (angle (p 2)) * Real.sin (p 0)]

theorem angularMap_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    angularMap p 0 = Real.cos (angle (p 2)) * Real.cos (p 1) := rfl

theorem angularMap_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    angularMap p 1 = Real.cos (angle (p 2)) * Real.sin (p 1) := rfl

theorem angularMap_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    angularMap p 2 = Real.sin (angle (p 2)) * Real.cos (p 0) := rfl

theorem angularMap_apply_three (p : EuclideanSpace ℝ (Fin 3)) :
    angularMap p 3 = Real.sin (angle (p 2)) * Real.sin (p 0) := rfl

/-- The chart in angular coordinates is the vector `(cos θ · e^{i p 1}, sin θ · e^{i p 0})`. -/
theorem angularMap_eq (p : EuclideanSpace ℝ (Fin 3)) :
    angularMap p = torusVec (angle (p 2)) (Circle.exp (p 1)) (Circle.exp (p 0)) :=
  (torusVec_exp _ _ _).symm

/-- The chart in angular coordinates takes values in the unit sphere. -/
theorem norm_angularMap (p : EuclideanSpace ℝ (Fin 3)) : ‖angularMap p‖ = 1 := by
  rw [angularMap_eq]
  exact norm_torusVec _ _ _

/-- The torus chart in angular coordinates, as a map into the unit sphere of `ℝ⁴`. -/
def angularChart (p : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨angularMap p, mem_sphere_zero_iff_norm.2 (norm_angularMap p)⟩

/-- The torus chart composed with the covering by `ℝ³` is the projection of the sphere composed
with the chart in angular coordinates. -/
theorem torusChart_angularCover (p : EuclideanSpace ℝ (Fin 3)) :
    torusChart (angularCover p) = Manifold3.projectiveCover (angularChart p) := by
  have h : angularCover p =
      ((Circle.exp (p 1) ^ 2, Circle.exp (p 1) / Circle.exp (p 0)), p 2) := by
    unfold angularCover
    simp only [Prod.map_apply]
    rw [← Circle.exp_sub, sq, ← Circle.exp_add]
    congr 3 <;> ring
  rw [h, torusChart_sq_div, point_eq_projectiveCover (norm_torusVec _ _ _)]
  congr 1
  exact Subtype.ext (angularMap_eq p).symm

/-- The same as an equality of maps. -/
theorem torusChart_comp_angularCover :
    torusChart ∘ angularCover = Manifold3.projectiveCover ∘ angularChart :=
  funext torusChart_angularCover

/-- The chart in angular coordinates is smooth, as a map into `ℝ⁴`. -/
theorem contDiff_angularMap : ContDiff ℝ ∞ angularMap := by
  rw [contDiff_euclidean]
  intro i
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hφ : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => angle (v 2) := by
    unfold angle
    exact contDiff_const.add ((hp 2).arctan.div_const 2)
  fin_cases i
  · exact hφ.cos.mul (hp 1).cos
  · exact hφ.cos.mul (hp 1).sin
  · exact hφ.sin.mul (hp 0).cos
  · exact hφ.sin.mul (hp 0).sin

/-- The chart in angular coordinates is smooth, as a map into the sphere. -/
theorem contMDiff_angularChart : ContMDiff (𝓡 3) (𝓡 3) ∞ angularChart :=
  ContMDiff.codRestrict_sphere (n := 3) (contMDiff_iff_contDiff.2 contDiff_angularMap)
    fun v => mem_sphere_zero_iff_norm.2 (norm_angularMap v)

/-- The covering of the thickened torus by `ℝ³` is smooth. -/
theorem contMDiff_angularCover :
    ContMDiff (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ angularCover := by
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) => 0 * p 0 + 2 * p 1) :=
    ContDiff.contMDiff (by fun_prop)
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) => -1 * p 0 + 1 * p 1) :=
    ContDiff.contMDiff (by fun_prop)
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p 2) :=
    ContDiff.contMDiff (by fun_prop)
  exact ((contMDiff_circleExp.comp h0).prodMk (contMDiff_circleExp.comp h1)).prodMk h2

/-- The covering of the thickened torus by `ℝ³` preserves orientation. -/
theorem preserves_angularCover :
    (Manifold.Orientation.euclidean 3).Preserves
      (Surface.torusOrientation.prod Manifold3.realLine) angularCover :=
  Skein.preserves_planeChart_linear (o := Surface.torusOrientation)
    (ψ := Prod.map Circle.exp Circle.exp) (fun q => Manifold.mdifferentiableAt_torusCover q)
    Surface.preserves_torusCover (a := 0) (b := 2) (c := -1) (d := 1) (by norm_num)

/-- The covering of the thickened torus by `ℝ³` has a section through every point that is
smooth at that point, made of branches of the argument. -/
theorem hasSmoothSections_angularCover :
    SmoothCover.HasSmoothSections (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ angularCover := by
  rintro ⟨⟨l₀, m₀⟩, t₀⟩
  refine ⟨fun x => !₂[Manifold.circleSection l₀ x.1.1 / 2 - Manifold.circleSection m₀ x.1.2,
    Manifold.circleSection l₀ x.1.1 / 2, x.2], ?_, ?_⟩
  · rintro ⟨⟨l, m⟩, t⟩
    have h0 : 0 * (Manifold.circleSection l₀ l / 2 - Manifold.circleSection m₀ m) +
        2 * (Manifold.circleSection l₀ l / 2) = Manifold.circleSection l₀ l := by ring
    have h1 : -1 * (Manifold.circleSection l₀ l / 2 - Manifold.circleSection m₀ m) +
        1 * (Manifold.circleSection l₀ l / 2) = Manifold.circleSection m₀ m := by ring
    change ((Circle.exp (0 * (Manifold.circleSection l₀ l / 2 - Manifold.circleSection m₀ m) +
        2 * (Manifold.circleSection l₀ l / 2)),
      Circle.exp (-1 * (Manifold.circleSection l₀ l / 2 - Manifold.circleSection m₀ m) +
        1 * (Manifold.circleSection l₀ l / 2))), t) = ((l, m), t)
    rw [h0, h1, Manifold.circleExp_circleSection, Manifold.circleExp_circleSection]
  · have hl : ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun x : (Circle × Circle) × ℝ => Manifold.circleSection l₀ x.1.1) ((l₀, m₀), t₀) :=
      ContMDiffAt.comp (x := ((l₀, m₀), t₀)) (Manifold.contMDiffAt_circleSection l₀)
        (contMDiffAt_fst.comp _ contMDiffAt_fst)
    have hm : ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun x : (Circle × Circle) × ℝ => Manifold.circleSection m₀ x.1.2) ((l₀, m₀), t₀) :=
      ContMDiffAt.comp (x := ((l₀, m₀), t₀)) (Manifold.contMDiffAt_circleSection m₀)
        (contMDiffAt_snd.comp _ contMDiffAt_fst)
    have hpi : ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin 3 → ℝ) ∞
        (fun x : (Circle × Circle) × ℝ =>
          ![Manifold.circleSection l₀ x.1.1 / 2 - Manifold.circleSection m₀ x.1.2,
            Manifold.circleSection l₀ x.1.1 / 2, x.2]) ((l₀, m₀), t₀) := by
      refine contMDiffAt_pi_space.2 fun i => ?_
      fin_cases i
      · exact (hl.div_const 2).sub hm
      · exact hl.div_const 2
      · exact contMDiffAt_snd
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.contMDiffAt.comp _ hpi

/-- S1. The torus chart is smooth. -/
theorem contMDiff_torusChart :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ torusChart := by
  refine hasSmoothSections_angularCover.contMDiff_of_comp ?_
  rw [torusChart_comp_angularCover]
  exact (Manifold3.contMDiff_projectiveCover.of_le le_top).comp contMDiff_angularChart

/-! ### The differential of the chart in angular coordinates -/

/-- The derivative of the colatitude. -/
theorem hasDerivAt_angle_add (z : ℝ) :
    HasDerivAt (fun t : ℝ => angle (z + t)) (1 / (1 + z ^ 2) / 2) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => z + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add z
  unfold angle
  exact ((h1.arctan.div_const 2).const_add (π / 4)).congr_deriv (by ring)

/-- The derivative of the cosine of the colatitude. -/
theorem hasDerivAt_cos_angle_add (z : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (angle (z + t)))
      (-Real.sin (angle z) * (1 / (1 + z ^ 2) / 2)) 0 :=
  (hasDerivAt_angle_add z).cos.congr_deriv (by rw [add_zero])

/-- The derivative of the sine of the colatitude. -/
theorem hasDerivAt_sin_angle_add (z : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (angle (z + t)))
      (Real.cos (angle z) * (1 / (1 + z ^ 2) / 2)) 0 :=
  (hasDerivAt_angle_add z).sin.congr_deriv (by rw [add_zero])

/-- The derivative of the cosine along a translate of the line. -/
theorem hasDerivAt_cos_add (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (x + t)) (-Real.sin x) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_add x).cos

/-- The derivative of the sine along a translate of the line. -/
theorem hasDerivAt_sin_add (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (x + t)) (Real.cos x) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_add x).sin

/-- The chart in angular coordinates is differentiable. -/
theorem differentiableAt_angularMap (v : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ angularMap v :=
  (contDiff_angularMap.differentiable (by simp)).differentiableAt

/-- The first partial derivative of the chart in angular coordinates. -/
theorem fderiv_angularMap_single_zero (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ angularMap v (EuclideanSpace.single 0 1) =
      !₂[0, 0, Real.sin (angle (v 2)) * -Real.sin (v 0),
        Real.sin (angle (v 2)) * Real.cos (v 0)] := by
  have hd := differentiableAt_angularMap v
  ext i
  fin_cases i
  · refine Manifold3.fderiv_single_apply_eq hd 0 0 ?_
    refine (hasDerivAt_const (0 : ℝ) (angularMap v 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [angularMap_apply_zero]
  · refine Manifold3.fderiv_single_apply_eq hd 0 1 ?_
    refine (hasDerivAt_const (0 : ℝ) (angularMap v 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [angularMap_apply_one]
  · refine Manifold3.fderiv_single_apply_eq hd 0 2 ?_
    refine ((hasDerivAt_cos_add (v 0)).const_mul
      (Real.sin (angle (v 2)))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [angularMap_apply_two]
  · refine Manifold3.fderiv_single_apply_eq hd 0 3 ?_
    refine ((hasDerivAt_sin_add (v 0)).const_mul
      (Real.sin (angle (v 2)))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [angularMap_apply_three]

/-- The second partial derivative of the chart in angular coordinates. -/
theorem fderiv_angularMap_single_one (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ angularMap v (EuclideanSpace.single 1 1) =
      !₂[Real.cos (angle (v 2)) * -Real.sin (v 1), Real.cos (angle (v 2)) * Real.cos (v 1),
        0, 0] := by
  have hd := differentiableAt_angularMap v
  ext i
  fin_cases i
  · refine Manifold3.fderiv_single_apply_eq hd 1 0 ?_
    refine ((hasDerivAt_cos_add (v 1)).const_mul
      (Real.cos (angle (v 2)))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [angularMap_apply_zero]
  · refine Manifold3.fderiv_single_apply_eq hd 1 1 ?_
    refine ((hasDerivAt_sin_add (v 1)).const_mul
      (Real.cos (angle (v 2)))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [angularMap_apply_one]
  · refine Manifold3.fderiv_single_apply_eq hd 1 2 ?_
    refine (hasDerivAt_const (0 : ℝ) (angularMap v 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [angularMap_apply_two]
  · refine Manifold3.fderiv_single_apply_eq hd 1 3 ?_
    refine (hasDerivAt_const (0 : ℝ) (angularMap v 3)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [angularMap_apply_three]

/-- The third partial derivative of the chart in angular coordinates. -/
theorem fderiv_angularMap_single_two (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ angularMap v (EuclideanSpace.single 2 1) =
      !₂[-Real.sin (angle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) * Real.cos (v 1),
        -Real.sin (angle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) * Real.sin (v 1),
        Real.cos (angle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) * Real.cos (v 0),
        Real.cos (angle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) * Real.sin (v 0)] := by
  have hd := differentiableAt_angularMap v
  ext i
  fin_cases i
  · refine Manifold3.fderiv_single_apply_eq hd 2 0 ?_
    refine ((hasDerivAt_cos_angle_add (v 2)).mul_const
      (Real.cos (v 1))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [angularMap_apply_zero]
  · refine Manifold3.fderiv_single_apply_eq hd 2 1 ?_
    refine ((hasDerivAt_cos_angle_add (v 2)).mul_const
      (Real.sin (v 1))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [angularMap_apply_one]
  · refine Manifold3.fderiv_single_apply_eq hd 2 2 ?_
    refine ((hasDerivAt_sin_angle_add (v 2)).mul_const
      (Real.cos (v 0))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [angularMap_apply_two]
  · refine Manifold3.fderiv_single_apply_eq hd 2 3 ?_
    refine ((hasDerivAt_sin_angle_add (v 2)).mul_const
      (Real.sin (v 0))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [angularMap_apply_three]

/-- The chart in angular coordinates preserves orientation, for the standard orientations of
`ℝ³` and of the 3-sphere. -/
theorem preserves_angularChart :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) angularChart := by
  intro v
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) angularChart v :=
    contMDiff_angularChart.mdifferentiableAt (by simp)
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hf]
  have hcons : (Fin.cons ((angularChart v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) (fun j : Fin 3 => fderiv ℝ (fun y =>
          ((angularChart y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4))) v (EuclideanSpace.single j (1 : ℝ))) :
        Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![angularMap v, fderiv ℝ angularMap v (EuclideanSpace.single 0 1),
        fderiv ℝ angularMap v (EuclideanSpace.single 1 1),
        fderiv ℝ angularMap v (EuclideanSpace.single 2 1)] := by
    ext j : 1
    fin_cases j <;> rfl
  rw [hcons, Manifold3.det_basisFun_fin_four, fderiv_angularMap_single_zero,
    fderiv_angularMap_single_one, fderiv_angularMap_single_two]
  simp only [angularMap_apply_zero, angularMap_apply_one, angularMap_apply_two,
    angularMap_apply_three]
  simp
  have hc := cos_angle_pos (v 2)
  have hs := sin_angle_pos (v 2)
  have hF : 0 < (1 + v 2 ^ 2)⁻¹ / 2 := by positivity
  have h0 := Real.cos_sq_add_sin_sq (v 0)
  have h1 := Real.cos_sq_add_sin_sq (v 1)
  have h2 := Real.cos_sq_add_sin_sq (angle (v 2))
  refine lt_of_lt_of_eq (?_ : 0 < Real.cos (angle (v 2)) * Real.sin (angle (v 2)) *
    (Real.cos (v 0) ^ 2 + Real.sin (v 0) ^ 2) * (Real.cos (v 1) ^ 2 + Real.sin (v 1) ^ 2) *
    (Real.cos (angle (v 2)) ^ 2 + Real.sin (angle (v 2)) ^ 2) * ((1 + v 2 ^ 2)⁻¹ / 2)) (by ring)
  rw [h0, h1, h2]
  simp only [mul_one]
  exact mul_pos (mul_pos hc hs) hF

/-- S1. The torus chart preserves orientation. -/
theorem preserves_torusChart :
    (thickenedOrientation Surface.torusOrientation).Preserves modelOrientation torusChart := by
  intro q
  obtain ⟨p, rfl⟩ := hasSmoothSections_angularCover.surjective q
  refine Manifold.Orientation.PreservesAt.of_comp_right (preserves_angularCover p) ?_
    (contMDiff_torusChart.mdifferentiableAt (by simp))
    (contMDiff_angularCover.mdifferentiableAt (by simp))
  rw [torusChart_comp_angularCover]
  exact (Manifold3.preserves_projectiveCover _).comp (preserves_angularChart p)
    ((Manifold3.contMDiff_projectiveCover _).mdifferentiableAt (by simp))
    (contMDiff_angularChart.mdifferentiableAt (by simp))

end Skein.RP3
