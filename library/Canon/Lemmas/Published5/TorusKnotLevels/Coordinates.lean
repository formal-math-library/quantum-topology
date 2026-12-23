/-
Coordinates on the 3-sphere around the torus knot `(z, z²)` of the Clifford torus.
-/
import Canon.Lemmas.Topology.CliffordSplitting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Coordinates around a torus knot on the Clifford torus

A point of the unit sphere of `ℝ⁴` is written as a pair of complex numbers `(a, b)` with
`|a|² + |b|² = 1`.  Off the two circles `a = 0` and `b = 0` the arguments of `a` and `b` and the
angle `φ` with `|a| = cos φ` and `|b| = sin φ` are coordinates.  The map `tube` describes the sphere
around the knot of the points `(z, z²) / √2` of the Clifford torus `φ = π / 4`: the real part of its
second argument moves a point along the torus, across the knot, and the imaginary part moves it off
the torus.

## Main definitions and results

* `Published5.TorusKnotLevels.torusCoord`: the coordinates off the two circles.
* `Published5.TorusKnotLevels.tube`: the map `(z, w) ↦ (cos φ · z exp (i re w), sin φ · z²)` with
  `φ = (π + im w) / 4`.
* `Published5.TorusKnotLevels.tube_eq_tube_iff`: when two points have one image.
* `Published5.TorusKnotLevels.exists_chart_tube`: it is a local homeomorphism.
-/

open Metric Set Topology
open scoped Real

noncomputable section

namespace Published5.TorusKnotLevels

/-- The unit sphere of `ℝ⁴`. -/
abbrev Sphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The first complex coordinate. -/
def fst (x : Sphere) : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩

/-- The second complex coordinate. -/
def snd (x : Sphere) : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩

theorem continuous_fst' : Continuous fst := by
  have h : fst = fun x : Sphere => (((x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
      ((x : EuclideanSpace ℝ (Fin 4)) 1 : ℝ) * Complex.I := by
    funext x
    exact (Complex.mk_eq_add_mul_I _ _)
  rw [h]
  fun_prop

theorem continuous_snd' : Continuous snd := by
  have h : snd = fun x : Sphere => (((x : EuclideanSpace ℝ (Fin 4)) 2 : ℝ) : ℂ) +
      ((x : EuclideanSpace ℝ (Fin 4)) 3 : ℝ) * Complex.I := by
    funext x
    exact (Complex.mk_eq_add_mul_I _ _)
  rw [h]
  fun_prop

/-- Two points of the sphere with the same complex coordinates are equal. -/
theorem ext {x y : Sphere} (h₁ : fst x = fst y) (h₂ : snd x = snd y) : x = y := by
  obtain ⟨a, b, h, rfl⟩ := Complex.exists_spherePair_eq x
  obtain ⟨a', b', h', rfl⟩ := Complex.exists_spherePair_eq y
  exact Complex.spherePair_eq_iff.2 ⟨h₁, h₂⟩

theorem norm_sq_add (x : Sphere) : ‖fst x‖ ^ 2 + ‖snd x‖ ^ 2 = 1 := by
  obtain ⟨a, b, h, rfl⟩ := Complex.exists_spherePair_eq x
  exact h

theorem norm_mul_circle {r : ℝ} (hr : 0 ≤ r) (u : Circle) : ‖(r : ℂ) * (u : ℂ)‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

theorem norm_sq_mul_circle (r : ℝ) (u : Circle) : ‖(r : ℂ) * (u : ℂ)‖ ^ 2 = r ^ 2 := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The point with the arguments `q.1` and the radii `cos q.2` and `sin q.2`. -/
def ofTorus (q : (Circle × Circle) × ℝ) : Sphere :=
  Complex.spherePair ((Real.cos q.2 : ℂ) * (q.1.1 : ℂ)) ((Real.sin q.2 : ℂ) * (q.1.2 : ℂ)) (by
    rw [norm_sq_mul_circle, norm_sq_mul_circle]
    exact Real.cos_sq_add_sin_sq _)

theorem fst_ofTorus (q : (Circle × Circle) × ℝ) :
    fst (ofTorus q) = (Real.cos q.2 : ℂ) * (q.1.1 : ℂ) := rfl

theorem snd_ofTorus (q : (Circle × Circle) × ℝ) :
    snd (ofTorus q) = (Real.sin q.2 : ℂ) * (q.1.2 : ℂ) := rfl

theorem continuous_ofTorus : Continuous ofTorus :=
  Complex.continuous_spherePair _ (by fun_prop) (by fun_prop)

/-- The argument of a complex number as a point of the unit circle. -/
def direction (a : ℂ) : Circle := Circle.exp a.arg

theorem coe_direction {a : ℂ} (ha : a ≠ 0) : (direction a : ℂ) = a / ‖a‖ := by
  rw [eq_div_iff (by simpa using ha), direction, Circle.coe_exp, mul_comm,
    Complex.norm_mul_exp_arg_mul_I]

theorem norm_mul_direction (a : ℂ) : (‖a‖ : ℂ) * (direction a : ℂ) = a := by
  rw [direction, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

theorem direction_mul_circle {r : ℝ} (hr : 0 < r) (u : Circle) :
    direction ((r : ℂ) * (u : ℂ)) = u := by
  have h0 : (r : ℂ) * (u : ℂ) ≠ 0 := mul_ne_zero (by simpa using hr.ne') (Circle.coe_ne_zero u)
  apply Circle.ext
  rw [coe_direction h0, norm_mul_circle hr.le, mul_comm, mul_div_assoc,
    div_self (by simpa using hr.ne'), mul_one]

theorem continuousOn_direction : ContinuousOn direction {0}ᶜ := by
  have h : IsInducing fun u : Circle => (u : ℂ) := ⟨rfl⟩
  rw [h.continuousOn_iff]
  have h1 : ContinuousOn (fun a : ℂ => a / (‖a‖ : ℂ)) {0}ᶜ :=
    continuousOn_id.div (by fun_prop) fun a ha => by simpa using ha
  exact h1.congr fun a ha => coe_direction ha

/-- The coordinates of the sphere off the two circles where a complex coordinate vanishes: the
arguments of the two coordinates, and the angle `φ` with the radii `cos φ` and `sin φ`. -/
def torusCoord : OpenPartialHomeomorph ((Circle × Circle) × ℝ) Sphere where
  toFun := ofTorus
  invFun x := ((direction (fst x), direction (snd x)), Real.arcsin ‖snd x‖)
  source := {q | q.2 ∈ Ioo 0 (π / 2)}
  target := {x | fst x ≠ 0 ∧ snd x ≠ 0}
  map_source' q hq := by
    have h1 : 0 < Real.cos q.2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hq.1, Real.pi_pos], hq.2⟩
    have h2 : 0 < Real.sin q.2 := Real.sin_pos_of_pos_of_lt_pi hq.1 (by linarith [hq.2, Real.pi_pos])
    exact ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 h1.ne') (Circle.coe_ne_zero _),
      mul_ne_zero (Complex.ofReal_ne_zero.2 h2.ne') (Circle.coe_ne_zero _)⟩
  map_target' x hx := by
    have h1 : 0 < ‖fst x‖ := norm_pos_iff.2 hx.1
    have h2 : 0 < ‖snd x‖ := norm_pos_iff.2 hx.2
    have h3 : ‖snd x‖ < 1 := by nlinarith [norm_sq_add x]
    exact ⟨Real.arcsin_pos.2 h2, Real.arcsin_lt_pi_div_two.2 h3⟩
  left_inv' q hq := by
    have h1 : 0 < Real.cos q.2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hq.1, Real.pi_pos], hq.2⟩
    have h2 : 0 < Real.sin q.2 := Real.sin_pos_of_pos_of_lt_pi hq.1 (by linarith [hq.2, Real.pi_pos])
    refine Prod.ext (Prod.ext (direction_mul_circle h1 _) (direction_mul_circle h2 _)) ?_
    show Real.arcsin ‖snd (ofTorus q)‖ = q.2
    rw [snd_ofTorus, norm_mul_circle h2.le,
      Real.arcsin_sin (by linarith [hq.1, Real.pi_pos]) hq.2.le]
  right_inv' x hx := by
    have h4 : Real.sin (Real.arcsin ‖snd x‖) = ‖snd x‖ :=
      Real.sin_arcsin (by linarith [norm_nonneg (snd x)])
        (by nlinarith [norm_sq_add x, norm_nonneg (fst x), norm_nonneg (snd x)])
    have h5 : Real.cos (Real.arcsin ‖snd x‖) = ‖fst x‖ := by
      rw [Real.cos_arcsin, show 1 - ‖snd x‖ ^ 2 = ‖fst x‖ ^ 2 by linarith [norm_sq_add x],
        Real.sqrt_sq (norm_nonneg _)]
    apply ext
    · rw [fst_ofTorus]
      simp only [h5]
      exact norm_mul_direction _
    · rw [snd_ofTorus]
      simp only [h4]
      exact norm_mul_direction _
  open_source := isOpen_Ioo.preimage continuous_snd
  open_target := by
    have h1 : IsOpen {x : Sphere | fst x ≠ 0} := isOpen_ne_fun continuous_fst' continuous_const
    have h2 : IsOpen {x : Sphere | snd x ≠ 0} := isOpen_ne_fun continuous_snd' continuous_const
    exact h1.inter h2
  continuousOn_toFun := continuous_ofTorus.continuousOn
  continuousOn_invFun :=
    ((continuousOn_direction.comp continuous_fst'.continuousOn fun _ hx => hx.1).prodMk
      (continuousOn_direction.comp continuous_snd'.continuousOn fun _ hx => hx.2)).prodMk
      (Real.continuous_arcsin.comp continuous_snd'.norm).continuousOn

/-- The sphere around the torus knot `(z, z²) / √2`, which is the image of `w = 0`: the real part
of `w` is the distance along the Clifford torus, and the imaginary part the height above it. -/
def tube (p : Circle × ℂ) : Sphere :=
  ofTorus ((p.1 * Circle.exp p.2.re, p.1 ^ 2), (π + p.2.im) / 4)

theorem continuous_tube : Continuous tube :=
  continuous_ofTorus.comp (by fun_prop)

theorem mem_source {p : Circle × ℂ} (hp : |p.2.im| < π) :
    (((p.1 * Circle.exp p.2.re, p.1 ^ 2), (π + p.2.im) / 4) : (Circle × Circle) × ℝ) ∈
      torusCoord.source := by
  have h := abs_lt.1 hp
  exact ⟨by linarith, by linarith⟩

/-- The points of one image under `tube`. -/
theorem tube_eq_tube_iff {p q : Circle × ℂ} (hp : |p.2.im| < π) (hq : |q.2.im| < π) :
    tube p = tube q ↔ p.1 * Circle.exp p.2.re = q.1 * Circle.exp q.2.re ∧ p.1 ^ 2 = q.1 ^ 2 ∧
      p.2.im = q.2.im := by
  constructor
  · intro h
    have h1 := torusCoord.injOn (mem_source hp) (mem_source hq) h
    simp only [Prod.mk.injEq] at h1
    exact ⟨h1.1.1, h1.1.2, by linarith [h1.2]⟩
  · rintro ⟨h1, h2, h3⟩
    simp only [tube, h1, h2, h3]

/-- The linear coordinates of the torus and its height in terms of those of `tube`. -/
def shear : ℝ × ℂ ≃ₜ (ℝ × ℝ) × ℝ where
  toFun q := ((q.1 + q.2.re, 2 * q.1), (π + q.2.im) / 4)
  invFun r := (r.1.2 / 2, ((r.1.1 - r.1.2 / 2 : ℝ) : ℂ) + ((4 * r.2 - π : ℝ) : ℂ) * Complex.I)
  left_inv q := by
    refine Prod.ext (by simp) (Complex.ext ?_ ?_)
    · simp
    · simp
      ring
  right_inv r := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp
    · simp
      ring
    · simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- In the coordinates `s` and `w`, with `z = exp (i s)`, the map `tube` is a local homeomorphism. -/
theorem exists_chart_tube (s : ℝ) {w : ℂ} (hw : |w.im| < π) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℂ) Sphere, (s, w) ∈ e.source ∧
      ∀ q, e q = tube (Circle.exp q.1, q.2) := by
  obtain ⟨e₁, h₁, he₁⟩ := isLocalHomeomorph_circleExp (s + w.re)
  obtain ⟨e₂, h₂, he₂⟩ := isLocalHomeomorph_circleExp (2 * s)
  refine ⟨shear.toOpenPartialHomeomorph.trans
    (((e₁.prod e₂).prod (OpenPartialHomeomorph.refl ℝ)).trans torusCoord), ?_, fun q => ?_⟩
  · have h := abs_lt.1 hw
    refine ⟨mem_univ _, ⟨⟨h₁, h₂⟩, mem_univ _⟩, ?_⟩
    show (π + w.im) / 4 ∈ Ioo 0 (π / 2)
    exact ⟨by linarith, by linarith⟩
  · show ofTorus ((e₁ (q.1 + q.2.re), e₂ (2 * q.1)), (π + q.2.im) / 4) = _
    rw [← he₁, ← he₂, tube, ← Circle.exp_add, two_mul, Circle.exp_add q.1 q.1, sq]

end Published5.TorusKnotLevels
