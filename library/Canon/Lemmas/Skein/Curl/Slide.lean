/-
The lift-and-slide lemma for strips of the standard cube.
-/
import Canon.Lemmas.Skein.StripSurgery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The lift-and-slide lemma

A strip of the standard cube which is flat near its two ends and whose core projects to the plane
`z = 0` as an immersed curve, with the transverse direction of the strip horizontal and on the
left of the core, is joined to the straight strip twisted by the heading angle of its core.  The
family consists of smooth strips, flat near the ends, whose cores are embedded arcs of the cube
along which the differential is injective (`Skein.StripSurgery.StripIsotopic`); by
`Skein.StripSurgery.StripIsotopic.isotopic` it gives isotopic strip surgeries in every manifold.

Write `(x, y, z)` for the core of the strip `P`, `ψ` for its heading angle and `e = ±1` for the
sign of the differences of height at the double points of the planar core.  The family is made of
four families with affine parameter `r ∈ [0, 1]`, joined by
`Skein.StripSurgery.StripIsotopic.trans`:

* `Skein.StripSlide.lift`: the strip moves along straight lines to the strip over the lifted
  core `(x, y, (e / 4) (t - x))` with the horizontal transverse direction
  `(1 / 4) (-sin ψ, cos ψ, 0)`.  The cores `(x, y, (1 - r) z + r (e / 4) (t - x))` stay injective
  because at a double point of the planar core the second passage is above (`e = 1`) or below
  (`e = -1`) the first.
* `Skein.StripSlide.tilt`: over the lifted core, the transverse direction moves to
  `(1 / 4) (-sin ψ, cos ψ, (e / 4) sin ψ)`, on which the function `p ↦ p_x + 4 e p_z` is
  constant.
* `Skein.StripSlide.slide`: the core moves along straight lines to `(t, 0, 0)`; the function
  `p ↦ p_x + 4 e p_z` equals `t` along every core, so the cores are injective and transverse to
  the transverse direction.
* `Skein.StripSlide.turn`: over the straight core, the transverse direction moves to
  `(1 / 4) (0, cos θ, sin θ)`.

## Main result

* `Skein.StripSlide.stripIsotopic_slide`: the lift-and-slide lemma.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein.StripSlide

open Skein.StripSurgery

attribute [local fun_prop] Real.contDiff_sin Real.contDiff_cos

/-! ### Partial derivatives of maps of the plane to `ℝ³` -/

/-- The derivative of a coordinate of a map of the plane to `ℝ³` along the first variable. -/
theorem hasDerivAt_fst_coord {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {t s : ℝ}
    (hF : DifferentiableAt ℝ F (t, s)) (k : Fin 3) :
    HasDerivAt (fun x => F (x, s) k) (fderiv ℝ F (t, s) (1, 0) k) t := by
  have h1 : HasDerivAt (fun x : ℝ => (x, s)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  have h2 := hF.hasFDerivAt.comp_hasDerivAt t h1
  exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h2

/-- The derivative of a coordinate of a map of the plane to `ℝ³` along the second variable. -/
theorem hasDerivAt_snd_coord {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {t s : ℝ}
    (hF : DifferentiableAt ℝ F (t, s)) (k : Fin 3) :
    HasDerivAt (fun y => F (t, y) k) (fderiv ℝ F (t, s) (0, 1) k) s := by
  have h1 : HasDerivAt (fun y : ℝ => (t, y)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  have h2 := hF.hasFDerivAt.comp_hasDerivAt s h1
  exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s h2

/-- The differential of a map of the plane to `ℝ³` is injective at a point of the axis `s = 0`
as soon as the vectors of the partial derivatives of its coordinates are linearly
independent. -/
theorem injective_fderiv_of_partials {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hF : DifferentiableAt ℝ F (t, 0)) {T Q : Fin 3 → ℝ}
    (hT : ∀ k, HasDerivAt (fun x => F (x, 0) k) (T k) t)
    (hQ : ∀ k, HasDerivAt (fun y => F (t, y) k) (Q k) 0)
    (h : ∀ τ σ : ℝ, (∀ k, τ * T k + σ * Q k = 0) → τ = 0 ∧ σ = 0) :
    Function.Injective (fderiv ℝ F (t, 0)) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have hp' : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have key : ∀ k, p.1 * T k + p.2 * Q k = 0 := by
    intro k
    have e1 := (hasDerivAt_fst_coord hF k).unique (hT k)
    have e2 := (hasDerivAt_snd_coord hF k).unique (hQ k)
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v k) hp
    rw [hp'] at this
    simp only [map_add, map_smul] at this
    simpa [e1, e2] using this
  obtain ⟨h1, h2⟩ := h p.1 p.2 key
  exact Prod.ext h1 h2

/-- Two vectors of `ℝ³` whose first two coordinates have a nonzero determinant are linearly
independent. -/
theorem eq_zero_of_det_ne_zero {T Q : Fin 3 → ℝ} (hdet : T 0 * Q 1 - T 1 * Q 0 ≠ 0) (τ σ : ℝ)
    (h : ∀ k, τ * T k + σ * Q k = 0) : τ = 0 ∧ σ = 0 := by
  have h0 := h 0
  have h1 := h 1
  constructor
  · have : τ * (T 0 * Q 1 - T 1 * Q 0) = 0 := by linear_combination Q 1 * h0 - Q 0 * h1
    exact (mul_eq_zero.1 this).resolve_right hdet
  · have : σ * (T 0 * Q 1 - T 1 * Q 0) = 0 := by linear_combination T 0 * h1 - T 1 * h0
    exact (mul_eq_zero.1 this).resolve_right hdet

/-- A smooth map into `ℝ³` from its three smooth coordinates. -/
theorem contDiff_vec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {a b c : G → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun p => (!₂[a p, b p, c p] : EuclideanSpace ℝ (Fin 3)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb
  · simpa using hc

/-- A point of `ℝ³` whose coordinates are at most `3` in absolute value lies in the standard
cube. -/
theorem vec_mem_standardBall {a b c : ℝ} (ha : |a| ≤ 3) (hb : |b| ≤ 3) (hc : |c| ≤ 3) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
  intro k
  fin_cases k
  · simpa using ha
  · simpa using hb
  · simpa using hc

/-! ### Families of germs without loops -/

/-- A smooth family of strips, flat near the ends, whose cores are embedded arcs of the standard
cube along which the differential is injective, joins its two ends. -/
theorem stripIsotopic_of_family {F : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => F p.1 p.2)
    (hflat : ∀ r t s, 2 ≤ |t| → F r (t, s) = !₂[t, s / 4, 0])
    (hmem : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-3 : ℝ) 3, F r (t, 0) ∈ standardBall)
    (hinj : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-3 : ℝ) 3, ∀ t' ∈ Icc (-3 : ℝ) 3,
      F r (t, 0) = F r (t', 0) → t = t')
    (hfd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-3 : ℝ) 3,
      Function.Injective (fderiv ℝ (F r) (t, 0))) :
    StripIsotopic (F 0) ℓ (F 1) ℓ := by
  refine ⟨F, fun _ => ℓ, hF, hflat, fun j => j.elim0, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  have hzero : ∀ {s : ℝ}, |s| ≤ 0 → s = 0 := fun hs => abs_nonpos_iff.1 hs
  exact
    { contDiff := hF.comp (contDiff_const.prodMk contDiff_id)
      flat := hflat r
      contDiff_loop := fun j => j.elim0
      loop_add_one := fun j => j.elim0
      mem := fun t ht s hs => by rw [hzero hs]; exact hmem r hr t ht
      inj := fun t ht t' ht' s s' hs hs' heq => by
        rw [hzero hs, hzero hs'] at heq
        exact ⟨hinj r hr t ht t' ht' heq, by rw [hzero hs, hzero hs']⟩
      injective_fderiv := fun t ht s hs => by rw [hzero hs]; exact hfd r hr t ht
      loop_mem := fun j => j.elim0
      loop_inj := fun j => j.elim0
      loop_injective_fderiv := fun j => j.elim0
      loop_ne := fun j => j.elim0 }

/-- The derivative of an affine function. -/
theorem hasDerivAt_affine (a b s₀ : ℝ) : HasDerivAt (fun σ : ℝ => a + σ * b) b s₀ := by
  simpa using ((hasDerivAt_id s₀).mul_const b).const_add a

/-! ### The strips over the lifted core -/

variable {x y ψ θ : ℝ → ℝ} {e : ℝ}

/-- The strip over the lifted core `(x, y, (e / 4) (t - x))` whose transverse direction is
`(1 / 4) (-sin ψ, cos ψ, r (e / 4) sin ψ)`: for `r = 0` the horizontal direction on the left of
the core, for `r = 1` a direction on which the function `p ↦ p_x + 4 e p_z` is constant. -/
def tilt (x y ψ : ℝ → ℝ) (e r : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x q.1 - q.2 / 4 * Real.sin (ψ q.1), y q.1 + q.2 / 4 * Real.cos (ψ q.1),
    e / 4 * (q.1 - x q.1) + r * (q.2 / 16 * (e * Real.sin (ψ q.1)))]

/-- The strips over the lifted core depend smoothly on the parameter and on the point. -/
theorem contDiff_tilt (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hψ : ContDiff ℝ ∞ ψ)
    (e : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => tilt x y ψ e p.1 p.2 := by
  unfold tilt
  exact contDiff_vec (by fun_prop) (by fun_prop) (by fun_prop)

/-- Where the core is `(t, 0, ·)` and heads along the first axis, the strips over the lifted core
are the flat strip. -/
theorem tilt_flat (hxf : ∀ t, 2 ≤ |t| → x t = t) (hyf : ∀ t, 2 ≤ |t| → y t = 0)
    (hsc : ∀ t, 2 ≤ |t| → Real.sin (ψ t) = 0 ∧ Real.cos (ψ t) = 1) (e r : ℝ) {t : ℝ} (s : ℝ)
    (ht : 2 ≤ |t|) : tilt x y ψ e r (t, s) = !₂[t, s / 4, 0] := by
  simp [tilt, hxf t ht, hyf t ht, (hsc t ht).1, (hsc t ht).2]

/-- The core of the strips over the lifted core is the lifted core. -/
theorem tilt_core (x y ψ : ℝ → ℝ) (e r t : ℝ) :
    tilt x y ψ e r (t, 0) = !₂[x t, y t, e / 4 * (t - x t)] := by
  simp [tilt]

/-- The strips over the lifted core have an injective differential along the core: the planar
velocity `v (cos ψ, sin ψ)` of the core and the horizontal part `(1 / 4) (-sin ψ, cos ψ)` of the
transverse direction have determinant `v / 4`. -/
theorem injective_fderiv_tilt (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hψ : ContDiff ℝ ∞ ψ)
    (hvel : ∀ t, ∃ v, 0 < v ∧ deriv x t = v * Real.cos (ψ t) ∧ deriv y t = v * Real.sin (ψ t))
    (e r t : ℝ) : Function.Injective (fderiv ℝ (tilt x y ψ e r) (t, 0)) := by
  have hF : ContDiff ℝ ∞ (tilt x y ψ e r) :=
    (contDiff_tilt hx hy hψ e).comp (contDiff_const.prodMk contDiff_id)
  have hdx : HasDerivAt x (deriv x t) t := (hx.differentiable (by simp) t).hasDerivAt
  have hdy : HasDerivAt y (deriv y t) t := (hy.differentiable (by simp) t).hasDerivAt
  refine injective_fderiv_of_partials (hF.differentiable (by simp) _)
    (T := ![deriv x t, deriv y t, e / 4 * (1 - deriv x t)])
    (Q := ![-(Real.sin (ψ t)) / 4, Real.cos (ψ t) / 4, r * (e * Real.sin (ψ t)) / 16])
    (fun k => ?_) (fun k => ?_) ?_
  · fin_cases k
    · simpa [tilt] using hdx
    · simpa [tilt] using hdy
    · simpa [tilt] using ((hasDerivAt_id t).sub hdx).const_mul (e / 4)
  · fin_cases k
    · show HasDerivAt (fun σ => tilt x y ψ e r (t, σ) 0) (-(Real.sin (ψ t)) / 4) 0
      have := hasDerivAt_affine (x t) (-(Real.sin (ψ t)) / 4) 0
      convert this using 2
      simp [tilt]; ring
    · show HasDerivAt (fun σ => tilt x y ψ e r (t, σ) 1) (Real.cos (ψ t) / 4) 0
      have := hasDerivAt_affine (y t) (Real.cos (ψ t) / 4) 0
      convert this using 2
      simp [tilt]; ring
    · show HasDerivAt (fun σ => tilt x y ψ e r (t, σ) 2) (r * (e * Real.sin (ψ t)) / 16) 0
      have := hasDerivAt_affine (e / 4 * (t - x t)) (r * (e * Real.sin (ψ t)) / 16) 0
      convert this using 2
      simp [tilt]; ring
  · obtain ⟨v, hv, hc, hs⟩ := hvel t
    refine eq_zero_of_det_ne_zero ?_
    have : deriv x t * (Real.cos (ψ t) / 4) - deriv y t * (-(Real.sin (ψ t)) / 4) = v / 4 := by
      rw [hc, hs]
      linear_combination v / 4 * Real.sin_sq_add_cos_sq (ψ t)
    simpa [this] using hv.ne'

/-- A convex combination of two numbers of absolute value at most `3`. -/
theorem abs_convex_le {a b r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ha : |a| ≤ 3) (hb : |b| ≤ 3) :
    |(1 - r) * a + r * b| ≤ 3 := by
  rw [abs_le] at *
  constructor <;> nlinarith [hr.1, hr.2]

/-- A convex combination of two positive numbers is positive. -/
theorem convex_pos {a b r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - r) * a + r * b := by
  rcases le_total r (1 / 2) with h | h
  · nlinarith [mul_nonneg hr.1 hb.le, hr.2]
  · nlinarith [mul_nonneg (sub_nonneg.2 hr.2) ha.le, hr.1]

/-- The height of the lifted core is at most `3/2` in absolute value. -/
theorem abs_height_le (he : e = 1 ∨ e = -1) {t a : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (ha : |a| ≤ 3) :
    |e / 4 * (t - a)| ≤ 3 := by
  rw [abs_le] at *
  rcases he with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]

/-- Over the lifted core, the strip with the horizontal transverse direction is joined to the
strip with the transverse direction `(1 / 4) (-sin ψ, cos ψ, (e / 4) sin ψ)`. -/
theorem stripIsotopic_tilt (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hψ : ContDiff ℝ ∞ ψ) (he : e = 1 ∨ e = -1)
    (hxf : ∀ t, 2 ≤ |t| → x t = t) (hyf : ∀ t, 2 ≤ |t| → y t = 0)
    (hsc : ∀ t, 2 ≤ |t| → Real.sin (ψ t) = 0 ∧ Real.cos (ψ t) = 1)
    (hvel : ∀ t, ∃ v, 0 < v ∧ deriv x t = v * Real.cos (ψ t) ∧ deriv y t = v * Real.sin (ψ t))
    (hbox : ∀ t ∈ Icc (-3 : ℝ) 3, |x t| ≤ 3 ∧ |y t| ≤ 3) :
    StripIsotopic (tilt x y ψ e 0) ℓ (tilt x y ψ e 1) ℓ := by
  refine stripIsotopic_of_family ℓ (contDiff_tilt hx hy hψ e)
    (fun r t s ht => tilt_flat hxf hyf hsc e r s ht) (fun r _ t ht => ?_)
    (fun r _ t _ t' _ heq => ?_) (fun r _ t _ => injective_fderiv_tilt hx hy hψ hvel e r t)
  · rw [tilt_core]
    exact vec_mem_standardBall (hbox t ht).1 (hbox t ht).2 (abs_height_le he ht (hbox t ht).1)
  · rw [tilt_core, tilt_core] at heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h2
    rcases he with rfl | rfl <;> simp at h0 h2 <;> linarith

/-! ### The slide -/

/-- The strip whose core moves along straight lines from the lifted core
`(x, y, (e / 4) (t - x))` to the straight core `(t, 0, 0)`, with the transverse direction
`(1 / 4) (-sin ψ, cos ψ, (e / 4) sin ψ)`.  The function `p ↦ p_x + 4 e p_z` equals `t` along
every core and is constant along the transverse direction. -/
def slide (x y ψ : ℝ → ℝ) (e r : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - r) * x q.1 + r * q.1 - q.2 / 4 * Real.sin (ψ q.1),
    (1 - r) * y q.1 + q.2 / 4 * Real.cos (ψ q.1),
    (1 - r) * (e / 4 * (q.1 - x q.1)) + q.2 / 16 * (e * Real.sin (ψ q.1))]

/-- The sliding strips depend smoothly on the parameter and on the point. -/
theorem contDiff_slide (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hψ : ContDiff ℝ ∞ ψ)
    (e : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => slide x y ψ e p.1 p.2 := by
  unfold slide
  exact contDiff_vec (by fun_prop) (by fun_prop) (by fun_prop)

/-- Where the core is `(t, 0, ·)` and heads along the first axis, the sliding strips are the flat
strip. -/
theorem slide_flat (hxf : ∀ t, 2 ≤ |t| → x t = t) (hyf : ∀ t, 2 ≤ |t| → y t = 0)
    (hsc : ∀ t, 2 ≤ |t| → Real.sin (ψ t) = 0 ∧ Real.cos (ψ t) = 1) (e r : ℝ) {t : ℝ} (s : ℝ)
    (ht : 2 ≤ |t|) : slide x y ψ e r (t, s) = !₂[t, s / 4, 0] := by
  have h : (1 - r) * t + r * t = t := by ring
  simp [slide, hxf t ht, hyf t ht, (hsc t ht).1, (hsc t ht).2, h]

/-- The core of the sliding strips. -/
theorem slide_core (x y ψ : ℝ → ℝ) (e r t : ℝ) :
    slide x y ψ e r (t, 0) =
      !₂[(1 - r) * x t + r * t, (1 - r) * y t, (1 - r) * (e / 4 * (t - x t))] := by
  simp [slide]

/-- The sliding strips have an injective differential along the core: the function
`p ↦ p_x + 4 e p_z` has derivative `1` along the core and `0` along the transverse direction,
which is not zero. -/
theorem injective_fderiv_slide (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hψ : ContDiff ℝ ∞ ψ) (he : e = 1 ∨ e = -1) (r t : ℝ) :
    Function.Injective (fderiv ℝ (slide x y ψ e r) (t, 0)) := by
  have hF : ContDiff ℝ ∞ (slide x y ψ e r) :=
    (contDiff_slide hx hy hψ e).comp (contDiff_const.prodMk contDiff_id)
  have hdx : HasDerivAt x (deriv x t) t := (hx.differentiable (by simp) t).hasDerivAt
  have hdy : HasDerivAt y (deriv y t) t := (hy.differentiable (by simp) t).hasDerivAt
  refine injective_fderiv_of_partials (hF.differentiable (by simp) _)
    (T := ![(1 - r) * deriv x t + r * 1, (1 - r) * deriv y t,
      (1 - r) * (e / 4 * (1 - deriv x t))])
    (Q := ![-(Real.sin (ψ t)) / 4, Real.cos (ψ t) / 4, e * Real.sin (ψ t) / 16])
    (fun k => ?_) (fun k => ?_) ?_
  · fin_cases k
    · have : HasDerivAt (fun τ => (1 - r) * x τ + r * τ) ((1 - r) * deriv x t + r * 1) t :=
        (hdx.const_mul (1 - r)).add ((hasDerivAt_id' t).const_mul r)
      simpa [slide] using this
    · simpa [slide] using hdy.const_mul (1 - r)
    · simpa [slide] using (((hasDerivAt_id t).sub hdx).const_mul (e / 4)).const_mul (1 - r)
  · fin_cases k
    · show HasDerivAt (fun σ => slide x y ψ e r (t, σ) 0) (-(Real.sin (ψ t)) / 4) 0
      have := hasDerivAt_affine ((1 - r) * x t + r * t) (-(Real.sin (ψ t)) / 4) 0
      convert this using 2
      simp [slide]; ring
    · show HasDerivAt (fun σ => slide x y ψ e r (t, σ) 1) (Real.cos (ψ t) / 4) 0
      have := hasDerivAt_affine ((1 - r) * y t) (Real.cos (ψ t) / 4) 0
      convert this using 2
      simp [slide]; ring
    · show HasDerivAt (fun σ => slide x y ψ e r (t, σ) 2) (e * Real.sin (ψ t) / 16) 0
      have := hasDerivAt_affine ((1 - r) * (e / 4 * (t - x t))) (e * Real.sin (ψ t) / 16) 0
      convert this using 2
      simp [slide]; ring
  · intro τ σ h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h1 h2
    have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    have hτ : τ = 0 := by
      have : τ * (1 + (1 - r) * (1 - deriv x t) * (e * e - 1)) +
          σ * (Real.sin (ψ t) / 4 * (e * e - 1)) = 0 := by
        linear_combination h0 + 4 * e * h2
      rw [hee] at this
      simpa using this
    subst hτ
    have hs : σ * Real.sin (ψ t) = 0 := by linarith
    have hc : σ * Real.cos (ψ t) = 0 := by linarith
    refine ⟨rfl, ?_⟩
    have := Real.sin_sq_add_cos_sq (ψ t)
    have : σ = σ * Real.sin (ψ t) * Real.sin (ψ t) + σ * Real.cos (ψ t) * Real.cos (ψ t) := by
      linear_combination -σ * this
    rw [this, hs, hc]; ring

/-- The strip over the lifted core with the transverse direction
`(1 / 4) (-sin ψ, cos ψ, (e / 4) sin ψ)` is joined to the strip over the straight core with the
same transverse direction. -/
theorem stripIsotopic_slideFamily (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hψ : ContDiff ℝ ∞ ψ) (he : e = 1 ∨ e = -1)
    (hxf : ∀ t, 2 ≤ |t| → x t = t) (hyf : ∀ t, 2 ≤ |t| → y t = 0)
    (hsc : ∀ t, 2 ≤ |t| → Real.sin (ψ t) = 0 ∧ Real.cos (ψ t) = 1)
    (hbox : ∀ t ∈ Icc (-3 : ℝ) 3, |x t| ≤ 3 ∧ |y t| ≤ 3) :
    StripIsotopic (slide x y ψ e 0) ℓ (slide x y ψ e 1) ℓ := by
  refine stripIsotopic_of_family ℓ (contDiff_slide hx hy hψ e)
    (fun r t s ht => slide_flat hxf hyf hsc e r s ht) (fun r hr t ht => ?_)
    (fun r _ t _ t' _ heq => ?_) (fun r _ t _ => injective_fderiv_slide hx hy hψ he r t)
  · rw [slide_core]
    have ht' : |t| ≤ 3 := abs_le.2 ht
    refine vec_mem_standardBall (abs_convex_le hr (hbox t ht).1 ht') ?_ ?_
    · simpa using abs_convex_le hr (hbox t ht).2 (by norm_num : |(0 : ℝ)| ≤ 3)
    · simpa using abs_convex_le hr (abs_height_le he ht (hbox t ht).1)
        (by norm_num : |(0 : ℝ)| ≤ 3)
  · rw [slide_core, slide_core] at heq
    have h0 : (1 - r) * x t + r * t = (1 - r) * x t' + r * t' :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
    have h2 : (1 - r) * (e / 4 * (t - x t)) = (1 - r) * (e / 4 * (t' - x t')) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
    have key : ∀ τ : ℝ,
        τ = ((1 - r) * x τ + r * τ) + 4 * e * ((1 - r) * (e / 4 * (τ - x τ))) := by
      intro τ
      rcases he with rfl | rfl <;> ring
    rw [key t, key t', h0, h2]

/-! ### Turning the transverse direction over the straight core -/

/-- The strip over the straight core `(t, 0, 0)` whose transverse direction moves from
`(1 / 4) (-sin ψ, cos ψ, (e / 4) sin ψ)`, for `r = 0`, to `(1 / 4) (0, cos θ, sin θ)`, for
`r = 1`. -/
def turn (ψ θ : ℝ → ℝ) (e r : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1 - (1 - r) * (q.2 / 4 * Real.sin (ψ q.1)),
    q.2 / 4 * Real.cos ((1 - r) * (e * ψ q.1) + r * θ q.1),
    ((1 - r) / 4 + r) * (q.2 / 4 * Real.sin ((1 - r) * (e * ψ q.1) + r * θ q.1))]

/-- The strips over the straight core depend smoothly on the parameter and on the point. -/
theorem contDiff_turn (hψ : ContDiff ℝ ∞ ψ) (hθ : ContDiff ℝ ∞ θ) (e : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => turn ψ θ e p.1 p.2 := by
  unfold turn
  exact contDiff_vec (by fun_prop) (by fun_prop) (by fun_prop)

/-- Where the heading is along the first axis and `θ = e ψ`, the strips over the straight core are
the flat strip. -/
theorem turn_flat (he : e = 1 ∨ e = -1)
    (hsc : ∀ t, 2 ≤ |t| → Real.sin (ψ t) = 0 ∧ Real.cos (ψ t) = 1)
    (hθe : ∀ t, 2 ≤ |t| → θ t = e * ψ t) (r : ℝ) {t : ℝ} (s : ℝ) (ht : 2 ≤ |t|) :
    turn ψ θ e r (t, s) = !₂[t, s / 4, 0] := by
  have ha : (1 - r) * (e * ψ t) + r * θ t = e * ψ t := by rw [hθe t ht]; ring
  have hc : Real.cos (e * ψ t) = 1 := by
    rcases he with rfl | rfl <;> simp [(hsc t ht).2]
  have hs : Real.sin (e * ψ t) = 0 := by
    rcases he with rfl | rfl <;> simp [(hsc t ht).1]
  simp [turn, ha, hc, hs, (hsc t ht).1]

/-- The core of the strips over the straight core is the straight core. -/
theorem turn_core (ψ θ : ℝ → ℝ) (e r t : ℝ) : turn ψ θ e r (t, 0) = !₂[t, 0, 0] := by
  simp [turn]

/-- The strips over the straight core have an injective differential along the core: the last
two coordinates `(1 / 4) (cos a, k sin a)` of the transverse direction, with `k > 0`, do not
vanish together. -/
theorem injective_fderiv_turn (hψ : ContDiff ℝ ∞ ψ) (hθ : ContDiff ℝ ∞ θ) (e : ℝ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    Function.Injective (fderiv ℝ (turn ψ θ e r) (t, 0)) := by
  have hF : ContDiff ℝ ∞ (turn ψ θ e r) :=
    (contDiff_turn hψ hθ e).comp (contDiff_const.prodMk contDiff_id)
  set a : ℝ := (1 - r) * (e * ψ t) + r * θ t with ha
  refine injective_fderiv_of_partials (hF.differentiable (by simp) _)
    (T := ![1, 0, 0])
    (Q := ![-((1 - r) * (Real.sin (ψ t) / 4)), Real.cos a / 4,
      ((1 - r) / 4 + r) * (Real.sin a / 4)])
    (fun k => ?_) (fun k => ?_) ?_
  · fin_cases k
    · simpa [turn] using hasDerivAt_id' t
    · simpa [turn] using hasDerivAt_const t (0 : ℝ)
    · simpa [turn] using hasDerivAt_const t (0 : ℝ)
  · fin_cases k
    · show HasDerivAt (fun σ => turn ψ θ e r (t, σ) 0) (-((1 - r) * (Real.sin (ψ t) / 4))) 0
      have := hasDerivAt_affine t (-((1 - r) * (Real.sin (ψ t) / 4))) 0
      convert this using 2
      simp [turn]; ring
    · show HasDerivAt (fun σ => turn ψ θ e r (t, σ) 1) (Real.cos a / 4) 0
      have := hasDerivAt_affine 0 (Real.cos a / 4) 0
      convert this using 2
      simp [turn, ha]; ring
    · show HasDerivAt (fun σ => turn ψ θ e r (t, σ) 2) (((1 - r) / 4 + r) * (Real.sin a / 4)) 0
      have := hasDerivAt_affine 0 (((1 - r) / 4 + r) * (Real.sin a / 4)) 0
      convert this using 2
      simp [turn, ha]; ring
  · intro τ σ h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h1 h2
    have hk : 0 < (1 - r) / 4 + r := by linarith [hr.1, hr.2]
    have hc : σ * Real.cos a = 0 := by linarith
    have hs : σ * Real.sin a = 0 := by
      have : ((1 - r) / 4 + r) * (σ * Real.sin a) = 0 := by linear_combination 4 * h2
      exact (mul_eq_zero.1 this).resolve_left hk.ne'
    have hσ : σ = 0 := by
      have h := Real.sin_sq_add_cos_sq a
      have : σ = σ * Real.sin a * Real.sin a + σ * Real.cos a * Real.cos a := by
        linear_combination -σ * h
      rw [this, hs, hc]; ring
    subst hσ
    exact ⟨by linarith, rfl⟩

/-- Over the straight core, the strip with the transverse direction
`(1 / 4) (-sin ψ, cos ψ, (e / 4) sin ψ)` is joined to the straight strip twisted by the angle
`θ`. -/
theorem stripIsotopic_turn (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hψ : ContDiff ℝ ∞ ψ) (hθ : ContDiff ℝ ∞ θ) (he : e = 1 ∨ e = -1)
    (hsc : ∀ t, 2 ≤ |t| → Real.sin (ψ t) = 0 ∧ Real.cos (ψ t) = 1)
    (hθe : ∀ t, 2 ≤ |t| → θ t = e * ψ t) :
    StripIsotopic (turn ψ θ e 0) ℓ (turn ψ θ e 1) ℓ := by
  refine stripIsotopic_of_family ℓ (contDiff_turn hψ hθ e)
    (fun r t s ht => turn_flat he hsc hθe r s ht) (fun r _ t ht => ?_)
    (fun r _ t _ t' _ heq => ?_) (fun r hr t _ => injective_fderiv_turn hψ hθ e hr t)
  · rw [turn_core]
    exact vec_mem_standardBall (abs_le.2 ht) (by norm_num) (by norm_num)
  · rw [turn_core, turn_core] at heq
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq

/-! ### The lift -/

variable {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The strip moving along straight lines from the strip `P` to the strip over the lifted core
`(x, y, (e / 4) (t - x))` with the horizontal transverse direction `(1 / 4) (-sin ψ, cos ψ, 0)`,
where `(x, y, z)` is the core of `P`. -/
def lift (P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ → ℝ) (e r : ℝ) (q : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 - r) • P q + r • tilt (fun τ => P (τ, 0) 0) (fun τ => P (τ, 0) 1) ψ e 0 q

/-- The coordinates of the core of a smooth strip are smooth. -/
theorem contDiff_core_coord (hP : ContDiff ℝ ∞ P) (k : Fin 3) :
    ContDiff ℝ ∞ fun τ : ℝ => P (τ, 0) k :=
  contDiff_euclidean.1 (hP.comp (contDiff_id.prodMk contDiff_const)) k

/-- The lifting strips depend smoothly on the parameter and on the point. -/
theorem contDiff_lift (hP : ContDiff ℝ ∞ P) (hψ : ContDiff ℝ ∞ ψ) (e : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => lift P ψ e p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      tilt (fun τ => P (τ, 0) 0) (fun τ => P (τ, 0) 1) ψ e 0 p.2 :=
    (contDiff_tilt (contDiff_core_coord hP 0) (contDiff_core_coord hP 1) hψ e).comp
      (contDiff_const.prodMk contDiff_snd)
  exact ((contDiff_const.sub contDiff_fst).smul (hP.comp contDiff_snd)).add (contDiff_fst.smul h1)

/-- Where the strip is flat and heads along the first axis, the lifting strips are the flat
strip. -/
theorem lift_flat (hflat : ∀ t s, 2 ≤ |t| → P (t, s) = !₂[t, s / 4, 0])
    (hsc : ∀ t, 2 ≤ |t| → Real.sin (ψ t) = 0 ∧ Real.cos (ψ t) = 1) (e r : ℝ) {t : ℝ} (s : ℝ)
    (ht : 2 ≤ |t|) : lift P ψ e r (t, s) = !₂[t, s / 4, 0] := by
  have hxf : ∀ t, 2 ≤ |t| → (fun τ => P (τ, 0) 0) t = t := fun t ht => by simp [hflat t 0 ht]
  have hyf : ∀ t, 2 ≤ |t| → (fun τ => P (τ, 0) 1) t = 0 := fun t ht => by simp [hflat t 0 ht]
  rw [lift, tilt_flat hxf hyf hsc e 0 s ht, hflat t s ht, ← add_smul]
  simp

/-- The core of the lifting strips: the planar core of `P` at the height
`(1 - r) z + r (e / 4) (t - x)`. -/
theorem lift_core (P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ → ℝ) (e r t : ℝ) :
    lift P ψ e r (t, 0) =
      !₂[P (t, 0) 0, P (t, 0) 1, (1 - r) * P (t, 0) 2 + r * (e / 4 * (t - P (t, 0) 0))] := by
  rw [lift, tilt_core]
  ext k
  fin_cases k <;> simp <;> ring

/-- The cores of the lifting strips are injective: at a double point of the planar core, the
difference of the heights `(1 - r) z + r (e / 4) (t - x)` of the second and the first passage has
the sign of `e`. -/
theorem lift_core_inj (he : e = 1 ∨ e = -1)
    (hcross : ∀ t₁ ∈ Icc (-3 : ℝ) 3, ∀ t₂ ∈ Icc (-3 : ℝ) 3, t₁ < t₂ →
      P (t₁, 0) 0 = P (t₂, 0) 0 → P (t₁, 0) 1 = P (t₂, 0) 1 →
      0 < e * (P (t₂, 0) 2 - P (t₁, 0) 2))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {t t' : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3)
    (ht' : t' ∈ Icc (-3 : ℝ) 3) (heq : lift P ψ e r (t, 0) = lift P ψ e r (t', 0)) : t = t' := by
  have key : ∀ t₁ ∈ Icc (-3 : ℝ) 3, ∀ t₂ ∈ Icc (-3 : ℝ) 3, t₁ < t₂ →
      P (t₁, 0) 0 = P (t₂, 0) 0 → P (t₁, 0) 1 = P (t₂, 0) 1 →
      (1 - r) * P (t₁, 0) 2 + r * (e / 4 * (t₁ - P (t₁, 0) 0)) =
        (1 - r) * P (t₂, 0) 2 + r * (e / 4 * (t₂ - P (t₂, 0) 0)) → False := by
    intro t₁ h₁ t₂ h₂ hlt h0 h1 h2
    have hc := hcross t₁ h₁ t₂ h₂ hlt h0 h1
    have hb : 0 < (t₂ - t₁) / 4 := by linarith
    have hpos := convex_pos hr hc hb
    have hzero : (1 - r) * (e * (P (t₂, 0) 2 - P (t₁, 0) 2)) + r * ((t₂ - t₁) / 4) = 0 := by
      rcases he with rfl | rfl
      · linear_combination (-1 : ℝ) * h2 - r / 4 * h0
      · linear_combination h2 - r / 4 * h0
    linarith
  rw [lift_core, lift_core] at heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) heq
  simp only [Matrix.cons_val] at h0 h1
  have h2 : (1 - r) * P (t, 0) 2 + r * (e / 4 * (t - P (t, 0) 0)) =
      (1 - r) * P (t', 0) 2 + r * (e / 4 * (t' - P (t', 0) 0)) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
  rcases lt_trichotomy t t' with h | h | h
  · exact (key t ht t' ht' h h0 h1 h2).elim
  · exact h
  · exact (key t' ht' t ht h h0.symm h1.symm h2.symm).elim

/-- The lifting strips have an injective differential along the core: the planar velocity of the
core and the horizontal transverse direction `(1 - r) ∂P/∂s + (r / 4) (-sin ψ, cos ψ, 0)` have a
positive determinant. -/
theorem injective_fderiv_lift (hP : ContDiff ℝ ∞ P) (hψ : ContDiff ℝ ∞ ψ)
    (hvel : ∀ t, ∃ v, 0 < v ∧ deriv (fun τ => P (τ, 0) 0) t = v * Real.cos (ψ t) ∧
      deriv (fun τ => P (τ, 0) 1) t = v * Real.sin (ψ t))
    (hfield : ∀ t, fderiv ℝ P (t, 0) (0, 1) 2 = 0 ∧
      0 < deriv (fun τ => P (τ, 0) 0) t * fderiv ℝ P (t, 0) (0, 1) 1 -
        deriv (fun τ => P (τ, 0) 1) t * fderiv ℝ P (t, 0) (0, 1) 0)
    (e : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    Function.Injective (fderiv ℝ (lift P ψ e r) (t, 0)) := by
  have hF : ContDiff ℝ ∞ (lift P ψ e r) :=
    (contDiff_lift hP hψ e).comp (contDiff_const.prodMk contDiff_id)
  have hdP : DifferentiableAt ℝ P (t, 0) := hP.differentiable (by simp) _
  have hd : ∀ k, HasDerivAt (fun τ => P (τ, 0) k) (deriv (fun τ => P (τ, 0) k) t) t := fun k =>
    ((contDiff_core_coord hP k).differentiable (by simp) t).hasDerivAt
  have hq : ∀ k, HasDerivAt (fun σ => P (t, σ) k) (fderiv ℝ P (t, 0) (0, 1) k) 0 :=
    hasDerivAt_snd_coord hdP
  obtain ⟨v, hv, hc, hs⟩ := hvel t
  obtain ⟨-, hdet⟩ := hfield t
  set X' : ℝ := deriv (fun τ => P (τ, 0) 0) t with hX'
  set Y' : ℝ := deriv (fun τ => P (τ, 0) 1) t with hY'
  set Z' : ℝ := deriv (fun τ => P (τ, 0) 2) t with hZ'
  set q0 : ℝ := fderiv ℝ P (t, 0) (0, 1) 0 with hq0
  set q1 : ℝ := fderiv ℝ P (t, 0) (0, 1) 1 with hq1
  set q2 : ℝ := fderiv ℝ P (t, 0) (0, 1) 2 with hq2
  refine injective_fderiv_of_partials (hF.differentiable (by simp) _)
    (T := ![(1 - r) * X' + r * X', (1 - r) * Y' + r * Y',
      (1 - r) * Z' + r * (e / 4 * (1 - X'))])
    (Q := ![(1 - r) * q0 + r * (-(Real.sin (ψ t)) / 4),
      (1 - r) * q1 + r * (Real.cos (ψ t) / 4), (1 - r) * q2 + r * 0])
    (fun k => ?_) (fun k => ?_) ?_
  · fin_cases k
    · have : HasDerivAt (fun τ => (1 - r) * P (τ, 0) 0 + r * P (τ, 0) 0)
          ((1 - r) * X' + r * X') t := ((hd 0).const_mul _).add ((hd 0).const_mul _)
      simpa [lift, tilt] using this
    · have : HasDerivAt (fun τ => (1 - r) * P (τ, 0) 1 + r * P (τ, 0) 1)
          ((1 - r) * Y' + r * Y') t := ((hd 1).const_mul _).add ((hd 1).const_mul _)
      simpa [lift, tilt] using this
    · have : HasDerivAt (fun τ => (1 - r) * P (τ, 0) 2 + r * (e / 4 * (τ - P (τ, 0) 0)))
          ((1 - r) * Z' + r * (e / 4 * (1 - X'))) t :=
        ((hd 2).const_mul _).add ((((hasDerivAt_id' t).sub (hd 0)).const_mul _).const_mul _)
      simpa [lift, tilt] using this
  · fin_cases k
    · show HasDerivAt (fun σ => lift P ψ e r (t, σ) 0)
        ((1 - r) * q0 + r * (-(Real.sin (ψ t)) / 4)) 0
      have : HasDerivAt (fun σ => (1 - r) * P (t, σ) 0 +
          r * (P (t, 0) 0 + σ * (-(Real.sin (ψ t)) / 4)))
          ((1 - r) * q0 + r * (-(Real.sin (ψ t)) / 4)) 0 :=
        ((hq 0).const_mul _).add ((hasDerivAt_affine _ _ 0).const_mul r)
      convert this using 2
      simp only [lift, tilt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
      ring
    · show HasDerivAt (fun σ => lift P ψ e r (t, σ) 1)
        ((1 - r) * q1 + r * (Real.cos (ψ t) / 4)) 0
      have : HasDerivAt (fun σ => (1 - r) * P (t, σ) 1 +
          r * (P (t, 0) 1 + σ * (Real.cos (ψ t) / 4)))
          ((1 - r) * q1 + r * (Real.cos (ψ t) / 4)) 0 :=
        ((hq 1).const_mul _).add ((hasDerivAt_affine _ _ 0).const_mul r)
      convert this using 2
      simp only [lift, tilt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
      ring
    · show HasDerivAt (fun σ => lift P ψ e r (t, σ) 2) ((1 - r) * q2 + r * 0) 0
      have : HasDerivAt (fun σ => (1 - r) * P (t, σ) 2 +
          r * (e / 4 * (t - P (t, 0) 0) + σ * 0)) ((1 - r) * q2 + r * 0) 0 :=
        ((hq 2).const_mul _).add ((hasDerivAt_affine _ _ 0).const_mul r)
      convert this using 2
      simp only [lift, tilt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
      ring
  · refine eq_zero_of_det_ne_zero ?_
    have hval : ((1 - r) * X' + r * X') * ((1 - r) * q1 + r * (Real.cos (ψ t) / 4)) -
        ((1 - r) * Y' + r * Y') * ((1 - r) * q0 + r * (-(Real.sin (ψ t)) / 4)) =
        (1 - r) * (X' * q1 - Y' * q0) + r * (v / 4) := by
      linear_combination (r / 4 * Real.cos (ψ t)) * hc + (r / 4 * Real.sin (ψ t)) * hs +
        (r / 4 * v) * Real.sin_sq_add_cos_sq (ψ t)
    have hpos := convex_pos hr hdet (by positivity : 0 < v / 4)
    simpa [hval] using hpos.ne'

/-! ### The lemma -/

/-- A strip which is flat for `2 ≤ |t|` and whose core has planar velocity
`v (cos ψ, sin ψ)` with `v > 0` heads along the first axis there: `sin ψ = 0` and
`cos ψ = 1`. -/
theorem sin_cos_heading (hψ : Continuous ψ) (hxf : ∀ t, 2 ≤ |t| → x t = t)
    (hyf : ∀ t, 2 ≤ |t| → y t = 0)
    (hvel : ∀ t, ∃ v, 0 < v ∧ deriv x t = v * Real.cos (ψ t) ∧ deriv y t = v * Real.sin (ψ t))
    {t : ℝ} (ht : 2 ≤ |t|) : Real.sin (ψ t) = 0 ∧ Real.cos (ψ t) = 1 := by
  have hopen : ∀ t, 2 < |t| → Real.sin (ψ t) = 0 ∧ Real.cos (ψ t) = 1 := by
    intro t ht
    have hev : ∀ᶠ τ in 𝓝 t, 2 < |τ| := (isOpen_lt continuous_const continuous_abs).mem_nhds ht
    have h0 : deriv x t = 1 := by
      have : x =ᶠ[𝓝 t] fun τ => τ := by
        filter_upwards [hev] with τ hτ using hxf τ hτ.le
      rw [this.deriv_eq]; simp
    have h1 : deriv y t = 0 := by
      have : y =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hev] with τ hτ using hyf τ hτ.le
      rw [this.deriv_eq]; simp
    obtain ⟨v, hv, hc, hs⟩ := hvel t
    rw [h0] at hc
    rw [h1] at hs
    have hsin : Real.sin (ψ t) = 0 := (mul_eq_zero.1 hs.symm).resolve_left hv.ne'
    have hcos : 0 < Real.cos (ψ t) := by
      by_contra hneg
      have := mul_nonpos_of_nonneg_of_nonpos hv.le (not_lt.1 hneg)
      linarith
    have hsq := Real.sin_sq_add_cos_sq (ψ t)
    rw [hsin] at hsq
    exact ⟨hsin, by nlinarith⟩
  have hclosed : IsClosed {t : ℝ | Real.sin (ψ t) = 0 ∧ Real.cos (ψ t) = 1} :=
    (isClosed_eq (Real.continuous_sin.comp hψ) continuous_const).inter
      (isClosed_eq (Real.continuous_cos.comp hψ) continuous_const)
  have hsub : t ∈ closure {t : ℝ | 2 < |t|} := by
    rcases le_abs.1 ht with h | h
    · have : t ∈ closure (Ioi (2 : ℝ)) := by rw [closure_Ioi]; exact h
      exact closure_mono (fun x hx => lt_of_lt_of_le hx (le_abs_self x)) this
    · have : t ∈ closure (Iio (-2 : ℝ)) := by rw [closure_Iio]; exact (by linarith : t ≤ -2)
      exact closure_mono
        (fun x (hx : x < -2) => lt_of_lt_of_le (by linarith) (neg_le_abs x)) this
  exact hclosed.closure_subset_iff.2 (fun t ht => hopen t ht) hsub

/-- A strip whose planar core is immersed, with a horizontal transverse direction on its left,
and whose second passages over the double points of the planar core are above (`e = 1`) or below
(`e = -1`) the first, is joined to the strip over its lifted core with the horizontal transverse
direction normal to the planar core. -/
theorem stripIsotopic_lift (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hP : ContDiff ℝ ∞ P) (hψ : ContDiff ℝ ∞ ψ) (he : e = 1 ∨ e = -1)
    (hflat : ∀ t s, 2 ≤ |t| → P (t, s) = !₂[t, s / 4, 0])
    (hsc : ∀ t, 2 ≤ |t| → Real.sin (ψ t) = 0 ∧ Real.cos (ψ t) = 1)
    (hvel : ∀ t, ∃ v, 0 < v ∧ deriv (fun τ => P (τ, 0) 0) t = v * Real.cos (ψ t) ∧
      deriv (fun τ => P (τ, 0) 1) t = v * Real.sin (ψ t))
    (hfield : ∀ t, fderiv ℝ P (t, 0) (0, 1) 2 = 0 ∧
      0 < deriv (fun τ => P (τ, 0) 0) t * fderiv ℝ P (t, 0) (0, 1) 1 -
        deriv (fun τ => P (τ, 0) 1) t * fderiv ℝ P (t, 0) (0, 1) 0)
    (hbox : ∀ t ∈ Icc (-3 : ℝ) 3, P (t, 0) ∈ standardBall)
    (hcross : ∀ t₁ ∈ Icc (-3 : ℝ) 3, ∀ t₂ ∈ Icc (-3 : ℝ) 3, t₁ < t₂ →
      P (t₁, 0) 0 = P (t₂, 0) 0 → P (t₁, 0) 1 = P (t₂, 0) 1 →
      0 < e * (P (t₂, 0) 2 - P (t₁, 0) 2)) :
    StripIsotopic (lift P ψ e 0) ℓ (lift P ψ e 1) ℓ := by
  refine stripIsotopic_of_family ℓ (contDiff_lift hP hψ e)
    (fun r t s ht => lift_flat hflat hsc e r s ht) (fun r hr t ht => ?_)
    (fun r hr t ht t' ht' heq => lift_core_inj he hcross hr ht ht' heq)
    (fun r hr t _ => injective_fderiv_lift hP hψ hvel hfield e hr t)
  rw [lift_core]
  exact vec_mem_standardBall (hbox t ht 0) (hbox t ht 1)
    (abs_convex_le hr (hbox t ht 2) (abs_height_le he ht (hbox t ht 0)))

/-- **The lift-and-slide lemma.**  Let `P` be a smooth strip which is the flat strip
`(t, s / 4, 0)` for `2 ≤ |t|`.  Suppose that the core `t ↦ P (t, 0)` has planar velocity
`v (cos (ψ t), sin (ψ t))` with `v > 0`, for a smooth heading angle `ψ`; that the transverse
derivative of `P` along the core is horizontal and on the left of the core; that the core lies in
the standard cube for `t ∈ [-3, 3]`; and that whenever the core passes twice over the same point
of the plane, the second passage differs in height from the first by a quantity of the sign of
`e = ±1`.  Then for every smooth angle `θ` with `θ = e ψ` for `2 ≤ |t|`, the strip `P` is joined
to the straight strip `(t, (s / 4) cos (θ t), (s / 4) sin (θ t))` twisted by `θ`, by a smooth
family of strips, flat for `2 ≤ |t|`, whose cores are embedded arcs of the standard cube along
which the differential is injective. -/
theorem stripIsotopic_slide (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hP : ContDiff ℝ ∞ P) (hψ : ContDiff ℝ ∞ ψ) (hθ : ContDiff ℝ ∞ θ) (he : e = 1 ∨ e = -1)
    (hflat : ∀ t s, 2 ≤ |t| → P (t, s) = !₂[t, s / 4, 0])
    (hθe : ∀ t, 2 ≤ |t| → θ t = e * ψ t)
    (hvel : ∀ t, ∃ v, 0 < v ∧ deriv (fun τ => P (τ, 0) 0) t = v * Real.cos (ψ t) ∧
      deriv (fun τ => P (τ, 0) 1) t = v * Real.sin (ψ t))
    (hfield : ∀ t, fderiv ℝ P (t, 0) (0, 1) 2 = 0 ∧
      0 < deriv (fun τ => P (τ, 0) 0) t * fderiv ℝ P (t, 0) (0, 1) 1 -
        deriv (fun τ => P (τ, 0) 1) t * fderiv ℝ P (t, 0) (0, 1) 0)
    (hbox : ∀ t ∈ Icc (-3 : ℝ) 3, P (t, 0) ∈ standardBall)
    (hcross : ∀ t₁ ∈ Icc (-3 : ℝ) 3, ∀ t₂ ∈ Icc (-3 : ℝ) 3, t₁ < t₂ →
      P (t₁, 0) 0 = P (t₂, 0) 0 → P (t₁, 0) 1 = P (t₂, 0) 1 →
      0 < e * (P (t₂, 0) 2 - P (t₁, 0) 2)) :
    StripIsotopic P ℓ
      (fun q => !₂[q.1, q.2 / 4 * Real.cos (θ q.1), q.2 / 4 * Real.sin (θ q.1)]) ℓ := by
  have hx := contDiff_core_coord hP 0
  have hy := contDiff_core_coord hP 1
  have hxf : ∀ t, 2 ≤ |t| → (fun τ => P (τ, 0) 0) t = t := fun t ht => by simp [hflat t 0 ht]
  have hyf : ∀ t, 2 ≤ |t| → (fun τ => P (τ, 0) 1) t = 0 := fun t ht => by simp [hflat t 0 ht]
  have hsc : ∀ t, 2 ≤ |t| → Real.sin (ψ t) = 0 ∧ Real.cos (ψ t) = 1 := fun t ht =>
    sin_cos_heading hψ.continuous hxf hyf hvel ht
  have hbox' : ∀ t ∈ Icc (-3 : ℝ) 3,
      |(fun τ => P (τ, 0) 0) t| ≤ 3 ∧ |(fun τ => P (τ, 0) 1) t| ≤ 3 := fun t ht =>
    ⟨hbox t ht 0, hbox t ht 1⟩
  have hA := stripIsotopic_lift ℓ hP hψ he hflat hsc hvel hfield hbox hcross
  have hB := stripIsotopic_tilt ℓ hx hy hψ he hxf hyf hsc hvel hbox'
  have hC := stripIsotopic_slideFamily ℓ hx hy hψ he hxf hyf hsc hbox'
  have hD := stripIsotopic_turn ℓ hψ hθ he hsc hθe
  have e0 : lift P ψ e 0 = P := by
    funext q
    simp [lift]
  have e1 : lift P ψ e 1 = tilt (fun τ => P (τ, 0) 0) (fun τ => P (τ, 0) 1) ψ e 0 := by
    funext q
    simp [lift]
  have e2 : tilt (fun τ => P (τ, 0) 0) (fun τ => P (τ, 0) 1) ψ e 1 =
      slide (fun τ => P (τ, 0) 0) (fun τ => P (τ, 0) 1) ψ e 0 := by
    funext q
    simp [tilt, slide]
  have e3 : slide (fun τ => P (τ, 0) 0) (fun τ => P (τ, 0) 1) ψ e 1 = turn ψ θ e 0 := by
    funext q
    ext k
    rcases he with rfl | rfl <;> fin_cases k <;> simp [slide, turn] <;> ring
  have e4 : turn ψ θ e 1 =
      fun q => !₂[q.1, q.2 / 4 * Real.cos (θ q.1), q.2 / 4 * Real.sin (θ q.1)] := by
    funext q
    simp [turn]
  rw [e0, e1] at hA
  rw [e2] at hB
  rw [e3] at hC
  rw [e4] at hD
  exact hA.trans (hB.trans (hC.trans hD))

end Skein.StripSlide
