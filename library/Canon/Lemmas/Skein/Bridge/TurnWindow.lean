/-
The differentials of the flat and of the turned bands in the windows of a crossing.
-/
import Canon.Lemmas.Geometry.RoundCircle
import Canon.Lemmas.Manifold.MFDerivLine
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.Bridge.Angle

/-!
# The differentials in the windows of a crossing

A band `β` of a manifold which passes through a coordinate ball `φ` as a strip of the standard
crossing is known there by a formula: `β (t₀ + c x, e u) = φ (overStrip (x, u))` for `x` in
`[-3, 3]`.  This file reads off the differential of such a map at the points of its core, the two
ends `x = ± 3` of the window included, where the formula holds on one side only: the value on
the lengthwise vector `(c, 0)` is the image by the differential of `φ` of the velocity of the
core of the strip, and the value on the transversal vector `(0, 1)` is the image of the velocity
of the transversal.  The same is done for the strips turned about their cores.

## Main results

* `Skein.Bridge.mfderiv_lengthwise_of_window`, `Skein.Bridge.mfderiv_transversal_of_window`: the
  two values of the differential, for any curves in the ball.
* `Skein.Bridge.mfderiv_flat_over`, `Skein.Bridge.mfderiv_flat_under`: the differential of a
  band along a flat strip of the standard crossing.
* `Skein.Bridge.mfderiv_turned_over`, `Skein.Bridge.mfderiv_turned_under`: the transversal
  derivative of a map along a turned strip.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {β : ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M} {t₀ c e x s : ℝ} {k : ℤ}

/-! ### Curves in the ball -/

/-- The value on the lengthwise vector `(c, 0)` of the differential of a map `β` of period `1`
whose core is, in a window, the image by `φ` of a curve `σ`: it is the image of the velocity of
`σ`.  The point may be an end of the window. -/
theorem mfderiv_lengthwise_of_window {σ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {σ' : EuclideanSpace ℝ (Fin 3)} (hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J β (s, 0))
    (hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (σ x))
    (hper : ∀ s t, β (s + 1, t) = β (s, t)) (hσ : HasDerivAt (fun u : ℝ => σ (x + u)) σ' 0)
    (hcore : ∀ x ∈ Icc (-3 : ℝ) 3, β (t₀ + c * x, 0) = φ (σ x))
    (hx : x ∈ Icc (-3 : ℝ) 3) (hs : s = t₀ + c * x + k) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) J β (s, 0) (c, 0) : E) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (σ x) σ' := by
  obtain ⟨I, hI, h0, hIx⟩ : ∃ I : Set ℝ, UniqueDiffWithinAt ℝ I 0 ∧ (0 : ℝ) ∈ I ∧
      ∀ u ∈ I, x + u ∈ Icc (-3 : ℝ) 3 := by
    rcases le_total x 0 with h | h
    · exact ⟨Icc 0 3, uniqueDiffOn_Icc (by norm_num) 0 (by simp), by simp,
        fun u hu => ⟨by linarith [hx.1, hu.1], by linarith [hu.2]⟩⟩
    · exact ⟨Icc (-3) 0, uniqueDiffOn_Icc (by norm_num) 0 (by simp), by simp,
        fun u hu => ⟨by linarith [hu.1], by linarith [hx.2, hu.2]⟩⟩
  refine Manifold.mfderiv_apply_eq_of_eqOn_line_curve hI h0 hβ (by simp) hσ hφ fun u hu => ?_
  have e1 : ((s, 0) : ℝ × ℝ) + u • ((c, 0) : ℝ × ℝ) = (t₀ + c * (x + u) + k, 0) := by
    rw [hs]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · simp
  rw [e1, apply_add_int_of_periodic hper k, hcore _ (hIx u hu)]

/-- The value on the transversal vector `(0, 1)` of the differential of a map `β` of period `1`
which, on a transversal segment through a point of its core, is the image by `φ` of a curve
`τ`: it is the image of the velocity of `τ`. -/
theorem mfderiv_transversal_of_window {τ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {p τ' : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J β (s, 0))
    (hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p)
    (hper : ∀ s t, β (s + 1, t) = β (s, t)) (hτ0 : τ 0 = p) (hτ : HasDerivAt τ τ' 0)
    (htr : ∀ u, |u| ≤ r → β (t₀ + c * x, u) = φ (τ u)) (hs : s = t₀ + c * x + k) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) J β (s, 0) (0, 1) : E) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p τ' := by
  refine Manifold.mfderiv_apply_eq_of_eqOn_line_curve (s := Icc (-r) r)
    (uniqueDiffOn_Icc (by linarith) 0 ⟨by linarith, hr.le⟩) ⟨by linarith, hr.le⟩ hβ hτ0 hτ hφ
    fun u hu => ?_
  have e1 : ((s, 0) : ℝ × ℝ) + u • ((0, 1) : ℝ × ℝ) = (t₀ + c * x + k, u) := by
    rw [hs]
    ext <;> simp
  rw [e1, apply_add_int_of_periodic hper k, htr u (abs_le.2 hu)]

/-- The velocity of the core of the upper strip of the standard crossing. -/
theorem hasDerivAt_overStrip_core (x : ℝ) :
    HasDerivAt (fun u : ℝ => overStrip (x + u, 0)) !₂[1, 0, deriv hill x] 0 := by
  have h1 : HasDerivAt (fun u : ℝ => x + u) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add x
  have hh : HasDerivAt hill (deriv hill (x + 0)) (x + 0) :=
    ((contDiff_hill.differentiable (by simp)) (x + 0)).hasDerivAt
  have h2 : HasDerivAt (fun u : ℝ => hill (x + u)) (deriv hill x) 0 := by
    have h := hh.comp (0 : ℝ) h1
    rw [add_zero, mul_one] at h
    exact h
  simpa [overStrip] using EuclideanSurface.hasDerivAt_vec3 h1 (hasDerivAt_const (0 : ℝ) (0 : ℝ)) h2

/-- The velocity of the core of the lower strip of the standard crossing. -/
theorem hasDerivAt_underStrip_core (y : ℝ) :
    HasDerivAt (fun u : ℝ => underStrip (y + u, 0)) !₂[0, 1, -deriv hill y] 0 := by
  have h1 : HasDerivAt (fun u : ℝ => y + u) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add y
  have hh : HasDerivAt hill (deriv hill (y + 0)) (y + 0) :=
    ((contDiff_hill.differentiable (by simp)) (y + 0)).hasDerivAt
  have h2 : HasDerivAt (fun u : ℝ => -hill (y + u)) (-deriv hill y) 0 := by
    have h := hh.comp (0 : ℝ) h1
    rw [add_zero, mul_one] at h
    exact h.neg
  simpa [underStrip] using
    EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_const (0 : ℝ) (0 : ℝ)) h1 h2

/-- The velocity of a transversal of the flat upper strip, run through with the sign `e`. -/
theorem hasDerivAt_overStrip_transversal (e x : ℝ) :
    HasDerivAt (fun u : ℝ => overStrip (x, e * u)) !₂[0, e / 4, 0] 0 := by
  have h1 : HasDerivAt (fun u : ℝ => e * u / 4) (e / 4) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul e).div_const 4).congr_deriv (by ring)
  simpa [overStrip] using EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_const (0 : ℝ) x) h1
    (hasDerivAt_const (0 : ℝ) (hill x))

/-- The velocity of a transversal of the flat lower strip, run through with the sign `e`. -/
theorem hasDerivAt_underStrip_transversal (e y : ℝ) :
    HasDerivAt (fun u : ℝ => underStrip (y, e * u)) !₂[e / 4, 0, 0] 0 := by
  have h1 : HasDerivAt (fun u : ℝ => e * u / 4) (e / 4) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul e).div_const 4).congr_deriv (by ring)
  simpa [underStrip] using EuclideanSurface.hasDerivAt_vec3 h1 (hasDerivAt_const (0 : ℝ) y)
    (hasDerivAt_const (0 : ℝ) (-hill y))

/-- The velocity of a transversal of the turned upper strip. -/
theorem hasDerivAt_turnedOver_transversal (e x : ℝ) :
    HasDerivAt (fun u : ℝ => turnedOver e (x, u))
      !₂[0, e / 4 * Real.cos (angle x), Real.sin (angle x) / 4] 0 := by
  have h1 : HasDerivAt (fun u : ℝ => e * (u / 4) * Real.cos (angle x))
      (e / 4 * Real.cos (angle x)) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).div_const 4).const_mul e).mul_const _).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ => hill x + u / 4 * Real.sin (angle x))
      (Real.sin (angle x) / 4) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).div_const 4).mul_const _).const_add (hill x)).congr_deriv
      (by ring)
  simpa [turnedOver] using EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_const (0 : ℝ) x) h1 h2

/-- The velocity of a transversal of the turned lower strip. -/
theorem hasDerivAt_turnedUnder_transversal (e y : ℝ) :
    HasDerivAt (fun u : ℝ => turnedUnder e (y, u))
      !₂[e / 4 * Real.cos (angle y), 0, Real.sin (angle y) / 4] 0 := by
  have h1 : HasDerivAt (fun u : ℝ => e * (u / 4) * Real.cos (angle y))
      (e / 4 * Real.cos (angle y)) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).div_const 4).const_mul e).mul_const _).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ => -hill y + u / 4 * Real.sin (angle y))
      (Real.sin (angle y) / 4) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).div_const 4).mul_const _).const_add (-hill y)).congr_deriv
      (by ring)
  simpa [turnedUnder] using EuclideanSurface.hasDerivAt_vec3 h1 (hasDerivAt_const (0 : ℝ) y) h2

/-! ### The flat strips -/

/-- The differential of a band along the upper strip of the standard crossing, at a point of its
core: the values on the lengthwise and on the transversal vector. -/
theorem mfderiv_flat_over (hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J β (s, 0))
    (hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (overStrip (x, 0)))
    (hper : ∀ s t, β (s + 1, t) = β (s, t)) (he : |e| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ u ∈ Icc (-1 : ℝ) 1,
      β (t₀ + c * x, e * u) = φ (overStrip (x, u)))
    (hx : x ∈ Icc (-3 : ℝ) 3) (hs : s = t₀ + c * x + k) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) J β (s, 0) (c, 0) : E) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (overStrip (x, 0)) !₂[1, 0, deriv hill x] ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) J β (s, 0) (0, 1) : E) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (overStrip (x, 0)) !₂[0, e / 4, 0] := by
  have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  constructor
  · exact mfderiv_lengthwise_of_window (σ := fun x => overStrip (x, 0)) hβ hφ hper
      (hasDerivAt_overStrip_core x) (fun x hx => by simpa using hover x hx 0 (by simp)) hx hs
  · refine mfderiv_transversal_of_window (τ := fun u : ℝ => overStrip (x, e * u)) one_pos hβ hφ
      hper (by simp) (hasDerivAt_overStrip_transversal e x) (fun u hu => ?_) hs
    have h := hover x hx (e * u) (abs_le.1 (by rw [abs_mul, he, one_mul]; exact hu))
    rwa [← mul_assoc, hee, one_mul] at h

/-- The differential of a band along the lower strip of the standard crossing, at a point of its
core: the values on the lengthwise and on the transversal vector. -/
theorem mfderiv_flat_under (hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J β (s, 0))
    (hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (underStrip (x, 0)))
    (hper : ∀ s t, β (s + 1, t) = β (s, t)) (he : |e| = 1)
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ u ∈ Icc (-1 : ℝ) 1,
      β (t₀ + c * y, e * u) = φ (underStrip (y, u)))
    (hx : x ∈ Icc (-3 : ℝ) 3) (hs : s = t₀ + c * x + k) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) J β (s, 0) (c, 0) : E) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (underStrip (x, 0))
          !₂[0, 1, -deriv hill x] ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) J β (s, 0) (0, 1) : E) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (underStrip (x, 0)) !₂[e / 4, 0, 0] := by
  have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  constructor
  · exact mfderiv_lengthwise_of_window (σ := fun y => underStrip (y, 0)) hβ hφ hper
      (hasDerivAt_underStrip_core x) (fun y hy => by simpa using hunder y hy 0 (by simp)) hx hs
  · refine mfderiv_transversal_of_window (τ := fun u : ℝ => underStrip (x, e * u)) one_pos hβ hφ
      hper (by simp) (hasDerivAt_underStrip_transversal e x) (fun u hu => ?_) hs
    have h := hunder x hx (e * u) (abs_le.1 (by rw [abs_mul, he, one_mul]; exact hu))
    rwa [← mul_assoc, hee, one_mul] at h

/-! ### The turned strips -/

/-- The transversal derivative of a map along the turned upper strip, at a point of its core. -/
theorem mfderiv_turned_over (hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J β (s, 0))
    (hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (overStrip (x, 0)))
    (hper : ∀ s t, β (s + 1, t) = β (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      β (t₀ + c * x, t) = φ (turnedOver e (x, t)))
    (hx : x ∈ Icc (-3 : ℝ) 3) (hs : s = t₀ + c * x + k) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) J β (s, 0) (0, 1) : E) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (overStrip (x, 0))
        !₂[0, e / 4 * Real.cos (angle x), Real.sin (angle x) / 4] :=
  mfderiv_transversal_of_window (τ := fun u : ℝ => turnedOver e (x, u)) (r := 1 / 2)
    (by norm_num) hβ hφ hper (turnedOver_zero e x) (hasDerivAt_turnedOver_transversal e x)
    (fun u hu => hgo x hx u hu) hs

/-- The transversal derivative of a map along the turned lower strip, at a point of its core. -/
theorem mfderiv_turned_under (hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J β (s, 0))
    (hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (underStrip (x, 0)))
    (hper : ∀ s t, β (s + 1, t) = β (s, t))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      β (t₀ + c * y, t) = φ (turnedUnder e (y, t)))
    (hx : x ∈ Icc (-3 : ℝ) 3) (hs : s = t₀ + c * x + k) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) J β (s, 0) (0, 1) : E) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (underStrip (x, 0))
        !₂[e / 4 * Real.cos (angle x), 0, Real.sin (angle x) / 4] :=
  mfderiv_transversal_of_window (τ := fun u : ℝ => turnedUnder e (x, u)) (r := 1 / 2)
    (by norm_num) hβ hφ hper (turnedUnder_zero e x) (hasDerivAt_turnedUnder_transversal e x)
    (fun u hu => hgu x hx u hu) hs

end Skein.Bridge
