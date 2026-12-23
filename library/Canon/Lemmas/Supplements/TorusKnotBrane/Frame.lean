/-
A tangent frame of the brane of a torus knot.
-/
import Canon.Lemmas.Supplements.TorusKnotBrane.Slice
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.BraneRotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A tangent frame of the brane of a torus knot

At a point of the slice the tangent space of the brane contains the velocity of the circle and, for
every complex number, a tangent vector of the slice with this third coordinate.  The holomorphic
volume form `dx ∧ dy ∧ dζ` has a value with negative real part on the frame that they form.

## Main results

* `Supplements.TorusKnotBrane.exists_re_det_neg`: the frame.
-/

noncomputable section

namespace Supplements.TorusKnotBrane

open Complex ComplexConjugate GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane

/-- The velocity of the circle is tangent to the brane. -/
theorem rotation_velocity_mem_braneTangent {P Q : ℕ} {ε : ℝ} {p : Fin 3 → ℂ}
    (hp : p ∈ brane P Q ε) :
    ![Q * I * p 0, P * I * p 1, -(P + Q) * I * p 2] ∈ braneTangent P Q ε p := by
  refine Submodule.subset_span (mem_tangentConeAt_of_hasDerivAt
    (c := fun t : ℝ => GromovWitten.TorusKnotBrane.rotation P Q (Circle.exp t) p) ?_ ?_
    (.of_forall fun t => rotation_mem_brane _ hp))
  · have h (k : ℤ) (x : ℂ) : HasDerivAt (fun t : ℝ => Circle.exp t ^ k • x) (k * I * x) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (k * t * I : ℂ)) (k * I) 0 := by
        simpa using ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (k : ℂ)).mul_const I
      refine ((h1.cexp.mul_const x).congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall ?_)
      intro t
      simp [Circle.smul_def, ← exp_int_mul, mul_assoc]
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact (h Q (p 0)).congr_deriv (by simp)
    · exact (h P (p 1)).congr_deriv (by simp)
    · exact (h (-(P + Q)) (p 2)).congr_deriv (by simp)
  · ext i
    simp [GromovWitten.TorusKnotBrane.rotation]

/-- The slice has tangent vectors with every third coordinate, which do not move the point of the
knot. -/
theorem exists_isBraneVelocity_zero {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {ε R : ℝ} {p : Fin 3 → ℂ}
    (hp : p ∈ brane P Q ε) (hR : 0 < R) (hA : baseFst ε p = R)
    (hB : baseSnd ε p = R * √(1 + ε ^ 2)) (u : ℂ) :
    ∃ v ∈ braneTangent P Q ε p, v 2 = u ∧ ∃ ρ : ℝ, IsBraneVelocity P Q ε p v ρ 0 := by
  obtain ⟨h1, h2, h3⟩ := eq_slicePoint hQ hp hR hA hB
  have hd : HasDerivAt (fun t : ℝ => slicePoint P Q ε (p 2 + t • u))
      (fderiv ℝ (slicePoint P Q ε) (p 2) u) 0 :=
    (differentiableAt_slicePoint hQ h1 h2).hasFDerivAt.hasLineDerivAt u
  have hc : Filter.Tendsto (fun t : ℝ => p 2 + t • u) (nhds 0) (nhds (p 2)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hv : fderiv ℝ (slicePoint P Q ε) (p 2) u ∈ braneTangent P Q ε p := by
    refine Submodule.subset_span (mem_tangentConeAt_of_hasDerivAt hd (by simpa using h3.symm) ?_)
    filter_upwards [hc.eventually (eventually_slice hQ h1 h2)] with t ht
    exact slicePoint_mem_brane hQ ht.1 ht.2
  refine ⟨_, hv, ?_, ?_⟩
  · have h4 : HasDerivAt (fun t : ℝ => p 2 + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (p 2)
    exact (hasDerivAt_pi.1 hd 2).unique h4
  · obtain ⟨ρ, τ, h4⟩ := exists_isBraneVelocity hP hQ hp hv
    set v := fderiv ℝ (slicePoint P Q ε) (p 2) u
    have hd' := hasDerivAt_conifoldPoint ε hp.1 v
    have h5 := (differentiableAt_baseFst ε hp.1).hasFDerivAt
    have h6 : fderiv ℝ (baseFst ε) p v = (ρ + Q * τ * I) * R :=
      (h5.hasLineDerivAt v).unique (((hd' 0).add (hd' 2).star).congr_deriv (hA ▸ h4.1))
    have h7 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h5.comp_hasDerivAt_of_eq (0 : ℝ) hd (by simpa using h3))
    have h8 := h7.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [hc.eventually (eventually_slice hQ h1 h2)] with t ht
      exact (congrArg im (baseFst_slicePoint ht.2)).trans (ofReal_im _)))
    rw [h6] at h8
    have h9 : τ = 0 := by simpa [hQ.ne', hR.ne'] using h8
    exact ⟨ρ, h9 ▸ h4⟩

/-- The pairing of the covector with the velocity of the knot, without its factor `1 + |ζ|²`. -/
def sliceFactor (P Q : ℕ) (e : ℝ) (ζ : ℂ) : ℝ :=
  (Q + P * e ^ 2) * (1 - normSq ζ) + 2 * e * (P - Q) * ζ.re

/-- The pairing in terms of its factor. -/
theorem sliceValue_eq (P Q : ℕ) (ε : ℝ) (ζ : ℂ) :
    sliceValue P Q ε ζ = (1 + normSq ζ) * sliceFactor P Q √(1 + ε ^ 2) ζ := by
  simp only [sliceValue, sliceFactor, ← normSq_eq_norm_sq]
  simp [normSq_apply]
  ring

/-- The tangent vectors of the slice in coordinates. -/
theorem eq_of_isBraneVelocity_zero {P Q : ℕ} {ε : ℝ} {p v : Fin 3 → ℂ} {r e ρ : ℝ} {u : ℂ}
    (hr : r ≠ 0) (hx : p 0 = r * (1 - e * conj (p 2)))
    (hy : stretch ε p * p 1 = r * (e + conj (p 2))) (hu : v 2 = (1 + normSq (p 2) : ℝ) * u)
    (hA : baseFst ε p = (r * (1 + normSq (p 2)) : ℝ))
    (hB : baseSnd ε p = (r * (1 + normSq (p 2)) : ℝ) * e) (h : IsBraneVelocity P Q ε p v ρ 0) :
    v 0 = r * (ρ * (1 - e * conj (p 2)) - (conj ((e + conj (p 2)) * u) +
      conj (p 2) * (1 - e * conj (p 2)) * u)) ∧
    conifoldVelocity ε p v 1 = r * (ρ * (e + conj (p 2)) + (conj ((1 - e * conj (p 2)) * u) -
      conj (p 2) * (e + conj (p 2)) * u)) ∧
    sliceFactor P Q e (p 2) * ρ = (Q * ((e + conj (p 2) + conj (p 2) * (1 - e * conj (p 2))) * u) -
      P * e * ((1 - e * conj (p 2) - conj (p 2) * (e + conj (p 2))) * u)).re := by
  obtain ⟨h1, h2, h3⟩ := h
  have e0 : conifoldVelocity ε p v 0 = v 0 := rfl
  have e2 : conifoldVelocity ε p v 2 = conifoldVelocity ε p v 1 * p 2 +
      stretch ε p * p 1 * v 2 := by
    simp [conifoldVelocity]
    ring
  have e3 : conifoldVelocity ε p v 3 = v 0 * p 2 + p 0 * v 2 := rfl
  have q0 : conifoldPoint ε p 0 = p 0 := rfl
  have q1 : conifoldPoint ε p 1 = stretch ε p * p 1 := rfl
  have q2 : conifoldPoint ε p 2 = stretch ε p * p 1 * p 2 := by simp [conifoldPoint_eq, mul_assoc]
  have q3 : conifoldPoint ε p 3 = p 0 * p 2 := rfl
  simp only [q0, q1, q2, q3, e0, e2, e3, hy, hx, hu, hA, hB, ofReal_zero, mul_zero, zero_mul,
    add_zero] at h1 h2 h3 ⊢
  generalize conifoldVelocity ε p v 1 = c at *
  generalize p 2 = ζ at *
  generalize v 0 = x at *
  have hn0 : 1 + normSq ζ ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg ζ)).ne'
  have hn' : ((1 + normSq ζ : ℝ) : ℂ) = 1 + ζ * conj ζ := by
    rw [mul_conj, ofReal_add, ofReal_one]
  have hn : (1 + ζ * conj ζ : ℂ) ≠ 0 := hn' ▸ ofReal_ne_zero.2 hn0
  have h4 := congrArg conj h2
  simp only [ofReal_mul, hn', map_add, map_sub, map_mul, conj_conj, conj_ofReal, map_one]
    at h1 h2 h4 ⊢
  have hx' : x = r * (ρ * (1 - e * conj ζ) - ((e + ζ) * conj u +
      conj ζ * (1 - e * conj ζ) * u)) := by
    refine mul_right_cancel₀ hn ?_
    linear_combination h1 - conj ζ * h4
  have hc' : c = r * (ρ * (e + conj ζ) + ((1 - e * ζ) * conj u -
      conj ζ * (e + conj ζ) * u)) := by
    have h5 := congrArg conj hx'
    simp only [map_add, map_sub, map_mul, conj_conj, conj_ofReal, map_one] at h5
    linear_combination h2 + conj ζ * h5
  refine ⟨hx', hc', ?_⟩
  rw [hx', hc'] at h3
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hr) hn0) ?_
  simp [-mul_eq_mul_left_iff, sliceFactor, normSq_apply] at h3 ⊢
  linear_combination h3

/-- The velocity of the coordinate `y`, in terms of that of the stretched coordinate. -/
theorem exists_stretch_mul (ε : ℝ) {p : Fin 3 → ℂ} (hp : p 1 ≠ 0) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ v : Fin 3 → ℂ, stretch ε p * v 1 = conifoldVelocity ε p v 1 +
      (κ * ((conj (stretch ε p * p 1) * conifoldVelocity ε p v 1).re * (1 + normSq (p 2)) +
        normSq (stretch ε p * p 1) * (conj (p 2) * v 2).re) : ℝ) * (stretch ε p * p 1) := by
  have h1 : 0 < normSq (p 1) := normSq_pos.2 hp
  have h2 : 0 < 1 + normSq (p 2) := add_pos_of_pos_of_nonneg one_pos (normSq_nonneg _)
  have h3 : stretch ε p ^ 2 = 1 + ε ^ 2 / (normSq (p 1) * (1 + normSq (p 2))) := by
    rw [stretch_sq ε hp, normSq_eq_norm_sq, normSq_eq_norm_sq]
  have h4 := (stretch_pos ε hp).ne'
  refine ⟨ε ^ 2 / (stretch ε p * (normSq (p 1) * (1 + normSq (p 2)))) ^ 2, by positivity,
    fun v => ?_⟩
  have h5 := stretch_mul_fderiv ε hp v
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq] at h5
  set M := (conj (p 1) * v 1).re * (1 + normSq (p 2)) + normSq (p 1) * (conj (p 2) * v 2).re
  have h6 : (conj (stretch ε p * p 1) * conifoldVelocity ε p v 1).re * (1 + normSq (p 2)) +
      normSq (stretch ε p * p 1) * (conj (p 2) * v 2).re = M := by
    have h7 : (conj (stretch ε p * p 1) * conifoldVelocity ε p v 1).re * (1 + normSq (p 2)) +
        normSq (stretch ε p * p 1) * (conj (p 2) * v 2).re =
        stretch ε p * fderiv ℝ (stretch ε) p v * (normSq (p 1) * (1 + normSq (p 2))) +
        stretch ε p ^ 2 * M := by
      simp [M, conifoldVelocity, normSq_apply]
      ring
    rw [h7, h5, h3]
    field_simp
    ring
  have h7 : fderiv ℝ (stretch ε) p v +
      ε ^ 2 / (stretch ε p * (normSq (p 1) * (1 + normSq (p 2)))) ^ 2 * M * stretch ε p = 0 := by
    refine mul_left_cancel₀ h4 ?_
    rw [mul_zero, mul_add, h5]
    field_simp
    ring
  have h8 := congrArg ((↑) : ℝ → ℂ) h7
  rw [ofReal_add, ofReal_mul, ofReal_zero] at h8
  rw [h6, show conifoldVelocity ε p v 1 =
    fderiv ℝ (stretch ε) p v * p 1 + stretch ε p * v 1 from rfl]
  linear_combination -p 1 * h8

/-- The real part of the volume form on the frame for `ε = 0`.  Here `ζ = a + ib`, the coordinates
`x` and `y` are `α₁ + iα₂` and `β₁ - ib`, and two vectors of the frame have the coordinates
`(g₁ + ig₁', k₁ + ik₁', n)` and `(g₂ + ig₂', k₂ + ik₂', in)`. -/
theorem frame_identity {a b e P Q E n ρ₁ ρ₂ α₁ α₂ β₁ g₁ g₁' g₂ g₂' k₁ k₁' k₂ k₂' : ℝ}
    (hn : n = 1 + a ^ 2 + b ^ 2)
    (hE : E = (Q + P * e ^ 2) * (1 - a ^ 2 - b ^ 2) + 2 * e * (P - Q) * a)
    (hα₁ : α₁ = 1 - e * a) (hα₂ : α₂ = e * b) (hβ₁ : β₁ = e + a)
    (h1 : E * ρ₁ = Q * (e + 2 * a - e * (a ^ 2 - b ^ 2)) -
      P * e * (1 - 2 * e * a - (a ^ 2 - b ^ 2)))
    (h2 : E * ρ₂ = Q * (2 * b - 2 * e * a * b) + P * e * (2 * e * b + 2 * a * b))
    (hg₁ : g₁ = ρ₁ * α₁ - (e + 2 * a - e * (a ^ 2 - b ^ 2))) (hg₁' : g₁' = ρ₁ * α₂ - 2 * e * a * b)
    (hg₂ : g₂ = ρ₂ * α₁ - (2 * b - 2 * e * a * b)) (hg₂' : g₂' = ρ₂ * α₂ + e * (1 + a ^ 2 - b ^ 2))
    (hk₁ : k₁ = ρ₁ * β₁ + (1 - 2 * e * a - (a ^ 2 - b ^ 2))) (hk₁' : k₁' = -ρ₁ * b + 2 * a * b)
    (hk₂ : k₂ = ρ₂ * β₁ - (2 * e * b + 2 * a * b)) (hk₂' : k₂' = -ρ₂ * b - (1 + a ^ 2 - b ^ 2)) :
    E * (-Q * n * (α₁ * (k₁ - k₂') - α₂ * (k₁' + k₂)) +
      P * n * (β₁ * (g₁ - g₂') + b * (g₁' + g₂)) +
      (P + Q) * (a * (g₁ * k₂' + g₁' * k₂ - k₁ * g₂' - k₁' * g₂) +
        b * (g₁ * k₂ - g₁' * k₂' - k₁ * g₂ + k₁' * g₂'))) =
     -n * (E ^ 2 + (1 + e ^ 2) * (Q ^ 2 + P ^ 2 * e ^ 2) * n ^ 2) := by
  linear_combination (norm := skip) (-Q * n * (α₁ * β₁ + α₂ * b) + P * n * (β₁ * α₁ + b * α₂) +
    (P + Q) * (a * (α₁ * k₂' + α₂ * k₂ - β₁ * g₂' + b * g₂) +
      b * (α₁ * k₂ - α₂ * k₂' - β₁ * g₂ - b * g₂'))) * h1 +
    (-Q * n * (α₁ * b - α₂ * β₁) + P * n * (-(β₁ * α₂) + b * α₁) +
    (P + Q) * (a * (-(g₁ * b) + g₁' * β₁ - k₁ * α₂ - k₁' * α₁) +
      b * (g₁ * β₁ + g₁' * b - k₁ * α₁ + k₁' * α₂))) * h2
  rw [hk₁, hk₁', hk₂, hk₂', hg₁, hg₁', hg₂, hg₂', hα₁, hα₂, hβ₁, hE, hn]
  ring

/-- The change of the real part of the volume form when `ε` is not `0`: the frame is moved by the
multiples `ν₁` and `ν₂` of the coordinate `y`. -/
theorem stretched_frame_identity {a b e P Q E n ρ₁ ρ₂ α₁ α₂ β₁ g₁ g₁' g₂ g₂' ν₁ ν₂ : ℝ}
    (hn : n = 1 + a ^ 2 + b ^ 2)
    (hE : E = (Q + P * e ^ 2) * (1 - a ^ 2 - b ^ 2) + 2 * e * (P - Q) * a)
    (hα₁ : α₁ = 1 - e * a) (hα₂ : α₂ = e * b) (hβ₁ : β₁ = e + a)
    (h1 : E * ρ₁ = Q * (e + 2 * a - e * (a ^ 2 - b ^ 2)) -
      P * e * (1 - 2 * e * a - (a ^ 2 - b ^ 2)))
    (h2 : E * ρ₂ = Q * (2 * b - 2 * e * a * b) + P * e * (2 * e * b + 2 * a * b))
    (hg₁ : g₁ = ρ₁ * α₁ - (e + 2 * a - e * (a ^ 2 - b ^ 2))) (hg₁' : g₁' = ρ₁ * α₂ - 2 * e * a * b)
    (hg₂ : g₂ = ρ₂ * α₁ - (2 * b - 2 * e * a * b)) (hg₂' : g₂' = ρ₂ * α₂ + e * (1 + a ^ 2 - b ^ 2))
    (hν₁ : ν₁ = ρ₁ * (β₁ ^ 2 + b ^ 2) + (α₁ * β₁ + α₂ * b))
    (hν₂ : ν₂ = ρ₂ * (β₁ ^ 2 + b ^ 2) - (α₂ * β₁ - α₁ * b)) :
    E * (-Q * n * (α₁ * (ν₁ * β₁ + ν₂ * b) - α₂ * (-ν₁ * b + ν₂ * β₁)) +
      (P + Q) * (a * (-g₁ * ν₂ * b + g₁' * ν₂ * β₁ - ν₁ * β₁ * g₂' + ν₁ * b * g₂) +
        b * (g₁ * ν₂ * β₁ + g₁' * ν₂ * b - ν₁ * β₁ * g₂ - ν₁ * b * g₂'))) =
     -n ^ 2 * (1 + e ^ 2) * (b ^ 2 * (1 + e ^ 2) * (Q ^ 2 + P ^ 2 * e ^ 2) +
        (a * (Q + P * e ^ 2) + e * (Q + P * (a ^ 2 + b ^ 2))) ^ 2) := by
  linear_combination (norm := skip) (-Q * n * ((β₁ ^ 2 + b ^ 2) * (α₁ * β₁ + α₂ * b)) +
      (P + Q) * (a * (ν₂ * (α₂ * β₁ - α₁ * b) + (β₁ ^ 2 + b ^ 2) * (b * g₂ - β₁ * g₂')) +
        b * (ν₂ * (α₁ * β₁ + α₂ * b) - (β₁ ^ 2 + b ^ 2) * (β₁ * g₂ + b * g₂')))) * h1 +
    (-Q * n * ((β₁ ^ 2 + b ^ 2) * (α₁ * b - α₂ * β₁)) +
      (P + Q) * (a * ((β₁ ^ 2 + b ^ 2) * (g₁' * β₁ - g₁ * b) - ν₁ * (β₁ * α₂ - b * α₁)) +
        b * ((β₁ ^ 2 + b ^ 2) * (g₁ * β₁ + g₁' * b) - ν₁ * (β₁ * α₁ + b * α₂)))) * h2
  rw [hν₁, hν₂, hg₁, hg₁', hg₂, hg₂', hα₁, hα₂, hβ₁, hE, hn]
  ring

/-- The tangent space at a point of the slice contains three vectors on which the volume form
`dx ∧ dy ∧ dζ` has a value with negative real part. -/
theorem exists_re_det_neg {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {ε R : ℝ} {p : Fin 3 → ℂ}
    (hp : p ∈ brane P Q ε) (hR : 0 < R) (hA : baseFst ε p = R)
    (hB : baseSnd ε p = R * √(1 + ε ^ 2)) :
    ∃ v : Fin 3 → Fin 3 → ℂ, (∀ i, v i ∈ braneTangent P Q ε p) ∧ (Matrix.of v).det.re < 0 := by
  obtain ⟨hx, hy⟩ := eq_of_base hA hB
  have hval := (eq_slicePoint hQ hp hR hA hB).1
  have hn0 : 0 < 1 + normSq (p 2) := add_pos_of_pos_of_nonneg one_pos (normSq_nonneg _)
  have hr0 : 0 < R / (1 + normSq (p 2)) := div_pos hR hn0
  have hR' : R = R / (1 + normSq (p 2)) * (1 + normSq (p 2)) := (div_mul_cancel₀ _ hn0.ne').symm
  rw [sliceValue_eq] at hval
  have hE : 0 < sliceFactor P Q √(1 + ε ^ 2) (p 2) := pos_of_mul_pos_right hval hn0.le
  set r := R / (1 + normSq (p 2))
  set e := √(1 + ε ^ 2)
  obtain ⟨v₁, hv₁, a1, ρ₁, h1⟩ :=
    exists_isBraneVelocity_zero hP hQ hp hR hA hB ((1 + normSq (p 2) : ℝ) * 1)
  obtain ⟨v₂, hv₂, b1, ρ₂, h2⟩ :=
    exists_isBraneVelocity_zero hP hQ hp hR hA hB ((1 + normSq (p 2) : ℝ) * I)
  obtain ⟨a2, a3, a4⟩ := eq_of_isBraneVelocity_zero hr0.ne' hx hy a1 (hR' ▸ hA) (hR' ▸ hB) h1
  obtain ⟨b2, b3, b4⟩ := eq_of_isBraneVelocity_zero hr0.ne' hx hy b1 (hR' ▸ hA) (hR' ▸ hB) h2
  refine ⟨![![Q * I * p 0, P * I * p 1, -(P + Q) * I * p 2], v₁, v₂], ?_, ?_⟩
  · intro i
    fin_cases i
    exacts [rotation_velocity_mem_braneTangent hp, hv₁, hv₂]
  · obtain ⟨κ, hκ, hs⟩ := exists_stretch_mul ε hp.1
    have c1 := hs v₁
    have c2 := hs v₂
    have hs0 := stretch_pos ε hp.1
    rw [hy, a1, a3] at c1
    rw [hy, b1, b3] at c2
    have hd : (stretch ε p : ℂ) *
        (Matrix.of ![![Q * I * p 0, P * I * p 1, -(P + Q) * I * p 2], v₁, v₂]).det =
        I * (Q * p 0 * (stretch ε p * v₁ 1 * v₂ 2 - v₁ 2 * (stretch ε p * v₂ 1)) -
          P * (stretch ε p * p 1) * (v₁ 0 * v₂ 2 - v₁ 2 * v₂ 0) -
          (P + Q) * p 2 * (v₁ 0 * (stretch ε p * v₂ 1) - stretch ε p * v₁ 1 * v₂ 0)) := by
      rw [Matrix.det_fin_three]
      simp
      ring
    generalize (Matrix.of ![![Q * I * p 0, P * I * p 1, -(P + Q) * I * p 2], v₁, v₂]).det = D at *
    have hd' := congrArg re hd
    rw [re_ofReal_mul, c1, c2, hx, hy, a1, a2, b1, b2] at hd'
    have hn : 1 + normSq (p 2) = 1 + (p 2).re ^ 2 + (p 2).im ^ 2 := by
      rw [normSq_apply]
      ring
    have hE' : sliceFactor P Q e (p 2) = (Q + P * e ^ 2) * (1 - (p 2).re ^ 2 - (p 2).im ^ 2) +
        2 * e * (P - Q) * (p 2).re := by
      rw [sliceFactor, normSq_apply]
      ring
    have a5 : sliceFactor P Q e (p 2) * ρ₁ =
        Q * (e + 2 * (p 2).re - e * ((p 2).re ^ 2 - (p 2).im ^ 2)) -
          P * e * (1 - 2 * e * (p 2).re - ((p 2).re ^ 2 - (p 2).im ^ 2)) := by
      rw [a4]
      simp
      ring
    have b5 : sliceFactor P Q e (p 2) * ρ₂ = Q * (2 * (p 2).im - 2 * e * (p 2).re * (p 2).im) +
        P * e * (2 * e * (p 2).im + 2 * (p 2).re * (p 2).im) := by
      rw [b4]
      simp
      ring
    have k1 := frame_identity hn hE' rfl rfl rfl a5 b5 rfl rfl rfl rfl rfl rfl rfl rfl
    have k2 := stretched_frame_identity hn hE' rfl rfl rfl a5 b5 rfl rfl rfl rfl rfl rfl
    clear a2 a3 a4 a5 b2 b3 b4 b5 c1 c2 hd hs h1 h2 hx hy hA hB
    simp only [hn] at k1 k2
    set n := 1 + (p 2).re ^ 2 + (p 2).im ^ 2 with hn'
    have hD : sliceFactor P Q e (p 2) * (stretch ε p * D.re) =
        -(r ^ 2 * n * (sliceFactor P Q e (p 2) ^ 2 + (1 + e ^ 2) * (Q ^ 2 + P ^ 2 * e ^ 2) * n ^ 2 +
          κ * r ^ 2 * n ^ 2 * (1 + e ^ 2) * ((p 2).im ^ 2 * (1 + e ^ 2) * (Q ^ 2 + P ^ 2 * e ^ 2) +
            ((p 2).re * (Q + P * e ^ 2) + e * (Q + P * ((p 2).re ^ 2 + (p 2).im ^ 2))) ^ 2))) := by
      rw [hd', hn]
      simp [normSq_apply]
      linear_combination r ^ 2 * k1 + κ * r ^ 4 * n * k2
    refine neg_of_mul_neg_right (neg_of_mul_neg_right ?_ hE.le) hs0.le
    rw [hD]
    exact neg_neg_of_pos (by positivity)

end Supplements.TorusKnotBrane

end
