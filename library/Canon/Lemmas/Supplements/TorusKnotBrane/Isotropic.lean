/-
The brane of a torus knot is isotropic.
-/
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.BraneTangent
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The brane of a torus knot is isotropic

The radial map carries the resolved conifold without its projective line to the conifold `xz = yw`.
It pulls the standard symplectic form of `ℂ⁴` back to the Kähler form of the resolved conifold.  On
the brane the base point of the covector moves along the knot, and the pairing of the covector with
the velocity of the knot is constant.  These equations make the Kähler form vanish on the tangent
spaces of the brane.

## Main results

* `Supplements.TorusKnotBrane.im_sum_fderiv_conifoldPoint`: the map to the conifold is symplectic.
* `Supplements.TorusKnotBrane.kahlerForm_eq_zero`: the brane is isotropic.
-/

noncomputable section

namespace Supplements.TorusKnotBrane

open Complex ComplexConjugate GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane

/-- The Kähler form `ω + ε² ω_(ℙ¹)` of the resolved conifold at the point `p = (x, y, ζ)` of the
chart, on which `z = yζ` and `w = xζ`. -/
def kahlerForm (ε : ℝ) (p v w : Fin 3 → ℂ) : ℝ :=
  (conj (v 0) * w 0 + conj (v 1) * w 1 + conj (v 1 * p 2 + p 1 * v 2) * (w 1 * p 2 + p 1 * w 2) +
    conj (v 0 * p 2 + p 0 * v 2) * (w 0 * p 2 + p 0 * w 2)).im +
    ε ^ 2 * (conj (v 2) * w 2).im / (1 + ‖p 2‖ ^ 2) ^ 2

/-- The point of the conifold `xz = yw` to which the radial map carries a point of the chart. -/
def conifoldPoint (ε : ℝ) (p : Fin 3 → ℂ) : Fin 4 → ℂ :=
  radialMap ε ![p 0, p 1, p 1 * p 2, p 0 * p 2]

/-- The coordinates of the point of the conifold. -/
theorem conifoldPoint_eq (ε : ℝ) (p : Fin 3 → ℂ) :
    conifoldPoint ε p = ![p 0, stretch ε p * p 1, stretch ε p * (p 1 * p 2), p 0 * p 2] := rfl

/-- The velocity of the point of the conifold, when the point of the chart has the velocity `v`. -/
def conifoldVelocity (ε : ℝ) (p v : Fin 3 → ℂ) : Fin 4 → ℂ :=
  ![v 0, fderiv ℝ (stretch ε) p v * p 1 + stretch ε p * v 1,
    fderiv ℝ (stretch ε) p v * (p 1 * p 2) + stretch ε p * (v 1 * p 2 + p 1 * v 2),
    v 0 * p 2 + p 0 * v 2]

/-- The coordinates along a line. -/
theorem hasDerivAt_line (p v : Fin 3 → ℂ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => (p + t • v : Fin 3 → ℂ) i) (v i) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v i)).const_add (p i)

/-- The point of the conifold along a line. -/
theorem hasDerivAt_conifoldPoint (ε : ℝ) {p : Fin 3 → ℂ} (hp : p 1 ≠ 0) (v : Fin 3 → ℂ)
    (i : Fin 4) :
    HasDerivAt (fun t : ℝ => conifoldPoint ε (p + t • v) i) (conifoldVelocity ε p v i) 0 := by
  have h0 := hasDerivAt_line p v
  have hs : HasDerivAt (fun t : ℝ => stretch ε (p + t • v)) (fderiv ℝ (stretch ε) p v) 0 :=
    (differentiableAt_stretch ε hp).hasFDerivAt.hasLineDerivAt v
  fin_cases i
  · exact h0 0
  · exact (hs.ofReal_comp.mul (h0 1)).congr_deriv (by simp [conifoldVelocity])
  · exact (hs.ofReal_comp.mul ((h0 1).mul (h0 2))).congr_deriv (by simp [conifoldVelocity])
  · exact ((h0 0).mul (h0 2)).congr_deriv (by simp [conifoldVelocity])

/-- The point of the conifold depends smoothly on the point of the chart, away from `y = 0`. -/
theorem differentiableAt_conifoldPoint (ε : ℝ) {p : Fin 3 → ℂ} (hp : p 1 ≠ 0) :
    DifferentiableAt ℝ (conifoldPoint ε) p := by
  have h : DifferentiableAt ℝ (fun p : Fin 3 → ℂ => (stretch ε p : ℂ)) p :=
    ofRealCLM.differentiableAt.comp p (differentiableAt_stretch ε hp)
  have h1 : DifferentiableAt ℝ (fun p : Fin 3 → ℂ => p 1 * p 2) p := by fun_prop
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact differentiableAt_apply 0 p
  · exact h.mul (differentiableAt_apply 1 p)
  · exact h.mul h1
  · exact (differentiableAt_apply 0 p).mul (differentiableAt_apply 2 p)

/-- The derivative of the map to the conifold. -/
theorem fderiv_conifoldPoint (ε : ℝ) {p : Fin 3 → ℂ} (hp : p 1 ≠ 0) (v : Fin 3 → ℂ) :
    fderiv ℝ (conifoldPoint ε) p v = conifoldVelocity ε p v :=
  ((differentiableAt_conifoldPoint ε hp).hasFDerivAt.hasLineDerivAt v).unique
    (hasDerivAt_pi.2 (hasDerivAt_conifoldPoint ε hp v))

/-- The square of the radial factor. -/
theorem stretch_sq (ε : ℝ) {p : Fin 3 → ℂ} (hp : p 1 ≠ 0) :
    stretch ε p ^ 2 = 1 + ε ^ 2 / (‖p 1‖ ^ 2 * (1 + ‖p 2‖ ^ 2)) := by
  have h : 0 < ‖p 1‖ ^ 2 * (1 + ‖p 2‖ ^ 2) := by positivity
  have h1 : ‖p 1‖ ^ 2 + ‖p 1 * p 2‖ ^ 2 = ‖p 1‖ ^ 2 * (1 + ‖p 2‖ ^ 2) := by
    rw [norm_mul]
    ring
  rw [stretch, h1, div_pow, Real.sq_sqrt h.le, Real.sq_sqrt (by positivity)]
  field_simp

/-- The speed of the radial factor. -/
theorem stretch_mul_fderiv (ε : ℝ) {p : Fin 3 → ℂ} (hp : p 1 ≠ 0) (v : Fin 3 → ℂ) :
    stretch ε p * fderiv ℝ (stretch ε) p v = -(ε ^ 2 *
      ((conj (p 1) * v 1).re * (1 + ‖p 2‖ ^ 2) + ‖p 1‖ ^ 2 * (conj (p 2) * v 2).re) /
        (‖p 1‖ ^ 2 * (1 + ‖p 2‖ ^ 2)) ^ 2) := by
  have h0 := hasDerivAt_line p v
  have h : ‖p 1‖ ^ 2 * (1 + ‖p 2‖ ^ 2) ≠ 0 := by positivity
  have hs : HasDerivAt (fun t : ℝ => stretch ε (p + t • v)) (fderiv ℝ (stretch ε) p v) 0 :=
    (differentiableAt_stretch ε hp).hasFDerivAt.hasLineDerivAt v
  have h1 := ((((h0 1).norm_sq.mul ((h0 2).norm_sq.const_add 1)).inv (by simpa using h)).const_mul
    (ε ^ 2)).const_add 1
  have h2 := (hs.pow 2).unique (h1.congr_of_eventuallyEq ?_)
  · simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.add_apply,
      Pi.zero_apply, Pi.mul_apply, Complex.inner] at h2
    rw [mul_comm (conj (p 1)), mul_comm (conj (p 2))]
    field_simp at h2 ⊢
    linear_combination h2
  · have h3 : Filter.Tendsto (fun t : ℝ => (p + t • v : Fin 3 → ℂ) 1) (nhds 0) (nhds (p 1)) := by
      simpa using (h0 1).continuousAt.tendsto
    filter_upwards [h3.eventually_ne hp] with t ht
    exact stretch_sq ε ht

/-- The standard symplectic form of `ℂ⁴` on two velocities in the conifold. -/
theorem im_sum_conifoldVelocity (ε : ℝ) {p : Fin 3 → ℂ} (hp : p 1 ≠ 0) (v w : Fin 3 → ℂ) :
    (∑ i, conj (conifoldVelocity ε p v i) * conifoldVelocity ε p w i).im = kahlerForm ε p v w := by
  have hN : ‖p 1‖ ^ 2 * (1 + ‖p 2‖ ^ 2) ≠ 0 := by positivity
  have h : (∑ i, conj (conifoldVelocity ε p v i) * conifoldVelocity ε p w i).im =
      (conj (v 0) * w 0 + conj (v 0 * p 2 + p 0 * v 2) * (w 0 * p 2 + p 0 * w 2)).im +
      stretch ε p ^ 2 * (conj (v 1) * w 1 +
        conj (v 1 * p 2 + p 1 * v 2) * (w 1 * p 2 + p 1 * w 2)).im +
      stretch ε p * fderiv ℝ (stretch ε) p v * (conj (p 1) * w 1 +
        conj (p 1 * p 2) * (w 1 * p 2 + p 1 * w 2)).im -
      stretch ε p * fderiv ℝ (stretch ε) p w * (conj (p 1) * v 1 +
        conj (p 1 * p 2) * (v 1 * p 2 + p 1 * v 2)).im := by
    simp [Fin.sum_univ_four, conifoldVelocity]
    ring
  rw [h, stretch_sq ε hp, stretch_mul_fderiv ε hp v, stretch_mul_fderiv ε hp w, kahlerForm]
  simp only [← normSq_eq_norm_sq] at hN ⊢
  have h1 : 1 + normSq (p 2) ≠ 0 := right_ne_zero_of_mul hN
  have h2 : normSq (p 1) ≠ 0 := left_ne_zero_of_mul hN
  field_simp
  simp [normSq_apply]
  ring

/-- **The map from the resolved conifold to the conifold is symplectic**: it pulls the standard
form of `ℂ⁴` back to the Kähler form. -/
theorem im_sum_fderiv_conifoldPoint (ε : ℝ) {p : Fin 3 → ℂ} (hp : p 1 ≠ 0) (v w : Fin 3 → ℂ) :
    (∑ i, conj (fderiv ℝ (conifoldPoint ε) p v i) * fderiv ℝ (conifoldPoint ε) p w i).im =
      kahlerForm ε p v w := by
  rw [fderiv_conifoldPoint ε hp, fderiv_conifoldPoint ε hp, im_sum_conifoldVelocity ε hp]

/-- A velocity is tangent to the brane at first order if the base point moves along the knot at the
speed `τ`, while its length grows at the rate `ρ`, and the pairing of the covector with the velocity
of the knot does not change. -/
def IsBraneVelocity (P Q : ℕ) (ε : ℝ) (p v : Fin 3 → ℂ) (ρ τ : ℝ) : Prop :=
  conifoldVelocity ε p v 0 + conj (conifoldVelocity ε p v 2) = (ρ + Q * τ * I) * baseFst ε p ∧
  conifoldVelocity ε p v 1 - conj (conifoldVelocity ε p v 3) = (ρ + P * τ * I) * baseSnd ε p ∧
  Q * ((conj (conifoldPoint ε p 0) * conifoldVelocity ε p v 0).re -
      (conj (conifoldPoint ε p 2) * conifoldVelocity ε p v 2).re) +
    P * ((conj (conifoldPoint ε p 1) * conifoldVelocity ε p v 1).re -
      (conj (conifoldPoint ε p 3) * conifoldVelocity ε p v 3).re) = 0

/-- The directions of the tangent cone of the brane. -/
theorem exists_isBraneVelocity_of_mem_tangentConeAt {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {ε : ℝ}
    {p v : Fin 3 → ℂ} (hp : p ∈ brane P Q ε) (hv : v ∈ tangentConeAt ℝ (brane P Q ε) p) :
    ∃ ρ τ : ℝ, IsBraneVelocity P Q ε p v ρ τ := by
  have he : √(1 + ε ^ 2) ≠ 0 := by positivity
  have he' : √(1 + ε ^ 2) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hn (θ : ℝ) (k : ℕ) : ‖exp (k * θ * I)‖ = 1 := by
    exact_mod_cast norm_exp_ofReal_mul_I (k * θ)
  obtain ⟨h1, R, θ, hR, hA, hB, -⟩ := mem_brane_iff.1 hp
  have hd := hasDerivAt_conifoldPoint ε h1 v
  have hdA : HasDerivAt (fun t : ℝ => baseFst ε (p + t • v))
      (conifoldVelocity ε p v 0 + conj (conifoldVelocity ε p v 2)) 0 := (hd 0).add (hd 2).star
  have hdB : HasDerivAt (fun t : ℝ => baseSnd ε (p + t • v))
      (conifoldVelocity ε p v 1 - conj (conifoldVelocity ε p v 3)) 0 := (hd 1).sub (hd 3).star
  unfold IsBraneVelocity
  set dA := conifoldVelocity ε p v 0 + conj (conifoldVelocity ε p v 2)
  set dB := conifoldVelocity ε p v 1 - conj (conifoldVelocity ε p v 3)
  have hA0 : baseFst ε p ≠ 0 := by
    rw [hA]
    simp [hR.ne']
  have hB0 : baseSnd ε p ≠ 0 := by
    rw [hB]
    simp [hR.ne', he]
  have hAB : normSq (baseSnd ε p) = (1 + ε ^ 2) * normSq (baseFst ε p) := by
    simp only [normSq_eq_norm_sq, hA, hB, norm_mul, hn θ, mul_pow, norm_real, Real.norm_eq_abs,
      sq_abs, he']
    ring
  have hA1 : normSq (baseFst ε p) ≠ 0 := normSq_eq_zero.not.2 hA0
  have e1 : (dA / baseFst ε p).re = (dB / baseSnd ε p).re := by
    have h := eq_zero_of_mem_tangentConeAt (c := 0)
      (F := fun p => ‖baseSnd ε p‖ ^ 2 - (1 + ε ^ 2) * ‖baseFst ε p‖ ^ 2)
      ((DifferentiableAt.norm_sq ℂ (differentiableAt_baseSnd ε h1)).sub
        ((DifferentiableAt.norm_sq ℂ (differentiableAt_baseFst ε h1)).const_mul _)) ?_ hv
      (hdB.norm_sq.sub (hdA.norm_sq.const_mul _))
    · rw [div_re, div_re, hAB]
      simp only [zero_smul, add_zero, Complex.inner, mul_re, conj_re, conj_im] at h
      field_simp
      linear_combination -h / 2
    · intro y hy
      obtain ⟨-, R, θ, -, hA, hB, -⟩ := mem_brane_iff.1 hy
      simp only [hA, hB, norm_mul, hn θ, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, he']
      ring
  have e2 : P * (dA / baseFst ε p).im = Q * (dB / baseSnd ε p).im := by
    have hreal {y : Fin 3 → ℂ} (hy : y ∈ brane P Q ε) :
        ∃ L : ℝ, L ≠ 0 ∧ baseFst ε y ^ P * conj (baseSnd ε y) ^ Q = L := by
      obtain ⟨-, R, θ, hR, hA, hB, -⟩ := mem_brane_iff.1 hy
      refine ⟨R ^ P * (R * √(1 + ε ^ 2)) ^ Q, by positivity, ?_⟩
      have h3 : exp (Q * θ * I) ^ P * conj (exp (P * θ * I)) ^ Q = 1 := by
        rw [← exp_conj, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_zero]
        congr 1
        simp
        ring
      rw [hA, hB]
      push_cast
      rw [map_mul, map_mul, conj_ofReal, conj_ofReal]
      linear_combination (R : ℂ) ^ P * (R * √(1 + ε ^ 2)) ^ Q * h3
    have h := eq_zero_of_mem_tangentConeAt (c := 0)
      (F := fun p => (baseFst ε p ^ P * conj (baseSnd ε p) ^ Q).im)
      (imCLM.differentiableAt.comp _ (((differentiableAt_baseFst ε h1).pow P).mul
        ((differentiableAt_baseSnd ε h1).star.pow Q)))
      (fun y hy => by
        obtain ⟨L, -, h⟩ := hreal hy
        rw [h, ofReal_im]) hv
      (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hdA.fun_pow P).mul (hdB.star.fun_pow Q)))
    obtain ⟨L, hL, hL'⟩ := hreal hp
    have h2 : P * baseFst ε p ^ (P - 1) * dA * conj (baseSnd ε p) ^ Q +
        baseFst ε p ^ P * (Q * conj (baseSnd ε p) ^ (Q - 1) * conj dB) =
        (P * (dA / baseFst ε p) + Q * conj (dB / baseSnd ε p)) * L := by
      have h3 : dA = dA / baseFst ε p * baseFst ε p := (div_mul_cancel₀ _ hA0).symm
      have h4 : conj dB = conj (dB / baseSnd ε p) * conj (baseSnd ε p) := by
        rw [← map_mul, div_mul_cancel₀ _ hB0]
      rw [← hL', ← pow_sub_one_mul hP.ne' (baseFst ε p),
        ← pow_sub_one_mul hQ.ne' (conj (baseSnd ε p))]
      linear_combination P * baseFst ε p ^ (P - 1) * conj (baseSnd ε p) ^ (Q - 1) *
        conj (baseSnd ε p) * h3 + Q * baseFst ε p ^ (P - 1) * baseFst ε p *
        conj (baseSnd ε p) ^ (Q - 1) * h4
    simp only [zero_smul, add_zero] at h
    have h3 := (congrArg im h2).symm.trans h
    have h4 : ((P * (dA / baseFst ε p) + Q * conj (dB / baseSnd ε p)) * L).im =
        (P * (dA / baseFst ε p).im - Q * (dB / baseSnd ε p).im) * L := by
      rw [im_mul_ofReal, add_im, ← ofReal_natCast, ← ofReal_natCast, im_ofReal_mul, im_ofReal_mul,
        conj_im]
      ring
    rw [h4] at h3
    linear_combination (mul_eq_zero.1 h3).resolve_right hL
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  refine ⟨(dA / baseFst ε p).re, (dA / baseFst ε p).im / Q, ?_, ?_, ?_⟩
  · rw [← div_eq_iff hA0]
    refine Complex.ext ?_ ?_
    · simp [-ofReal_div]
    · simp [-ofReal_div]
      field_simp
  · rw [← div_eq_iff hB0]
    refine Complex.ext ?_ ?_
    · simp [e1, -ofReal_div]
    · simp [-ofReal_div]
      field_simp
      linear_combination -e2
  · have h2 (i : Fin 4) : DifferentiableAt ℝ (fun y => ‖conifoldPoint ε y i‖ ^ 2) p :=
      (differentiableAt_pi.1 (differentiableAt_conifoldPoint ε h1) i).norm_sq ℂ
    have h := eq_zero_of_mem_tangentConeAt (c := Q + P * (1 + ε ^ 2))
      (F := fun y => Q * (‖conifoldPoint ε y 0‖ ^ 2 - ‖conifoldPoint ε y 2‖ ^ 2) +
        P * (‖conifoldPoint ε y 1‖ ^ 2 - ‖conifoldPoint ε y 3‖ ^ 2))
      ((((h2 0).sub (h2 2)).const_mul _).add (((h2 1).sub (h2 3)).const_mul _))
      (fun y hy => (mem_brane_iff.1 hy).2.choose_spec.choose_spec.2.2.2) hv
      ((((hd 0).norm_sq.sub (hd 2).norm_sq).const_mul _).add
        (((hd 1).norm_sq.sub (hd 3).norm_sq).const_mul _))
    simp only [zero_smul, add_zero, Complex.inner] at h
    simp only [mul_comm (conj _)]
    linear_combination h / 2

/-- The equations of the tangent space of the brane. -/
theorem exists_isBraneVelocity {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {ε : ℝ} {p v : Fin 3 → ℂ}
    (hp : p ∈ brane P Q ε) (hv : v ∈ braneTangent P Q ε p) :
    ∃ ρ τ : ℝ, IsBraneVelocity P Q ε p v ρ τ := by
  have hadd (v w : Fin 3 → ℂ) : conifoldVelocity ε p (v + w) =
      conifoldVelocity ε p v + conifoldVelocity ε p w := by
    ext i
    fin_cases i <;> simp [conifoldVelocity] <;> ring
  have hsmul (a : ℝ) (v : Fin 3 → ℂ) : conifoldVelocity ε p (a • v) =
      a • conifoldVelocity ε p v := by
    ext i
    fin_cases i <;> simp [conifoldVelocity] <;> ring
  induction hv using Submodule.span_induction with
  | mem v hv => exact exists_isBraneVelocity_of_mem_tangentConeAt hP hQ hp hv
  | zero => exact ⟨0, 0, by simp [conifoldVelocity], by simp [conifoldVelocity],
      by simp [conifoldVelocity]⟩
  | add v w _ _ hv hw =>
    obtain ⟨ρ, τ, h1, h2, h3⟩ := hv
    obtain ⟨ρ', τ', h1', h2', h3'⟩ := hw
    refine ⟨ρ + ρ', τ + τ', ?_, ?_, ?_⟩ <;> rw [hadd]
    · simp only [Pi.add_apply, map_add]
      push_cast
      linear_combination h1 + h1'
    · simp only [Pi.add_apply, map_add]
      push_cast
      linear_combination h2 + h2'
    · simp only [Pi.add_apply, mul_add, add_re]
      linear_combination h3 + h3'
  | smul a v _ hv =>
    obtain ⟨ρ, τ, h1, h2, h3⟩ := hv
    refine ⟨a * ρ, a * τ, ?_, ?_, ?_⟩ <;> rw [hsmul]
    · simp only [Pi.smul_apply, real_smul, map_mul, conj_ofReal]
      push_cast
      linear_combination a * h1
    · simp only [Pi.smul_apply, real_smul, map_mul, conj_ofReal]
      push_cast
      linear_combination a * h2
    · simp only [Pi.smul_apply, real_smul, mul_left_comm _ (a : ℂ), re_ofReal_mul]
      linear_combination a * h3

/-- **The brane is isotropic**: the Kähler form vanishes on its tangent spaces. -/
theorem kahlerForm_eq_zero {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {ε : ℝ} {p v w : Fin 3 → ℂ}
    (hp : p ∈ brane P Q ε) (hv : v ∈ braneTangent P Q ε p) (hw : w ∈ braneTangent P Q ε p) :
    kahlerForm ε p v w = 0 := by
  obtain ⟨ρ, τ, h1, h2, h3⟩ := exists_isBraneVelocity hP hQ hp hv
  obtain ⟨ρ', τ', h1', h2', h3'⟩ := exists_isBraneVelocity hP hQ hp hw
  have hc (v : Fin 3 → ℂ) : conifoldVelocity ε p v 0 * conifoldPoint ε p 2 +
      conifoldPoint ε p 0 * conifoldVelocity ε p v 2 = conifoldVelocity ε p v 1 *
      conifoldPoint ε p 3 + conifoldPoint ε p 1 * conifoldVelocity ε p v 3 := by
    simp [conifoldVelocity, conifoldPoint_eq]
    ring
  have h4 := hc v
  have h4' := hc w
  have hA : baseFst ε p = conifoldPoint ε p 0 + conj (conifoldPoint ε p 2) := rfl
  have hB : baseSnd ε p = conifoldPoint ε p 1 - conj (conifoldPoint ε p 3) := rfl
  rw [← im_sum_conifoldVelocity ε hp.1, Fin.sum_univ_four]
  rw [hA, ← eq_sub_iff_add_eq] at h1 h1'
  rw [hB, sub_eq_iff_eq_add] at h2 h2'
  clear hA hB hc
  generalize conifoldVelocity ε p v = a at *
  generalize conifoldVelocity ε p w = b at *
  generalize conifoldPoint ε p = q at *
  rw [h1, h2] at h3 h4 ⊢
  rw [h1', h2'] at h3' h4' ⊢
  have h5 := congrArg im h4
  have h5' := congrArg im h4'
  simp at h3 h3' h5 h5' ⊢
  linear_combination ρ * h5' - τ * h3' - ρ' * h5 + τ' * h3

end Supplements.TorusKnotBrane

end
