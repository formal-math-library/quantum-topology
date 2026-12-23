/-
The derivatives of the potential of a vortex in the directions of polynomials.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Dependence
import Canon.Lemmas.SeibergWitten.VortexLine.Family

/-!
# The derivatives of the potential

Let `P` be monic and `R` a polynomial of smaller degree. The derivative of the potential at `P` in
the direction of `R` solves a linear equation. It is bounded by the maximum of `R exp g`, where `g`
is the potential of `P`. The same holds for the second derivative. As the norm of a vortex is at
most one, its derivative is then small where the norm is close to one.

## Main definition

* `SeibergWitten.PlaneVortex.lineDerivPotential`: the derivative of the potential.

## Main results

* `SeibergWitten.PlaneVortex.laplacian_lineDerivPotential`: the linearised equation.
* `SeibergWitten.PlaneVortex.exists_abs_lineDerivPotential_le`: the bounds, with constants that
  depend on the degree only.
-/

open Complex Filter InnerProductSpace Laplacian Polynomial StableMappingClass.Moduli Topology
open SeibergWitten.VortexLine (contDiff_slice contDiff_deriv contDiff_fderiv hasDerivAt_fderiv
  hasDerivAt_time)
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {P R : ℂ[X]} {z : ℂ}

/-- The polynomials on the line through `P` in a direction of smaller degree. -/
theorem monic_add_C_mul (hP : P.Monic) (hR : R.degree < P.degree) (t : ℂ) :
    (P + C t * R).Monic ∧ (P + C t * R).natDegree = P.natDegree := by
  have h : (C t * R).degree < P.degree := by
    rw [← smul_eq_C_mul]
    exact (degree_smul_le t R).trans_lt hR
  exact ⟨hP.add_of_left h, natDegree_add_eq_left_of_degree_lt h⟩

/-- The potentials along a line of polynomials are a smooth family. -/
theorem contDiff_potential_line (hκ : 0 < κ) (hP : P.Monic) (hR : R.degree < P.degree) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => potential κ (P + C (p.1 : ℂ) * R) p.2 := by
  have h1 (i : ℕ) : ContDiff ℝ ∞ fun p : ℝ × ℂ => (P + C (p.1 : ℂ) * R).coeff i := by
    simp only [coeff_add, coeff_C_mul]
    exact contDiff_const.add ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  have h2 (p : ℝ × ℂ) := monic_add_C_mul hP hR (p.1 : ℂ)
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  exact contDiffAt_potential hκ (fun p => (h2 p).1) (fun p => (h2 p).2) (fun i => (h1 i).contDiffAt)
    contDiffAt_snd

variable (κ P R) in
/-- The derivative of the potential in the direction of the polynomial `R`. -/
def lineDerivPotential (z : ℂ) : ℝ :=
  deriv (fun t : ℝ => potential κ (P + C (t : ℂ) * R) z) 0

theorem contDiff_lineDerivPotential (hκ : 0 < κ) (hP : P.Monic) (hR : R.degree < P.degree) :
    ContDiff ℝ ∞ (lineDerivPotential κ P R) :=
  (contDiff_deriv (x := fun t z => potential κ (P + C (t : ℂ) * R) z)
    (contDiff_potential_line hκ hP hR)).comp (contDiff_const.prodMk contDiff_id)

/-- The Laplacian as a sum of second derivatives. -/
private theorem laplacian_eq_fderiv {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    Δ f z = fderiv ℝ (fun w => fderiv ℝ f w 1) z 1 + fderiv ℝ (fun w => fderiv ℝ f w I) z I := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  rw [fderiv_clm_apply h1 (differentiableAt_const _),
    fderiv_clm_apply h1 (differentiableAt_const _)]
  simp

/-- The linearised equation of the potential. -/
theorem laplacian_lineDerivPotential (hκ : 0 < κ) (hP : P.Monic) (hR : R.degree < P.degree)
    (z : ℂ) : Δ (lineDerivPotential κ P R) z = 2 * κ * Real.exp (2 * potential κ P z) *
      ((conj (P.eval z) * R.eval z).re + ‖P.eval z‖ ^ 2 * lineDerivPotential κ P R z) := by
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℂ → ℝ, H = fun (t : ℝ) z => potential κ (P + C (t : ℂ) * R) z :=
    ⟨_, rfl⟩
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => H p.1 p.2 := by
    rw [hH]
    exact contDiff_potential_line hκ hP hR
  have hv : lineDerivPotential κ P R = fun z => deriv (fun t => H t z) 0 := by
    rw [hH]
    rfl
  have hv' := contDiff_lineDerivPotential hκ hP hR
  have h3 (t : ℝ) : Δ (H t) z = κ * (‖P.eval z + t * R.eval z‖ ^ 2 * Real.exp (2 * H t z) - 1) := by
    rw [hH]
    dsimp only
    rw [laplacian_potential hκ (monic_add_C_mul hP hR t).1, eval_add, eval_mul, eval_C]
  have h5 : H 0 z = potential κ P z := by simp [hH]
  clear hH
  rw [hv] at hv' ⊢
  have h1 (v w : ℂ) : deriv (fun s => fderiv ℝ (H s) w v) 0 =
      fderiv ℝ (fun z => deriv (fun t => H t z) 0) w v := (hasDerivAt_fderiv hs 0 w v).deriv
  have h0 (v : ℂ) : HasDerivAt (fun s => fderiv ℝ (fun w => fderiv ℝ (H s) w v) z v)
      (fderiv ℝ (fun w => fderiv ℝ (fun z => deriv (fun t => H t z) 0) w v) z v) 0 := by
    have h := hasDerivAt_fderiv (x := fun t w => fderiv ℝ (H t) w v) (contDiff_fderiv hs v) 0 z v
    simpa only [h1] using h
  have h2 : HasDerivAt (fun t : ℝ => Δ (H t) z) (Δ (fun z => deriv (fun t => H t z) 0) z) 0 := by
    rw [laplacian_eq_fderiv hv']
    simp only [laplacian_eq_fderiv (contDiff_slice hs _)]
    exact (h0 1).add (h0 I)
  simp only [h3] at h2
  have h4 : HasDerivAt (fun t => H t z) (deriv (fun t => H t z) 0) 0 :=
    (hasDerivAt_time hs 0 z).differentiableAt.hasDerivAt
  have h6 : HasDerivAt (fun t : ℝ => P.eval z + t * R.eval z) (R.eval z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (R.eval z)).const_add (P.eval z)
  have h8 := ((h6.norm_sq.mul (h4.const_mul 2).exp).sub_const 1).const_mul κ
  rw [h2.unique h8, h5]
  simp [Complex.inner]
  ring

/-- The derivative of a function without negative values is small where the function is small. -/
private theorem abs_deriv_le_sqrt {f f' f'' : ℝ → ℝ} {δ M : ℝ} (hδ : 0 < δ)
    (hf : ∀ t, |t| ≤ δ → HasDerivAt f (f' t) t) (hf' : ∀ t, |t| ≤ δ → HasDerivAt f' (f'' t) t)
    (h0 : ∀ t, 0 ≤ f t) (h1 : f 0 ≤ 1) (hM : ∀ t, |t| ≤ δ → |f'' t| ≤ M) :
    |f' 0| ≤ (δ⁻¹ + M * δ) * √(f 0) := by
  have hδ0 : |(0 : ℝ)| ≤ δ := by rw [abs_zero]; exact hδ.le
  rcases (h0 0).eq_or_lt' with h2 | h2
  · have h3 : f' 0 = 0 := IsLocalMin.hasDerivAt_eq_zero
      (Eventually.of_forall fun t => h2.trans_le (h0 t)) (hf 0 hδ0)
    rw [h2, h3]
    simp
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 hδ0)
  have h3 (t s : ℝ) (ht : |t| ≤ s) (hs : s ≤ δ) : |f' t - f' 0| ≤ M * s := by
    have h4 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f') (s := Set.Icc (-δ) δ)
      (fun x hx => (hf' x (abs_le.2 hx)).hasDerivWithinAt) (fun x hx => hM x (abs_le.2 hx))
      (convex_Icc _ _) (abs_le.1 hδ0) (abs_le.1 (ht.trans hs))
    rw [sub_zero] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left ht hM0)
  set s := δ * √(f 0) with hs
  have hs0 : 0 < s := mul_pos hδ (Real.sqrt_pos.2 h2)
  have hsδ : s ≤ δ := mul_le_of_le_one_right hδ.le (Real.sqrt_le_one.2 h1)
  have h4 (t : ℝ) (ht : |t| = s) : |f t - f 0 - f' 0 * t| ≤ M * s * s := by
    have h5 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => f t - f' 0 * t)
      (s := Set.Icc (-s) s) (C := M * s) (x := 0) (y := t)
      (fun x hx => ((hf x ((abs_le.2 hx).trans hsδ)).sub
        ((hasDerivAt_id x).const_mul (f' 0))).hasDerivWithinAt) (fun x hx => by
          rw [mul_one]
          exact h3 x s (abs_le.2 hx) hsδ) (convex_Icc _ _) ⟨by linarith, hs0.le⟩ (abs_le.1 ht.le)
    rw [mul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, ht] at h5
    rwa [sub_right_comm] at h5
  have h5 := abs_le.1 (h4 s (abs_of_pos hs0))
  have h6 := abs_le.1 (h4 (-s) (by rw [abs_neg, abs_of_pos hs0]))
  have h7 : |f' 0| * s ≤ f 0 + M * s * s := by
    rcases abs_cases (f' 0) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith [h0 s, h0 (-s)]
  have h8 : f 0 = δ⁻¹ * √(f 0) * s := by
    rw [hs]
    field_simp
    rw [Real.sq_sqrt h2.le]
  refine le_of_mul_le_mul_right (h7.trans_eq ?_) hs0
  rw [add_mul, add_mul, ← h8, hs]
  ring

/-- Along a line of polynomials the potential has bounded derivatives. -/
private theorem exists_abs_deriv_potential_le (hκ : 0 < κ) (m : ℕ) : ∃ δ A : ℝ, 0 < δ ∧ 0 ≤ A ∧
    ∀ {P R : ℂ[X]} {K : ℝ}, P.Monic → P.natDegree = m → R.degree < P.degree → 0 < K →
      (∀ z, ‖R.eval z‖ * Real.exp (potential κ P z) ≤ K) → ∀ t : ℝ, |t| ≤ δ / K → ∀ z,
        ‖R.eval z‖ * Real.exp (potential κ (P + C (t : ℂ) * R) z) ≤ 2 * K ∧
        |deriv (fun t : ℝ => potential κ (P + C (t : ℂ) * R) z) t| ≤ A * K ∧
        |deriv (deriv fun t : ℝ => potential κ (P + C (t : ℂ) * R) z) t| ≤ A * K ^ 2 := by
  obtain ⟨B, hB, hle⟩ := exists_abs_potential_sub_le hκ m
  obtain ⟨A₁, hA₁⟩ := exists_norm_iteratedFDeriv_potential_le.{0} hκ m one_ne_zero
  obtain ⟨A₂, hA₂⟩ := exists_norm_iteratedFDeriv_potential_le.{0} hκ m two_ne_zero
  refine ⟨(6 * (B + 1))⁻¹, max (2 * |A₁|) (4 * |A₂|), by positivity, by positivity,
    fun {P R K} hP hm hR hK hRK t ht => ?_⟩
  set δ := (6 * (B + 1))⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hBδ : B * (3 * δ) ≤ 1 / 2 := by
    rw [hδ, ← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have htK : |t| * K ≤ δ := (le_div_iff₀ hK).1 ht
  have h1 (z : ℂ) : |potential κ (P + C (t : ℂ) * R) z - potential κ P z| ≤ 1 / 2 := by
    refine (hle hP (monic_add_C_mul hP hR t).1 hm ((monic_add_C_mul hP hR t).2.trans hm)
      (η := 3 * δ) (by positivity) (by linarith) (fun z => ?_) z).trans hBδ
    have h2 := (potential_spec hκ hP).2.norm_le_one z
    rw [norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp] at h2
    have h3 : |t| * (‖R.eval z‖ * Real.exp (potential κ P z)) ≤ δ :=
      (mul_le_mul_of_nonneg_left (hRK z) (abs_nonneg t)).trans htK
    have h4 := abs_norm_sub_norm_le (P.eval z + t * R.eval z) (P.eval z)
    have h5 := norm_add_le (P.eval z) (t * R.eval z)
    rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs] at h4
    rw [norm_mul, norm_real, Real.norm_eq_abs] at h5
    rw [eval_add, eval_mul, eval_C, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity), two_mul,
      Real.exp_add]
    set e := Real.exp (potential κ P z)
    have he : 0 < e := Real.exp_pos _
    calc _ ≤ (2 * ‖P.eval z‖ + |t| * ‖R.eval z‖) * (|t| * ‖R.eval z‖) * (e * e) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) h4 (abs_nonneg _) (by positivity))
            (by positivity)
      _ = (2 * (‖P.eval z‖ * e) + |t| * (‖R.eval z‖ * e)) * (|t| * (‖R.eval z‖ * e)) := by ring
      _ ≤ (2 * 1 + 1) * δ := by gcongr; linarith
      _ = 3 * δ := by ring
  have h2 (z : ℂ) : ‖R.eval z‖ * Real.exp (potential κ (P + C (t : ℂ) * R) z) ≤ 2 * K := by
    have h3 : Real.exp (potential κ (P + C (t : ℂ) * R) z) ≤ Real.exp (potential κ P z) * 2 := by
      rw [← sub_add_cancel (potential κ (P + C (t : ℂ) * R) z) (potential κ P z), add_comm,
        Real.exp_add]
      gcongr
      refine (Real.exp_le_exp.2 ((le_abs_self _).trans (h1 z))).trans ?_
      have h4 : Real.exp (1 / 2) * Real.exp (1 / 2) < 3 := by
        rw [← Real.exp_add, add_halves]
        exact Real.exp_one_lt_three
      nlinarith [Real.exp_pos (1 / 2)]
    refine (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans ?_
    linarith [hRK z]
  have h3 (i : ℕ) (hi : 1 ≤ i) (z : ℂ) :
      ‖iteratedFDeriv ℝ i (fun t : ℝ => (P + C (t : ℂ) * R).eval z) t‖ *
        Real.exp (potential κ (P + C (t : ℂ) * R) z) ≤ (2 * K) ^ i := by
    have h4 : deriv (fun t : ℝ => (P + C (t : ℂ) * R).eval z) = fun _ => R.eval z := by
      funext t
      simp only [eval_add, eval_mul, eval_C]
      exact (((hasDerivAt_id t).ofReal_comp.mul_const (R.eval z)).const_add (P.eval z)).deriv.trans
        (by simp)
    obtain _ | _ | i := i
    · simp at hi
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', h4, iteratedDeriv_zero,
        zero_add, pow_one]
      exact h2 z
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', h4, iteratedDeriv_const,
        if_neg (by simp), norm_zero, zero_mul]
      positivity
  have h4 (i : ℕ) : ContDiffAt ℝ ∞ (fun t : ℝ => (P + C (t : ℂ) * R).coeff i) t := by
    simp only [coeff_add, coeff_C_mul]
    exact contDiffAt_const.add (ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)
  refine fun z => ⟨h2 z, ?_, ?_⟩
  · have h5 := hA₁ (P := fun t : ℝ => P + C (t : ℂ) * R) (fun t => (monic_add_C_mul hP hR t).1)
      (fun t => (monic_add_C_mul hP hR t).2.trans hm) h4 (fun i hi _ => h3 i hi) z
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at h5
    refine h5.trans ?_
    have h6 := mul_le_mul_of_nonneg_right (le_max_left (2 * |A₁|) (4 * |A₂|)) hK.le
    have h7 := mul_le_mul_of_nonneg_right (le_abs_self A₁) hK.le
    linarith
  · have h5 := hA₂ (P := fun t : ℝ => P + C (t : ℂ) * R) (fun t => (monic_add_C_mul hP hR t).1)
      (fun t => (monic_add_C_mul hP hR t).2.trans hm) h4 (fun i hi _ => h3 i hi) z
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one] at h5
    refine h5.trans ?_
    have h6 := mul_le_mul_of_nonneg_right (le_max_right (2 * |A₁|) (4 * |A₂|)) (sq_nonneg K)
    have h7 := mul_le_mul_of_nonneg_right (le_abs_self A₂) (sq_nonneg K)
    linarith

/-- The derivative of the norm of a section that is bounded by one. -/
private theorem abs_re_add_le {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {p r : ℂ} {δ a K : ℝ} (hδ : 0 < δ)
    (ha : 0 ≤ a) (hK : 0 < K) (h1 : ∀ t : ℝ, ‖(p + t * r) * Real.exp (H t)‖ ≤ 1)
    (h : ∀ t, |t| ≤ δ / K → ‖r‖ * Real.exp (H t) ≤ 2 * K ∧ |deriv H t| ≤ a * K ∧
      |deriv (deriv H) t| ≤ a * K ^ 2) :
    |(conj p * r).re + ‖p‖ ^ 2 * deriv H 0| * Real.exp (2 * H 0) ≤
      (δ⁻¹ + 2 * ((a ^ 2 + 5 * a) + (2 + a) ^ 2) * δ) * K * √(1 - ‖p * Real.exp (H 0)‖ ^ 2) := by
  let A (t : ℝ) : ℂ := (p + t * r) * Real.exp (H t)
  let A₁ (t : ℝ) : ℂ := r * Real.exp (H t) + A t * deriv H t
  let A₂ (t : ℝ) : ℂ :=
    r * Real.exp (H t) * deriv H t + (A₁ t * deriv H t + A t * deriv (deriv H) t)
  have hH' := (contDiff_infty_iff_deriv.1 hH).2
  have d1 (t : ℝ) : HasDerivAt (fun t => ((deriv H t : ℝ) : ℂ)) (deriv (deriv H) t : ℝ) t :=
    (hH'.differentiable (by simp) t).hasDerivAt.ofReal_comp
  have d2 (t : ℝ) : HasDerivAt (fun t => (Real.exp (H t) : ℂ)) (Real.exp (H t) * deriv H t : ℝ) t :=
    (hH.differentiable (by simp) t).hasDerivAt.exp.ofReal_comp
  have d3 (t : ℝ) : HasDerivAt A (A₁ t) t := by
    have h2 : HasDerivAt (fun t : ℝ => p + t * r) r t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const r).const_add p
    refine (h2.mul (d2 t)).congr_deriv ?_
    simp only [A₁, A, ofReal_mul]
    ring
  have d4 (t : ℝ) : HasDerivAt A₁ (A₂ t) t := by
    refine (((d2 t).const_mul r).add ((d3 t).mul (d1 t))).congr_deriv ?_
    simp only [A₂, ofReal_mul]
    ring
  have hM (t : ℝ) (ht : |t| ≤ δ / K) : ‖A₁ t‖ ≤ (2 + a) * K ∧ ‖A₂ t‖ ≤ (a ^ 2 + 5 * a) * K ^ 2 := by
    obtain ⟨b1, b2, b3⟩ := h t ht
    have b4 : ‖A t‖ ≤ 1 := h1 t
    have b5 : ‖r * Real.exp (H t)‖ ≤ 2 * K := by
      rwa [norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp]
    rw [← Real.norm_eq_abs, ← norm_real] at b2 b3
    have b6 : ‖A₁ t‖ ≤ (2 + a) * K := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (A t)]
      have := mul_le_mul b4 b2 (norm_nonneg _) zero_le_one
      linarith
    refine ⟨b6, (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)⟩
    rw [norm_mul (r * _), norm_mul (A₁ t), norm_mul (A t)]
    have c1 := mul_le_mul b5 b2 (norm_nonneg _) (by positivity)
    have c2 := mul_le_mul b6 b2 (norm_nonneg _) (by positivity)
    have c3 := mul_le_mul b4 b3 (norm_nonneg _) zero_le_one
    linarith
  have h2 := abs_deriv_le_sqrt (f := fun t => 1 - ‖A t‖ ^ 2)
    (f' := fun t => -(2 * inner ℝ (A t) (A₁ t)))
    (f'' := fun t => -(2 * (inner ℝ (A t) (A₂ t) + inner ℝ (A₁ t) (A₁ t))))
    (M := 2 * ((a ^ 2 + 5 * a) + (2 + a) ^ 2) * K ^ 2) (div_pos hδ hK)
    (fun t _ => (d3 t).norm_sq.const_sub 1) (fun t _ => (((d3 t).inner ℝ (d4 t)).const_mul 2).neg)
    (fun t => sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (h1 t)))
    (sub_le_self _ (sq_nonneg _)) fun t ht => by
        obtain ⟨b1, b2⟩ := hM t ht
        have b3 : ‖A t‖ ≤ 1 := h1 t
        have b4 := abs_real_inner_le_norm (A t) (A₂ t)
        have b5 := mul_le_mul b3 b2 (norm_nonneg _) zero_le_one
        have b6 := mul_le_mul b1 b1 (norm_nonneg _) (by positivity)
        rw [abs_neg, abs_mul, abs_two, real_inner_self_eq_norm_mul_norm]
        have b7 := abs_add_le (inner ℝ (A t) (A₂ t)) (‖A₁ t‖ * ‖A₁ t‖)
        rw [abs_of_nonneg (mul_self_nonneg ‖A₁ t‖)] at b7
        linarith
  have h3 : A 0 = p * Real.exp (H 0) := by simp [A]
  have h4 : inner ℝ (A 0) (A₁ 0) =
      ((conj p * r).re + ‖p‖ ^ 2 * deriv H 0) * Real.exp (2 * H 0) := by
    have h5 : A₁ 0 = r * Real.exp (H 0) + p * Real.exp (H 0) * deriv H 0 := by simp [A₁, h3]
    rw [Complex.inner, h3, h5, two_mul, Real.exp_add, ← normSq_eq_norm_sq, normSq_apply]
    simp only [map_mul, conj_ofReal, mul_re, mul_im, add_re, add_im, conj_re, conj_im, ofReal_re,
      ofReal_im]
    ring
  beta_reduce at h2
  rw [abs_neg, abs_mul, abs_two, h4, abs_mul, Real.abs_exp, h3] at h2
  refine le_trans ?_ (h2.trans_eq ?_)
  · exact le_mul_of_one_le_left (by positivity) one_le_two
  · rw [inv_div]
    field_simp

/-- **The derivatives of the potential are bounded**, and the norm of the vortex changes little
where it is close to one. The constant depends on the degree only. -/
theorem exists_abs_lineDerivPotential_le (hκ : 0 < κ) (m : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {P R : ℂ[X]} {K : ℝ}, P.Monic → P.natDegree = m → R.degree < P.degree → 0 < K →
      (∀ z, ‖R.eval z‖ * Real.exp (potential κ P z) ≤ K) → ∀ z,
        |lineDerivPotential κ P R z| ≤ A * K ∧
        |(conj (P.eval z) * R.eval z).re + ‖P.eval z‖ ^ 2 * lineDerivPotential κ P R z| *
          Real.exp (2 * potential κ P z) ≤
            A * K * √(1 - ‖P.eval z * Real.exp (potential κ P z)‖ ^ 2) := by
  obtain ⟨δ, a, hδ, ha, h⟩ := exists_abs_deriv_potential_le hκ m
  refine ⟨a + (δ⁻¹ + 2 * ((a ^ 2 + 5 * a) + (2 + a) ^ 2) * δ), by positivity,
    fun {P R K} hP hm hR hK hRK z => ?_⟩
  have hs := contDiff_potential_line hκ hP hR
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun t : ℝ => potential κ (P + C (t : ℂ) * R) z := ⟨_, rfl⟩
  have hH1 : ContDiff ℝ ∞ H := by
    have h1 := hs.comp (contDiff_prodMk_left (𝕜 := ℝ) (n := ∞) (E := ℝ) z)
    rw [hH]
    exact h1
  have h0 : H 0 = potential κ P z := by simp [hH]
  have hv : lineDerivPotential κ P R z = deriv H 0 := by rw [lineDerivPotential, hH]
  have h1 (t : ℝ) (ht : |t| ≤ δ / K) := h hP hm hR hK hRK t ht z
  have h2 (t : ℝ) : ‖(P.eval z + t * R.eval z) * Real.exp (H t)‖ ≤ 1 := by
    have h3 := (potential_spec hκ (monic_add_C_mul hP hR t).1).2.norm_le_one z
    rw [hH]
    simpa using h3
  have h3 := abs_re_add_le hH1 hδ ha hK h2 fun t ht => by
    rw [hH]
    exact h1 t ht
  rw [h0, ← hv] at h3
  have h4 : 0 ≤ δ⁻¹ + 2 * ((a ^ 2 + 5 * a) + (2 + a) ^ 2) * δ := by positivity
  constructor
  · exact (h1 0 (by rw [abs_zero]; positivity)).2.1.trans
      (mul_le_mul_of_nonneg_right (by linarith) hK.le)
  · exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hK.le)
      (Real.sqrt_nonneg _))

end SeibergWitten.PlaneVortex
