/-
The vortices of degree one in the radial gauge.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Uniqueness
import Canon.Lemmas.SeibergWitten.VortexLine.Profile

/-!
# The radial vortex in the radial gauge

A vortex of energy less than `4π` with a zero at the origin is the radial vortex of degree one after
a change of gauge. If the radial components of the connections vanish, then the change is constant.

## Main results

* `SeibergWitten.VortexLine.re_conj_mul_realConnection`: radial vortices are in this gauge.
* `SeibergWitten.VortexLine.IsProfile.exists_eq`: uniqueness.
-/

open Complex MeasureTheory SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

/-- The derivatives of a real function along the radius and the angle. -/
private theorem conj_mul_wirtingerBar {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    conj z * (2 * wirtingerBar (fun w => (f w : ℂ)) z) =
      fderiv ℝ f z z + I * fderiv ℝ f z (I * z) := by
  have h1 (v : ℂ) : fderiv ℝ (fun w => (f w : ℂ)) z v = fderiv ℝ f z v := by
    have h2 := ofRealCLM.hasFDerivAt.comp z (hf.differentiable (by simp) z).hasFDerivAt
    exact congrArg (· v) h2.fderiv
  have h2 (v : ℂ) : fderiv ℝ f z v = v.re * fderiv ℝ f z 1 + v.im * fderiv ℝ f z I := by
    conv_lhs => rw [← re_add_im v, ← mul_one (v.re : ℂ), ← real_smul, ← real_smul, map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [wirtingerBar, h1, h1, h2 z, h2 (I * z)]
  apply Complex.ext <;> simp <;> ring

/-- **The radial component** of the connection vanishes for a vortex with a zero at the origin only.
-/
theorem re_conj_mul_realConnection {κ : ℝ} (hκ : 0 < κ) {k : ℕ} {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => z ^ k * Real.exp (g z)) (z : ℂ) :
    (conj z * realConnection g z).re = 0 := by
  -- the vortex is radial
  have hr {w : ℂ} (hw : ‖w‖ = ‖z‖) : g w = g z := by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [norm_eq_zero.1 (hw.trans norm_zero)]
    obtain ⟨g', hg', hr, h'⟩ := exists_isVortex_radial hκ k
    have he {g : ℂ → ℝ} (w : ℂ) : w ^ k * (Real.exp (g w) : ℂ) =
        (Polynomial.X ^ k : Polynomial ℂ).eval w * exp (g w) := by simp
    obtain ⟨f, -, hf, -⟩ := h.exists_gauge hκ h' (pow_ne_zero k Polynomial.X_ne_zero)
      (ofRealCLM.contDiff.comp hg) (ofRealCLM.contDiff.comp hg') he he
    have h1 {v : ℂ} (hv : v ≠ 0) : g v = g' v := by
      have h2 := congrArg norm (hf v)
      rw [norm_mul (exp _), mul_comm I, norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
        norm_real, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le] at h2
      exact (Real.exp_injective (mul_left_cancel₀ (norm_ne_zero_iff.2 (pow_ne_zero k hv)) h2)).symm
    rw [h1 hz, h1 (norm_ne_zero_iff.1 (hw ▸ norm_ne_zero_iff.2 hz)), hr w z hw]
  have h1 : fderiv ℝ g z (I * z) = 0 := by
    have h2 : HasDerivAt (fun t : ℝ => exp (I * t) * z) (I * z) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul I).cexp).mul_const z
    have h3 : HasDerivAt (fun t : ℝ => g (exp (I * t) * z)) (fderiv ℝ g z (I * z)) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 (hg.differentiable (by simp) z).hasFDerivAt h2 (by simp)
    refine h3.unique ((hasDerivAt_const (0 : ℝ) (g z)).congr_of_eventuallyEq (.of_forall fun t =>
      hr ?_))
    rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul]
  have h2 := conj_mul_wirtingerBar hg z
  rw [h1, ofReal_zero, mul_zero, add_zero] at h2
  have h3 : conj z * realConnection g z = -(I * fderiv ℝ g z z) := by
    rw [← h2, realConnection]
    ring
  simp [h3]

/-- A vortex of small energy with a zero at the origin is the radial one, in the radial gauge. -/
theorem IsProfile.exists_eq {κ : ℝ} (hκ : 0 < κ) {q α : ℂ → ℂ} {g : ℂ → ℝ} (hg : IsProfile κ g)
    (h : PlaneVortex.IsVortex κ q α) (hradial : ∀ z, (conj z * q z).re = 0) (h0 : α 0 = 0)
    (hE : ∫ z, κ * (1 - ‖α z‖ ^ 2) < 4 * Real.pi) :
    q = PlaneVortex.realConnection g ∧ ∃ θ : ℝ, ∀ z, α z = exp (I * θ) * profileSection g z := by
  obtain ⟨P, u, hP, hu, hα, hI⟩ := h.exists_eq_mul_exp hκ
  obtain rfl : P = Polynomial.X := by
    have h1 : P.coeff 0 = 0 := by simpa [P.coeff_zero_eq_eval_zero, h0] using hα 0
    have h2 : P.natDegree < 2 := by
      have h3 : (P.natDegree : ℝ) < 2 := by
        rw [hI] at hE
        nlinarith [Real.pi_pos]
      exact_mod_cast h3
    have h3 : P.natDegree ≠ 0 := fun h3 => by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h3, h1, map_zero] at hP
      exact Polynomial.not_monic_zero hP
    rw [hP.eq_X_add_C (by omega), h1, map_zero, add_zero]
  obtain ⟨f, hf, hfα, hfq⟩ := hg.isVortex.exists_gauge hκ h Polynomial.X_ne_zero
    (ofRealCLM.contDiff.comp hg.contDiff) hu (fun z => by simp [profileSection]) hα
  -- the change of gauge is constant along rays
  have h1 (z : ℂ) : fderiv ℝ f z z = 0 := by
    have h2 := hradial z
    rw [hfq, mul_add, add_re, re_conj_mul_realConnection hκ hg.contDiff
      (profileSection_eq_pow g ▸ hg.isVortex), zero_add, conj_mul_wirtingerBar hf] at h2
    simpa using h2
  have h2 (z : ℂ) : f z = f 0 := by
    have h3 (t : ℝ) : HasDerivAt (fun t : ℝ => f (t * z)) (fderiv ℝ f (t * z) z) t :=
      (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (by simpa using (hasDerivAt_id t).ofReal_comp.mul_const z)
    obtain ⟨t, ht, h4⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
      (fun t _ => (h3 t).continuousAt.continuousWithinAt) fun t _ => h3 t
    have h5 := h1 (t * z)
    rw [← real_smul, map_smul, smul_eq_mul, real_smul] at h5
    rw [(mul_eq_zero.1 h5).resolve_left ht.1.ne'] at h4
    simpa [eq_comm, sub_eq_zero] using h4
  refine ⟨funext fun z => ?_, f 0, fun z => by rw [hfα, h2]⟩
  rw [hfq, funext h2]
  simp [wirtingerBar]

end SeibergWitten.VortexLine
