/-
Smooth paths of rotations and unit quaternions.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RotorLift
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.FrameRotation.Quaternion
import Mathlib.Analysis.Convex.Contractible

/-!
# Paths of rotations

Every positive orthonormal frame of three-space is the image of the standard one under conjugation
by a unit quaternion, unique up to the sign.  So smooth paths of such frames come from smooth paths
of unit quaternions.  The quaternion of a closed path may change its sign; then another turn of the
last two vectors makes it closed.

## Main results

* `SeibergWitten.exists_unit_of_orthonormal`: smooth paths of frames.
* `SeibergWitten.exists_unit_of_periodic`: closed paths of frames.
-/

open Filter Matrix FurtherProofs.KuperbergFramed Set Topology
open scoped ContDiff Quaternion

namespace SeibergWitten

/-- **Smooth paths of positive orthonormal frames** come from smooth paths of unit quaternions. -/
theorem exists_unit_of_orthonormal {f : Fin 3 → ℝ → Fin 3 → ℝ} (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (h0 : ∀ t, f 0 t ⬝ᵥ f 0 t = 1) (h1 : ∀ t, f 1 t ⬝ᵥ f 1 t = 1) (h01 : ∀ t, f 0 t ⬝ᵥ f 1 t = 0)
    (h2 : ∀ t, f 2 t = f 0 t ⨯₃ f 1 t) :
    ∃ g : ℝ → ℍ[ℝ], ContDiff ℝ ∞ g ∧ (∀ t, ‖g t‖ = 1) ∧
      ∀ k t, imVec (g t * imQ (Pi.single k 1) * star (g t)) = f k t := by
  have hnorm {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) : ‖WithLp.toLp 2 a‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [dotProduct, sq] using ha
  let R (t : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ∑ k, (EuclideanSpace.proj k).smulRight (WithLp.toLp 2 (f k t))
  have hRk (k : Fin 3) (t : ℝ) : R t (EuclideanSpace.single k 1) = WithLp.toLp 2 (f k t) := by
    simp [R]
  have hR : Continuous R := by
    refine continuous_clm_apply.2 fun v => ?_
    have h3 (k : Fin 3) : Continuous fun t => WithLp.toLp 2 (f k t) :=
      (PiLp.continuous_toLp 2 _).comp (hf k).continuous
    simp only [R, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
    fun_prop
  have hR1 (t : ℝ) : ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ R t = rotor q := by
    obtain ⟨q, hq, hq0, hq1, hq2⟩ := exists_rotor_of_mul_eq (u := WithLp.toLp 2 (f 0 t))
      (v := WithLp.toLp 2 (f 1 t)) (w := WithLp.toLp 2 (f 2 t)) (hnorm (h0 t)) (hnorm (h1 t))
      (by simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h01 t) (by
        change imQ (f 0 t) * imQ (f 1 t) = imQ (f 2 t)
        refine ext_re_imVec ?_ ?_
        · rw [re_mul_imVec, imVec_imQ, imVec_imQ, h01]
          simp [imQ]
        · rw [imVec_mul, imVec_imQ, imVec_imQ, imVec_imQ, h2]
          simp [imQ])
    refine ⟨q, hq, ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun k => ?_)⟩
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    refine (hRk k t).trans ?_
    fin_cases k
    exacts [hq0.symm, hq1.symm, hq2.symm]
  obtain ⟨g, hg, hgR⟩ := exists_lift_rotor hR hR1
  have hg1 (t : ℝ) : ‖g t‖ = 1 := mem_sphere_zero_iff_norm.1 (normSq_eq_one_iff.1 (hgR t).1)
  have hgs (t : ℝ) : star (g t) * g t = 1 := by
    rw [Quaternion.star_mul_self, (hgR t).1]
    rfl
  have hgf (k : Fin 3) (t : ℝ) : g t * imQ (Pi.single k 1) * star (g t) = imQ (f k t) := by
    have h3 := imag_rotor (g t) (EuclideanSpace.single k 1)
    rw [← (hgR t).2, hRk] at h3
    exact h3.symm
  refine ⟨g, contDiff_iff_contDiffAt.2 fun t₀ => ?_, hg1, fun k t => by rw [hgf, imVec_imQ]⟩
  let S (t : ℝ) : ℍ[ℝ] := g t₀ - ∑ k, imQ (f k t) * g t₀ * imQ (Pi.single k 1)
  have hS (t : ℝ) : S t = (4 * (star (g t) * g t₀).re) • g t := by
    have h3 : g t₀ = g t * (star (g t) * g t₀) := by
      rw [← mul_assoc, Quaternion.self_mul_star, (hgR t).1]
      exact (one_mul _).symm
    have h4 (q : ℍ[ℝ]) : q - ∑ k, imQ (Pi.single k 1) * q * imQ (Pi.single k 1) =
        ((4 * q.re : ℝ) : ℍ[ℝ]) := by
      ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      ring
    calc S t = g t * (star (g t) * g t₀) -
          ∑ k, g t * (imQ (Pi.single k 1) * (star (g t) * g t₀) * imQ (Pi.single k 1)) := by
            simp only [S, ← hgf, mul_assoc, ← h3]
      _ = _ := by
        rw [← Finset.mul_sum, ← mul_sub, h4, Quaternion.mul_coe_eq_smul]
  have hSc : ContDiff ℝ ∞ S := by
    have h3 (k : Fin 3) : ContDiff ℝ ∞ fun t => imQ (f k t) := imQCLM.contDiff.comp (hf k)
    fun_prop
  have h3 : ∀ᶠ t in 𝓝 t₀, 0 < (star (g t) * g t₀).re := by
    have h4 := Quaternion.continuous_re.comp (hg.star.mul (continuous_const (y := g t₀)))
    exact h4.continuousAt.eventually_const_lt (by simp [hgs])
  have h4 : S t₀ ≠ 0 := by
    rw [hS, hgs]
    exact smul_ne_zero (by simp) (norm_ne_zero_iff.1 ((hg1 t₀).trans_ne one_ne_zero))
  refine (((contDiffAt_norm ℝ h4).comp t₀ hSc.contDiffAt).inv (norm_ne_zero_iff.2 h4)).smul
    hSc.contDiffAt |>.congr_of_eventuallyEq ?_
  filter_upwards [h3] with t ht
  have h5 : 0 < 4 * (star (g t) * g t₀).re := by positivity
  simp only [Function.comp_apply, Pi.smul_apply', Pi.inv_apply, hS, norm_smul, hg1, mul_one,
    Real.norm_eq_abs, abs_of_pos h5, smul_smul]
  rw [inv_mul_cancel₀ h5.ne', one_smul]

/-- The quaternion `cos a + i sin a` turns the last two vectors by the angle `2 a`. -/
private theorem turn_eq {a : ℝ} {E : ℍ[ℝ]} (h0 : E.re = Real.cos a) (h1 : E.imI = Real.sin a)
    (h2 : E.imJ = 0) (h3 : E.imK = 0) (q : ℍ[ℝ]) :
    let r (k : Fin 3) (p : ℍ[ℝ]) : Fin 3 → ℝ := imVec (p * imQ (Pi.single k 1) * star p)
    r 0 (q * E) = r 0 q ∧ r 1 (q * E) = Real.cos (2 * a) • r 1 q + Real.sin (2 * a) • r 2 q ∧
      r 2 (q * E) = Real.cos (2 * a) • r 2 q - Real.sin (2 * a) • r 1 q := by
  intro r
  have h4 := Real.sin_sq_add_cos_sq a
  have h5 (x : ℍ[ℝ]) : q * E * x * star (q * E) = q * (E * x * star E) * star q := by
    simp only [star_mul, mul_assoc]
  have e0 : E * imQ (Pi.single 0 1) * star E = imQ (Pi.single 0 1) := by
    ext <;> simp [h0, h1, h2, h3, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    all_goals first | ring1 | linear_combination h4
  have e1 : E * imQ (Pi.single 1 1) * star E =
      Real.cos (2 * a) • imQ (Pi.single 1 1) + Real.sin (2 * a) • imQ (Pi.single 2 1) := by
    rw [Real.cos_two_mul', Real.sin_two_mul]
    ext <;> simp [h0, h1, h2, h3, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    all_goals ring
  have e2 : E * imQ (Pi.single 2 1) * star E =
      Real.cos (2 * a) • imQ (Pi.single 2 1) - Real.sin (2 * a) • imQ (Pi.single 1 1) := by
    rw [Real.cos_two_mul', Real.sin_two_mul]
    ext <;> simp [h0, h1, h2, h3, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    all_goals ring
  simp only [r, h5, e0, e1, e2, sub_eq_add_neg, ← neg_smul, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, imVec_add, imVec_smul, and_self]

/-- **Closed paths of positive orthonormal frames** come from closed paths of unit quaternions,
after the last two vectors have been turned `n` times about the first one. -/
theorem exists_unit_of_periodic {T : ℝ} (hT : T ≠ 0) {f : Fin 3 → ℝ → Fin 3 → ℝ}
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) (h0 : ∀ t, f 0 t ⬝ᵥ f 0 t = 1) (h1 : ∀ t, f 1 t ⬝ᵥ f 1 t = 1)
    (h01 : ∀ t, f 0 t ⬝ᵥ f 1 t = 0) (h2 : ∀ t, f 2 t = f 0 t ⨯₃ f 1 t)
    (hp : ∀ k t, f k (t + T) = f k t) :
    ∃ (g : ℝ → ℍ[ℝ]) (n : ℤ), ContDiff ℝ ∞ g ∧ (∀ t, ‖g t‖ = 1) ∧ (∀ t, g (t + T) = g t) ∧
      ∀ t, let a := 2 * Real.pi * n * t / T
        imVec (g t * imQ (Pi.single 0 1) * star (g t)) = f 0 t ∧
        imVec (g t * imQ (Pi.single 1 1) * star (g t)) = Real.cos a • f 1 t + Real.sin a • f 2 t ∧
        imVec (g t * imQ (Pi.single 2 1) * star (g t)) =
          Real.cos a • f 2 t - Real.sin a • f 1 t := by
  obtain ⟨g, hg, hg1, hgf⟩ := exists_unit_of_orthonormal hf h0 h1 h01 h2
  have h3 (t : ℝ) : g (t + T) = g t ∨ g (t + T) = -g t := by
    refine eq_or_eq_neg_of_rotor_eq (normSq_eq_one_iff.2 (mem_sphere_zero_iff_norm.2 (hg1 _)))
      (normSq_eq_one_iff.2 (mem_sphere_zero_iff_norm.2 (hg1 _))) (ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun k => ?_))
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact congrArg (WithLp.toLp 2) ((hgf k (t + T)).trans ((hp k t).trans (hgf k t).symm))
  have hc : Continuous fun t => g (t + T) := hg.continuous.comp (continuous_add_const T)
  have h4 : {t | g (t + T) = g t} = {t | g (t + T) = -g t}ᶜ := by
    ext t
    refine ⟨fun h5 h6 => ?_, (h3 t).resolve_right⟩
    have h7 : (2 : ℝ) • g t = 0 := by
      rw [two_smul, ← eq_neg_iff_add_eq_zero]
      exact h5.symm.trans h6
    exact norm_ne_zero_iff.1 ((hg1 t).trans_ne one_ne_zero)
      ((smul_eq_zero.1 h7).resolve_left two_ne_zero)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ t, g (t + T) = Real.cos (n * Real.pi) • g t := by
    obtain h5 | h5 := isClopen_iff.1 ⟨isClosed_eq hc hg.continuous,
      h4 ▸ (isClosed_eq hc hg.continuous.neg).isOpen_compl⟩
    · exact ⟨1, fun t => by simpa using (h3 t).resolve_left fun h6 => h5.le h6⟩
    · exact ⟨0, fun t => by simpa using h5.ge (mem_univ t)⟩
  let E (t : ℝ) : ℍ[ℝ] :=
    Real.cos (n * Real.pi * t / T) • 1 + Real.sin (n * Real.pi * t / T) • imQ (Pi.single 0 1)
  have hE (t : ℝ) : E (t + T) = Real.cos (n * Real.pi) • E t := by
    have h5 : n * Real.pi * (t + T) / T = n * Real.pi * t / T + n * Real.pi := by field_simp
    simp only [E, h5, Real.cos_add, Real.sin_add, Real.sin_int_mul_pi, mul_zero, sub_zero, add_zero,
      smul_add, smul_smul, mul_comm (Real.cos (n * Real.pi))]
  refine ⟨fun t => g t * E t, n, hg.mul (by fun_prop), fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have h5 : Quaternion.normSq (E t) = 1 := by
      simp [E, Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [norm_mul, hg1, one_mul, ← mem_sphere_zero_iff_norm, ← normSq_eq_one_iff, h5]
  · beta_reduce
    rw [hn, hE, smul_mul_smul_comm, ← sq, Real.cos_sq', Real.sin_int_mul_pi, sq, mul_zero, sub_zero,
      one_smul]
  · have h5 := turn_eq (a := n * Real.pi * t / T) (E := E t) (by simp [E, imQ_re])
      (by simp [E, imQ_imI]) (by simp [E, imQ_imJ]) (by simp [E, imQ_imK]) (g t)
    simp only [hgf] at h5
    rwa [show 2 * (n * Real.pi * t / T) = 2 * Real.pi * n * t / T by ring] at h5

end SeibergWitten
