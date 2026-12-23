/-
The phase of parallel transport along closed paths of unit vectors.
-/
import Canon.Lemmas.SeibergWitten.ConjugatingPath
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionLog

/-!
# The phase of parallel transport

Parallel transport along a path of unit vectors does not depend on the time in which the path is
run through. Along a closed path it is a phase. If the path depends on a point of a star-shaped
set, then so does the phase, and it has a smooth angle.

## Main results

* `SeibergWitten.turnAlong_comp`: **another time** on the path.
* `SeibergWitten.turnAlong_mul_imQ`: closed paths.
* `SeibergWitten.exists_angle_of_commute`: **a smooth angle** of the phase.
-/

open Quaternion Set
open scoped ContDiff Matrix Quaternion
open private exists_turn turnRate solution from Canon.Lemmas.SeibergWitten.ConjugatingPath

noncomputable section

namespace SeibergWitten

/-- Solutions of a linear equation are unique. -/
private theorem eq_of_hasDerivAt_mul {a u u' : ℝ → ℍ[ℝ]} (ha : Continuous a) (h0 : u 0 = u' 0)
    (h : ∀ t, HasDerivAt u (a t * u t) t) (h' : ∀ t, HasDerivAt u' (a t * u' t) t) (t : ℝ) :
    u t = u' t := by
  have h1 : Continuous fun t => -star (a t) := (starQuaternionCLM.continuous.comp ha).neg
  obtain ⟨z, hz0, hz⟩ := LinearEquationLine.exists_solution h1
  have h2 {v : ℝ → ℍ[ℝ]} (hv : ∀ s, HasDerivAt v (a s * v s) s) : star (z t) * v t = v 0 := by
    have h3 (s : ℝ) : HasDerivAt (fun s => star (z s) * v s) 0 s := by
      refine ((starQuaternionCLM.hasFDerivAt.comp_hasDerivAt s
        (hz s)).fun_mul (hv s)).congr_deriv ?_
      change star (-star (a s) * z s) * v s + star (z s) * (a s * v s) = 0
      rw [star_mul, star_neg, star_star]
      noncomm_ring
    have h4 := is_const_of_deriv_eq_zero (fun s => (h3 s).differentiableAt) (fun s => (h3 s).deriv)
      t 0
    simpa [hz0] using h4
  obtain ⟨v, hv0, hv⟩ := LinearEquationLine.exists_solution ha
  have h3 : star (z t) ≠ 0 := left_ne_zero_of_mul ((h2 hv).trans hv0 ▸ one_ne_zero)
  exact mul_left_cancel₀ h3 ((h2 h).trans (h0.trans (h2 h').symm))

variable {n : ℝ → Fin 3 → ℝ} (hn : ContDiff ℝ ∞ n)
include hn

private theorem continuous_turnRate : Continuous (turnRate n) := by
  have h1 : ContDiff ℝ ∞ fun s => imQ (n s) := imQCLM.contDiff.comp hn
  exact ((h1.continuous_deriv (by simp)).mul h1.continuous).const_smul (-(1 / 2 : ℝ))

/-- **Parallel transport** does not depend on the time on the path. -/
theorem turnAlong_comp {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ψ 0 = 0) (t : ℝ) :
    turnAlong (fun s => n (ψ s)) t = turnAlong n (ψ t) := by
  have h1 : ContDiff ℝ ∞ fun s => n (ψ s) := hn.comp hψ
  obtain ⟨h2, h3⟩ := solution hn
  obtain ⟨h4, h5⟩ := solution h1
  have hd (s : ℝ) : HasDerivAt ψ (deriv ψ s) s := (hψ.differentiable (by simp) s).hasDerivAt
  have h6 (s : ℝ) : turnRate (fun s => n (ψ s)) s = deriv ψ s • turnRate n (ψ s) := by
    have h7 : HasDerivAt (fun s => imQ (n (ψ s)))
        (deriv ψ s • deriv (fun s => imQ (n s)) (ψ s)) s :=
      ((imQCLM.contDiff.comp hn).differentiable (by simp) (ψ s)).hasDerivAt.scomp s (hd s)
    simp only [turnRate, h7.deriv, smul_mul_assoc, smul_comm (deriv ψ s)]
  refine congrArg star (eq_of_hasDerivAt_mul (continuous_turnRate h1)
    (u' := fun t => (exists_turn n).choose (ψ t)) (h4.trans (h2.symm.trans (by rw [h0]))) h5
      (fun s => ((h3 (ψ s)).scomp s (hd s)).congr_deriv ?_) t)
  rw [h6, smul_mul_assoc]

/-- **Along a closed path** parallel transport commutes with the unit vector at the ends. -/
theorem turnAlong_mul_imQ (h1 : ∀ t, n t ⬝ᵥ n t = 1) {t : ℝ} (ht : n t = n 0) :
    turnAlong n t * imQ (n 0) = imQ (n 0) * turnAlong n t := by
  have h2 := imQ_eq_turnAlong hn h1 t
  have h3 : turnAlong n t * star (turnAlong n t) = 1 := by
    rw [Quaternion.self_mul_star, normSq_turnAlong hn h1, coe_one]
  rw [ht] at h2
  conv_lhs => rw [h2, ← mul_assoc, ← mul_assoc, h3, one_mul]

omit hn

/-- **A smooth angle** of unit quaternions which commute with a unit vector `m`. -/
theorem exists_angle_of_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : IsOpen U) {a : E} (ha : StarConvex ℝ a U) (hne : U.Nonempty) {q : E → ℍ[ℝ]}
    (hq : ContDiffOn ℝ ∞ q U) (hq1 : ∀ p ∈ U, normSq (q p) = 1) {m : Fin 3 → ℝ} (hm : m ⬝ᵥ m = 1)
    (hqm : ∀ p ∈ U, q p * imQ m = imQ m * q p) : ∃ θ : E → ℝ, ContDiffOn ℝ ∞ θ U ∧
      ∀ p ∈ U, q p = Real.cos (θ p) + Real.sin (θ p) * imQ m := by
  let g (p : E) : ℂ := ⟨(q p).re, -(q p * imQ m).re⟩
  have hm' : m 0 * m 0 + m 1 * m 1 + m 2 * m 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hm
  have h1 (p : E) (hp : p ∈ U) : q p = (g p).re + (g p).im * imQ m := by
    have h3 := congrArg (·.imI) (hqm p hp)
    have h4 := congrArg (·.imJ) (hqm p hp)
    have h5 := congrArg (·.imK) (hqm p hp)
    simp only [imI_mul, imJ_mul, imK_mul, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h3 h4 h5
    ext <;> simp [g, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · linear_combination -(q p).imI * hm' + m 1 / 2 * h5 - m 2 / 2 * h4
    · linear_combination -(q p).imJ * hm' - m 0 / 2 * h5 + m 2 / 2 * h3
    · linear_combination -(q p).imK * hm' + m 0 / 2 * h4 - m 1 / 2 * h3
  have h2 (p : E) (hp : p ∈ U) : ‖g p‖ = 1 := by
    have h3 := hq1 p hp
    rw [h1 p hp, normSq_def'] at h3
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h3
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    linear_combination h3 - (g p).im ^ 2 * hm'
  let R : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ _ _ _)
  have hg : ContDiffOn ℝ ∞ g U := Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
    ((R.contDiff.comp_contDiffOn hq).prodMk
      (R.contDiff.comp_contDiffOn (hq.mul contDiffOn_const)).neg)
  obtain ⟨L, hL, h3⟩ := VortexSurface.exists_log_of_starConvex hU ha hne hg fun p hp h => by
    simpa [h] using h2 p hp
  refine ⟨fun p => (L p).im, Complex.imCLM.contDiff.comp_contDiffOn hL, fun p hp => ?_⟩
  have h4 : Real.exp (L p).re = 1 := by rw [← Complex.norm_exp, h3 p hp, h2 p hp]
  rw [h1 p hp, ← h3 p hp, Complex.exp_re, Complex.exp_im, h4, one_mul, one_mul]

end SeibergWitten
