import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.Torus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A cut-off equation of a round torus

A function on space less the axis which is a positive constant off a tube, vanishes exactly on a
torus in the tube, regularly, and is negative exactly inside it.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.DehnLemma

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {ρ ε : ℝ}

/-- The equation of the torus, made constant outside the tube of `√2` times the thickness. -/
def tubeCut (ρ ε : ℝ) (p : E3) : ℝ :=
  expNegInvGlue 1 - expNegInvGlue (1 - torusEq ρ ε p / ε ^ 2)

theorem strictMonoOn_expNegInvGlue : StrictMonoOn expNegInvGlue (Ici 0) := by
  intro a (ha : (0 : ℝ) ≤ a) b _ hab
  have hb : 0 < b := ha.trans_lt hab
  rcases ha.eq_or_lt with rfl | ha
  · simpa using expNegInvGlue.pos_of_pos hb
  · simp only [expNegInvGlue, not_le.2 ha, not_le.2 hb, if_false]
    exact Real.exp_lt_exp.2 (neg_lt_neg (inv_strictAnti₀ ha hab))

theorem tubeCut_nonneg_iff (hε : 0 < ε) {p : E3} : 0 ≤ tubeCut ρ ε p ↔ 0 ≤ torusEq ρ ε p := by
  have hs : (0 ≤ torusEq ρ ε p) ↔ 1 - torusEq ρ ε p / ε ^ 2 ≤ 1 := by
    rw [sub_le_self_iff, le_div_iff₀ (by positivity), zero_mul]
  rw [tubeCut, sub_nonneg, hs]
  refine ⟨fun h ↦ ?_, fun h ↦ expNegInvGlue.monotone h⟩
  by_contra! h1
  exact h.not_gt (strictMonoOn_expNegInvGlue (by simp) (zero_le_one.trans h1.le) h1)

theorem tubeCut_eq_zero_iff (hε : 0 < ε) {p : E3} : tubeCut ρ ε p = 0 ↔ torusEq ρ ε p = 0 := by
  rw [tubeCut, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_cases h1 : 1 - torusEq ρ ε p / ε ^ 2 ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos h1] at h
    exact absurd h (expNegInvGlue.pos_of_pos one_pos).ne'
  · have := strictMonoOn_expNegInvGlue.injOn (by simp) (not_le.1 h1).le h
    rw [eq_comm, sub_eq_self, div_eq_zero_iff] at this
    exact this.resolve_right (by positivity)

theorem tubeCut_of_le (hε : 0 < ε) {p : E3} (h : ε ^ 2 ≤ torusEq ρ ε p) :
    tubeCut ρ ε p = expNegInvGlue 1 := by
  have h1 : 1 - torusEq ρ ε p / ε ^ 2 ≤ 0 := by
    rwa [sub_nonpos, le_div_iff₀ (by positivity), one_mul]
  rw [tubeCut, expNegInvGlue.zero_of_nonpos h1, sub_zero]

theorem contDiffAt_tubeCut {p : E3} (hp : 0 < axisDist p) :
    ContDiffAt ℝ ∞ (tubeCut ρ ε) p := by
  have hne : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := (Real.sqrt_pos.1 hp).ne'
  have hi : ∀ i, ContDiffAt ℝ ∞ (fun q : E3 ↦ q i) p := fun i ↦
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt
  have ha : ContDiffAt ℝ ∞ axisDist p := by
    unfold axisDist
    exact (((hi 0).pow 2).add ((hi 1).pow 2)).sqrt hne
  refine contDiffAt_const.sub (expNegInvGlue.contDiff.contDiffAt.comp p ?_)
  unfold torusEq
  exact contDiffAt_const.sub ((((ha.sub contDiffAt_const).pow 2).add ((hi 2).pow 2)).sub
    contDiffAt_const |>.div_const _)

/-- The cut-off equation is regular on its zero set. -/
theorem fderiv_tubeCut_ne_zero (hε : 0 < ε) (hερ : ε < ρ) {p : E3} (hp : torusEq ρ ε p = 0) :
    fderiv ℝ (tubeCut ρ ε) p ≠ 0 := by
  intro h
  have hs := axisDist_pos hε hερ hp
  set s := axisDist p with hs'
  -- the radial segment of the cross-section
  let d : E3 := !₂[(s - ρ) * p 0 / s, (s - ρ) * p 1 / s, p 2]
  have hline : HasDerivAt (fun t : ℝ ↦ tubeCut ρ ε (p + t • d)) 0 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ p + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
    have hc := ((contDiffAt_tubeCut (ρ := ρ) (ε := ε) hs).differentiableAt (by simp)).hasFDerivAt
    rw [h] at hc
    exact (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc hd (by simp)).congr_deriv (by simp)
  have heq : (fun t : ℝ ↦ tubeCut ρ ε (p + t • d)) =ᶠ[𝓝 0]
      fun t ↦ Real.exp (-1) - Real.exp (-(1 - ((1 + t) ^ 2 - 1))⁻¹) := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ s + t * (s - ρ) ∧ 0 < 1 - ((1 + t) ^ 2 - 1) := by
      refine ((continuousAt_const.eventually_lt (by fun_prop : ContinuousAt
        (fun t : ℝ ↦ s + t * (s - ρ)) 0) (by simpa using hs)).mono fun _ ↦ le_of_lt).and ?_
      exact continuousAt_const.eventually_lt (by fun_prop : ContinuousAt
        (fun t : ℝ ↦ 1 - ((1 + t) ^ 2 - 1)) 0) (by norm_num)
    filter_upwards [h1] with t ⟨ht, ht'⟩
    have hsq : s ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hax : axisDist (p + t • d) = s + t * (s - ρ) := by
      rw [axisDist, ← Real.sqrt_sq ht]
      congr 1
      simp [d]
      field_simp
      linear_combination (-(s + t * (s - ρ)) ^ 2) * hsq
    have hq : torusEq ρ ε (p + t • d) / ε ^ 2 = (1 + t) ^ 2 - 1 := by
      rw [torusEq, hax]
      unfold torusEq at hp
      rw [← hs'] at hp
      simp [d]
      field_simp
      linear_combination (1 + t) ^ 2 * hp
    simp only [tubeCut, hq, expNegInvGlue, not_le.2 ht', if_false, not_le.2 one_pos, inv_one]
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-1) - Real.exp (-(1 - ((1 + t) ^ 2 - 1))⁻¹))
      (2 * Real.exp (-1)) 0 := by
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - ((1 + t) ^ 2 - 1)) (-2) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).sub_const 1).const_sub 1
    exact (((h2.fun_inv (by norm_num)).neg.exp.const_sub (Real.exp (-1))).congr_deriv
      (by norm_num [mul_comm]))
  have := (hline.congr_of_eventuallyEq heq.symm).unique hexp
  linarith [Real.exp_pos (-1)]

end Canon.DehnLemma
