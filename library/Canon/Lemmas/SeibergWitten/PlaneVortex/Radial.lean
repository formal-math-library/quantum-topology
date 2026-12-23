/-
The radially symmetric vortices on the plane.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Basic
import Canon.Lemmas.SeibergWitten.SolidTorus.VortexRegularity
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Radial vortices on the plane

For every degree `k` there is a vortex `z ^ k exp g` with a smooth radial function `g`. It comes
from the radial vortex with constant metric factor: `g z = v (|z|²) / 2`. Its energy is finite
because the flux `σ v' σ` decreases and stays above `-(k + 1)`.

## Main results

* `SeibergWitten.PlaneVortex.exists_isVortex_radial`: the radial vortex of degree `k`.
-/

open Complex MeasureTheory StableMappingClass.Moduli Set Filter Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.SolidTorus

/-- The flux of a radial vortex of degree `k` decreases. -/
theorem IsRadialVortex.antitoneOn_flux {q v w : ℝ → ℝ} {k : ℕ} (h : IsRadialVortex q k v w)
    (hq : ∀ σ, 0 ≤ σ → 0 ≤ q σ) (hle : ∀ σ, 0 ≤ σ → σ ^ k * Real.exp (v σ) ≤ 1) :
    AntitoneOn w (Ioi 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun σ hσ => (h.hasDerivAt_flux σ hσ).continuousAt.continuousWithinAt)
    (fun σ hσ => (h.hasDerivAt_flux σ (interior_subset hσ)).hasDerivWithinAt) fun σ hσ =>
      have hσ : 0 ≤ σ := (interior_subset (s := Ioi (0 : ℝ)) hσ).le
      mul_nonpos_of_nonneg_of_nonpos (hq σ hσ) (sub_nonpos.2 (hle σ hσ))

/-- The flux of a radial vortex of degree `k` stays above `-(k + 1)`. -/
theorem IsRadialVortex.neg_le_flux {q v w : ℝ → ℝ} {k : ℕ} (h : IsRadialVortex q k v w)
    (hq : ∀ σ, 0 ≤ σ → 0 ≤ q σ) (hle : ∀ σ, 0 ≤ σ → σ ^ k * Real.exp (v σ) ≤ 1) {σ : ℝ}
    (hσ : 0 < σ) : -(k + 1) ≤ w σ := by
  by_contra! hlt
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => t * (t ^ k * Real.exp (v t)))
      (t ^ k * Real.exp (v t) * (k + 1 + w t)) t := fun t ht => by
    refine ((hasDerivAt_id t).mul
      ((hasDerivAt_pow k t).mul (h.hasDerivAt t ht).exp)).congr_deriv ?_
    rcases k with - | k
    · simp only [id, Pi.mul_apply, pow_zero, Nat.cast_zero]
      field_simp
      ring
    · simp only [id, Pi.mul_apply, Nat.add_sub_cancel]
      field_simp
      ring
  have hanti : AntitoneOn (fun t => t * (t ^ k * Real.exp (v t))) (Ici σ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici σ)
      (fun t ht => (hd t (hσ.trans_le ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (hσ.trans_le (interior_subset ht))).hasDerivWithinAt) fun t ht => by
        have ht : σ ≤ t := interior_subset (s := Ici σ) ht
        have h0 : 0 < t := hσ.trans_le ht
        have := h.antitoneOn_flux hq hle hσ h0 ht
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have ht : Tendsto (fun t => t * (t ^ k * Real.exp (v t))) atTop atTop :=
    tendsto_id.atTop_mul_pos one_pos h.tendsto_one
  obtain ⟨t, hst, hlt⟩ := ((eventually_ge_atTop σ).and
    (ht.eventually_gt_atTop (σ * (σ ^ k * Real.exp (v σ))))).exists
  exact hlt.not_ge (hanti self_mem_Ici hst hst)

end SeibergWitten.SolidTorus

namespace SeibergWitten.PlaneVortex

/-- The Wirtinger derivatives of a function of `|z|²`. -/
theorem wirtinger_comp_norm_sq {f : ℝ → ℝ} {f' : ℝ} {z : ℂ}
    (hf : HasDerivWithinAt f f' (Ici 0) (‖z‖ ^ 2)) :
    DifferentiableAt ℝ (fun w : ℂ => (f (‖w‖ ^ 2) : ℂ)) z ∧
      wirtinger (fun w : ℂ => (f (‖w‖ ^ 2) : ℂ)) z = f' * conj z ∧
      wirtingerBar (fun w : ℂ => (f (‖w‖ ^ 2) : ℂ)) z = f' * z := by
  have h := ofRealCLM.hasFDerivAt.comp z (hf.comp_hasFDerivAt z
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt (Eventually.of_forall fun w => sq_nonneg ‖w‖))
  refine ⟨h.differentiableAt, eq_wirtinger_of_fderiv_apply fun v => ?_⟩
  refine (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h.fderiv).trans ?_
  apply Complex.ext <;> simp <;> ring

/-- The function `P exp g` is holomorphic for its connection. -/
theorem dbar_realConnection {g : ℂ → ℝ} {P : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    (hP : DifferentiableAt ℂ P z) :
    dbar (realConnection g) (fun w => P w * Real.exp (g w)) z = 0 := by
  have hg' : DifferentiableAt ℝ (fun w => (g w : ℂ)) z := ofRealCLM.differentiableAt.comp z hg
  have he := wirtinger_of_differentiableAt (f := exp) (z := g z)
    differentiable_exp.differentiableAt
  have h := (wirtinger_comp (f := exp) (g := fun w => (g w : ℂ)) (z := z)
    ((differentiable_exp (𝕜 := ℂ)).differentiableAt.restrictScalars ℝ) hg').2
  rw [he.1, he.2, zero_mul, add_zero, Complex.deriv_exp] at h
  have h' : wirtingerBar (fun w => (Real.exp (g w) : ℂ)) z =
      exp (g z) * wirtingerBar (fun w => (g w : ℂ)) z := by
    simpa only [ofReal_exp] using! h
  have hd : DifferentiableAt ℝ (fun w => (Real.exp (g w) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z hg.exp
  rw [dbar, (wirtinger_mul (hP.restrictScalars ℝ) hd).2, (wirtinger_of_differentiableAt hP).2, h',
    realConnection, ofReal_exp]
  linear_combination 2 * P z * exp (g z) * wirtingerBar (fun w => (g w : ℂ)) z * I_mul_I

/-- **Radial vortices of every degree.** -/
theorem exists_isVortex_radial {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ (∀ z w, ‖z‖ = ‖w‖ → g z = g w) ∧
      IsVortex κ (realConnection g) fun z => z ^ k * Real.exp (g z) := by
  obtain ⟨v, u, hv, hu, h, hle, hvu, huq⟩ := SolidTorus.exists_smooth_radialVortex
    (q := fun _ => κ / 2) contDiff_const (fun _ _ => by positivity) (L := κ / 2) (fun _ _ => le_rfl)
    (by simpa [mul_div_assoc] using tendsto_id.atTop_mul_const (half_pos hκ)) k
  have hn : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  have hg : ContDiff ℝ ∞ fun z : ℂ => v (‖z‖ ^ 2) / 2 :=
    (hv.comp_contDiff hn fun z => sq_nonneg ‖z‖).div_const 2
  have hw (z : ℂ) := wirtinger_comp_norm_sq ((hvu _ (sq_nonneg ‖z‖)).div_const 2)
  have hq : realConnection (fun z => v (‖z‖ ^ 2) / 2) = fun z => -I * (u (‖z‖ ^ 2) * z) := by
    funext z
    rw [realConnection, (hw z).2.2]
    push_cast
    ring
  have hα (z : ℂ) : ‖z ^ k * Real.exp (v (‖z‖ ^ 2) / 2)‖ ^ 2 =
      (‖z‖ ^ 2) ^ k * Real.exp (v (‖z‖ ^ 2)) := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, Real.abs_exp, mul_pow, ← Real.exp_nat_mul,
      ← pow_mul, ← pow_mul, mul_comm k 2]
    push_cast
    rw [mul_div_cancel₀ _ two_ne_zero]
  refine ⟨fun z => v (‖z‖ ^ 2) / 2, hg, fun z w hzw => by simp only [hzw], ?_, ?_, fun z => ?_,
    fun z => ?_, fun z => ?_, ?_⟩
  · rw [hq]
    exact contDiff_const.mul ((ofRealCLM.contDiff.comp
      (hu.comp_contDiff hn fun z => sq_nonneg ‖z‖)).mul contDiff_id)
  · exact (contDiff_id.pow k).mul (ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hg))
  · exact dbar_realConnection (hg.differentiable (by simp) z) (differentiableAt_pow k)
  · have hu' := wirtinger_comp_norm_sq
      ((hu.differentiableOn (by simp)) _ (sq_nonneg ‖z‖)).hasDerivWithinAt
    have hc : 2 * (wirtinger (fun z => -I * (u (‖z‖ ^ 2) * z)) z).im =
        -(2 * (u (‖z‖ ^ 2) + ‖z‖ ^ 2 * derivWithin u (Ici 0) (‖z‖ ^ 2))) := by
      rw [(wirtinger_const_mul _ (hu'.1.fun_mul differentiableAt_fun_id)).1,
        (wirtinger_mul hu'.1 differentiableAt_fun_id).1, hu'.2.1,
        (wirtinger_of_differentiableAt differentiableAt_fun_id).1, deriv_id'', mul_assoc _ (conj z),
        ← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
      simp [-ofReal_pow]
      ring
    rw [hq, hc, huq _ (sq_nonneg _), hα]
    ring
  · refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    rw [hα]
    exact hle _ (sq_nonneg _)
  · simp only [hα]
    rw [integrable_fun_norm_addHaar volume
      (f := fun r => 1 - (r ^ 2) ^ k * Real.exp (v (r ^ 2))), finrank_real_complex]
    have hκ' : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ κ / 2 := fun _ _ => (half_pos hκ).le
    have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r => r ^ 2 * u (r ^ 2))
        (-κ * (r ^ (2 - 1) • (1 - (r ^ 2) ^ k * Real.exp (v (r ^ 2))))) r := fun r hr => by
      refine (HasDerivAt.comp r (h := fun r => r ^ 2) (h.hasDerivAt_flux (r ^ 2) (pow_pos hr 2))
        (hasDerivAt_pow 2 r)).congr_deriv ?_
      simp
      ring
    have hm : ∀ r : ℝ, 0 < max r 1 ^ 2 := fun r => by positivity
    have ht := tendsto_atTop_ciInf (f := fun r : ℝ => max r 1 ^ 2 * u (max r 1 ^ 2))
      (fun r s hrs => h.antitoneOn_flux hκ' hle (hm r) (hm s) (by gcongr))
      ⟨-(k + 1), forall_mem_range.2 fun r => h.neg_le_flux hκ' hle (hm r)⟩
    have hi := integrableOn_Ioi_deriv_of_nonpos (a := 0) ?_ hd (fun r hr => ?_)
      (ht.congr' ((eventually_ge_atTop 1).mono fun r hr => by simp only [max_eq_left hr]))
    · exact (Integrable.const_mul hi (-κ)⁻¹).congr
        (Eventually.of_forall fun r => inv_mul_cancel_left₀ (neg_ne_zero.2 hκ.ne') _)
    · exact ((continuous_pow 2).mul (hu.continuousOn.comp_continuous (continuous_pow 2)
        fun r => sq_nonneg r)).continuousWithinAt
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ.le)
        (mul_nonneg (pow_nonneg (le_of_lt hr) _) (sub_nonneg.2 (hle _ (sq_nonneg r))))

end SeibergWitten.PlaneVortex
