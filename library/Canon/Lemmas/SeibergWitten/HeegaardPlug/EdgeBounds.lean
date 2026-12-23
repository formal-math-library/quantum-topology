/-
Bounds for curves that lead to a handle.
-/
import Canon.Lemmas.Analysis.DerivBound.At
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Bounds for curves

A moving curve has one form in a front of the length `μ`, and another form behind it. We bound it
in both cases, together with its change in the time `s`.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsCurveBound`: the bounds at a point.

## Main results

* `SeibergWitten.HeegaardPlug.isCurveBound_front`, `SeibergWitten.HeegaardPlug.isCurveBound_strip`:
  the bounds that do not depend on `μ`.
* `SeibergWitten.HeegaardPlug.exists_derivBoundAt_front`,
  `SeibergWitten.HeegaardPlug.exists_derivBoundAt_strip`: bounds for derivatives of all orders.
-/

open Complex Filter Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {κ σ d : ℝ}

/-- A function of the first variable. -/
private theorem hasFDerivAt_comp_fst {θ : ℝ → ℂ} (hθ : ContDiff ℝ ∞ θ) (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => θ p.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv θ p.1)) p := by
  have h1 := (hθ.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt
  exact (h1.comp p hasFDerivAt_fst).congr_fderiv (by ext <;> simp)

/-- The derivatives of a curve near the edge. -/
private theorem front_eq {ξ R : ℝ × ℝ → ℂ} {θ : ℝ → ℂ} {μ s t : ℝ} (hμ : 0 < μ)
    (hξ : ξ =ᶠ[𝓝 (s, t)] fun p => θ p.1 + μ * R (p.1, p.2 / μ)) (hθ : ContDiff ℝ ∞ θ)
    (hR : ContDiffAt ℝ ∞ R (s, t / μ)) :
    (fun x => fderiv ℝ ξ x (1, 0)) =ᶠ[𝓝 (s, t)]
      (fun p => deriv θ p.1 + μ * fderiv ℝ R (p.1, p.2 / μ) (1, 0)) ∧
    fderiv ℝ ξ (s, t) (0, 1) = fderiv ℝ R (s, t / μ) (0, 1) := by
  have h1 (p : ℝ × ℝ) (hp : DifferentiableAt ℝ R (p.1, p.2 / μ)) (v : ℝ × ℝ) :
      fderiv ℝ (fun p => θ p.1 + μ * R (p.1, p.2 / μ)) p v =
        v.1 • deriv θ p.1 + μ * fderiv ℝ R (p.1, p.2 / μ) (v.1, v.2 / μ) := by
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => (p.1, p.2 / μ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (μ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      refine hasFDerivAt_fst.prodMk ?_
      simpa [div_eq_inv_mul] using (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul μ⁻¹
    have h3 := (hasFDerivAt_comp_fst hθ p).add ((hp.hasFDerivAt.comp p h2).const_mul (μ : ℂ))
    refine (DFunLike.congr_fun h3.fderiv v).trans ?_
    simp [div_eq_inv_mul]
  have h4 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), DifferentiableAt ℝ R (p.1, p.2 / μ) := by
    have h5 : ∀ᶠ q in 𝓝 (s, t / μ), DifferentiableAt ℝ R q :=
      ((hR.of_le (m := 1) (by simp)).eventually (by simp)).mono fun q hq =>
        hq.differentiableAt (by simp)
    have h6 : ContinuousAt (fun p : ℝ × ℝ => (p.1, p.2 / μ)) (s, t) := by fun_prop
    exact h6.eventually h5
  refine ⟨?_, ?_⟩
  · filter_upwards [h4, hξ.fderiv (𝕜 := ℝ)] with p hp h5
    rw [h5, h1 p hp]
    simp
  · rw [hξ.fderiv_eq, h1 _ h4.self_of_nhds, zero_smul, zero_add]
    have h5 : ((0 : ℝ), 1 / μ) = μ⁻¹ • ((0 : ℝ), (1 : ℝ)) := by simp
    have h6 : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
    rw [h5, map_smul, real_smul, ofReal_inv, mul_inv_cancel_left₀ h6]

/-- The derivatives of a sum of two products. -/
private theorem strip_eq {ξ : ℝ × ℝ → ℂ} {a b c e : ℝ → ℂ} {s t : ℝ}
    (hξ : ξ =ᶠ[𝓝 (s, t)] fun p => a p.2 * b p.1 + c p.2 * e p.1) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (he : ContDiff ℝ ∞ e) :
    (fun x => fderiv ℝ ξ x (1, 0)) =ᶠ[𝓝 (s, t)]
      (fun p => a p.2 * deriv b p.1 + c p.2 * deriv e p.1) ∧
    fderiv ℝ ξ (s, t) (0, 1) = deriv a t * b s + deriv c t * e s := by
  have h0 {a b : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (p : ℝ × ℝ) :
      HasFDerivAt (fun p : ℝ × ℝ => a p.2 * b p.1)
        (a p.2 • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv b p.1) +
          b p.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv a p.2)) p := by
    have h1 := (ha.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_snd
    refine (h1.mul (hasFDerivAt_comp_fst hb p)).congr_fderiv ?_
    ext <;> simp
  have h1 (p v : ℝ × ℝ) : fderiv ℝ (fun p => a p.2 * b p.1 + c p.2 * e p.1) p v =
      v.1 * (a p.2 * deriv b p.1 + c p.2 * deriv e p.1) +
        v.2 * (deriv a p.2 * b p.1 + deriv c p.2 * e p.1) := by
    refine (DFunLike.congr_fun ((h0 ha hb p).add (h0 hc he p)).fderiv v).trans ?_
    simp
    ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hξ.fderiv (𝕜 := ℝ)] with p h5
    rw [h5, h1 p]
    simp
  · rw [hξ.fderiv_eq, h1]
    simp

/-- The bounds for a curve at a point, with the number `K`. -/
def IsCurveBound (K κ μ d D : ℝ) (h : ℝ → ℝ) (ξ : ℝ × ℝ → ℂ) (s t : ℝ) : Prop :=
  let ξ' x := fderiv ℝ ξ x (1, 0)
  |(ξ (s, t)).im| + |(ξ' (s, t)).im| ≤ K * μ * h t ∧
    ‖ξ' (s, t)‖ + ‖fderiv ℝ ξ' (s, t) (1, 0)‖ ≤ K * Real.exp (-κ * |s|) ∧
    ‖fderiv ℝ ξ (s, t) (0, 1)‖ + ‖fderiv ℝ ξ' (s, t) (0, 1)‖ ≤
      if t ≤ D - μ * d then K else K / μ

/-- The bounds with a larger number. -/
theorem IsCurveBound.mono {K K' μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ} {s t : ℝ}
    (H : IsCurveBound K κ μ d D h ξ s t) (hK : K ≤ K') (hμ : 0 < μ) (hh : 0 ≤ h t) :
    IsCurveBound K' κ μ d D h ξ s t := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨h1.trans (by gcongr), h2.trans (by gcongr), h3.trans ?_⟩
  split_ifs
  · exact hK
  · gcongr

/-- The bounds near the edge. -/
theorem isCurveBound_front {ξ R : ℝ × ℝ → ℂ} {θ h : ℝ → ℝ} {B C : ℕ → ℝ} {μ s t D k : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hκ : 0 ≤ κ)
    (hξ : ξ =ᶠ[𝓝 (s, t)] fun p => θ p.1 + μ * R (p.1, p.2 / μ)) (hθ : ContDiff ℝ ∞ θ)
    (hR : DerivBoundAt B (Real.exp (-κ * |s|)) R (s, t / μ))
    (h1 : |deriv θ s| ≤ C 1 * Real.exp (-κ * |s|))
    (h2 : |deriv (deriv θ) s| ≤ C 2 * Real.exp (-κ * |s|)) (hk : 0 < k) (hh : k ≤ h t)
    (ht : t ≤ D - μ * d) :
    IsCurveBound ((|B 0| + |B 1|) / k + (|C 1| + |C 2| + 2 * |B 1| + 2 * |B 2|)) κ μ d D h ξ
      s t := by
  have hw : Real.exp (-κ * |s|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])
  have hw0 := Real.exp_pos (-κ * |s|)
  set w := Real.exp (-κ * |s|)
  have hθ' : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.1 hθ).2
  have hd {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (s : ℝ) : deriv (fun s => (θ s : ℂ)) s = deriv θ s :=
    (hθ.differentiable (by simp) s).hasDerivAt.ofReal_comp.deriv
  have hv : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp
  have hv' : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp
  have hR' := hR.fderiv_apply hv
  obtain ⟨h3, h4⟩ := front_eq (θ := fun s => (θ s : ℂ)) hμ hξ (ofRealCLM.contDiff.comp hθ)
    hR.contDiffAt
  simp only [hd hθ] at h3
  obtain ⟨h5, h6⟩ := front_eq (θ := fun s => ((deriv θ s : ℝ) : ℂ)) hμ h3
    (ofRealCLM.contDiff.comp hθ') hR'.contDiffAt
  have b0 : ‖R (s, t / μ)‖ ≤ |B 0| * w := by
    have := hR.norm_le 0
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hw0.le)
  have b1 {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) : ‖fderiv ℝ R (s, t / μ) v‖ ≤ |B 1| * w :=
    (hR.norm_fderiv_le hv).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hw0.le)
  have b2 {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) :
      ‖fderiv ℝ (fun y => fderiv ℝ R y (1, 0)) (s, t / μ) v‖ ≤ |B 2| * w :=
    (hR'.norm_fderiv_le hv).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hw0.le)
  have c1 : |deriv θ s| ≤ |C 1| * w := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hw0.le)
  have c2 : |deriv (deriv θ) s| ≤ |C 2| * w :=
    h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hw0.le)
  have hle {a : ℝ} (ha : 0 ≤ a) : a * w ≤ a := mul_le_of_le_one_right ha hw
  have hμle {a : ℝ} (ha : 0 ≤ a) : μ * a ≤ a := mul_le_of_le_one_left ha hμ1
  have e1 := hξ.eq_of_nhds
  have e2 := h3.eq_of_nhds
  have e3 := h5.eq_of_nhds
  have hK : 0 ≤ (|B 0| + |B 1|) / k := by positivity
  have i1 := (abs_im_le_norm _).trans (b0.trans (hle (abs_nonneg (B 0))))
  have i2 := (abs_im_le_norm _).trans ((b1 hv).trans (hle (abs_nonneg (B 1))))
  have hC : 0 ≤ |C 1| + |C 2| + 2 * |B 1| + 2 * |B 2| := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [e1, e2, add_im, ofReal_im, zero_add, im_ofReal_mul, abs_mul, abs_of_pos hμ]
    have h7 : (|B 0| + |B 1|) ≤ (|B 0| + |B 1|) / k * h t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    have h8 : 0 ≤ (|C 1| + |C 2| + 2 * |B 1| + 2 * |B 2|) * h t := mul_nonneg hC (hk.le.trans hh)
    calc μ * |(R (s, t / μ)).im| + μ * |(fderiv ℝ R (s, t / μ) (1, 0)).im|
        ≤ μ * (|B 0| + |B 1|) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (add_le_add i1 i2) hμ.le
      _ ≤ μ * (((|B 0| + |B 1|) / k + (|C 1| + |C 2| + 2 * |B 1| + 2 * |B 2|)) * h t) :=
          mul_le_mul_of_nonneg_left (by linarith) hμ.le
      _ = _ := by ring
  · simp only [e2, e3]
    have h7 := norm_add_le ((deriv θ s : ℝ) : ℂ) (μ * fderiv ℝ R (s, t / μ) (1, 0))
    have h8 := norm_add_le (deriv (fun s => ((deriv θ s : ℝ) : ℂ)) s)
      (μ * fderiv ℝ (fun y => fderiv ℝ R y (1, 0)) (s, t / μ) (1, 0))
    rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg hμ.le, Real.norm_eq_abs] at h7
    rw [hd hθ', norm_mul, norm_real, norm_real, Real.norm_of_nonneg hμ.le, Real.norm_eq_abs] at h8
    have h9 := hμle (norm_nonneg (fderiv ℝ R (s, t / μ) (1, 0)))
    have h10 := hμle (norm_nonneg (fderiv ℝ (fun y => fderiv ℝ R y (1, 0)) (s, t / μ) (1, 0)))
    have h11 : 0 ≤ ((|B 0| + |B 1|) / k + (|B 1| + |B 2|)) * w := by positivity
    rw [hd hθ']
    have := b1 hv
    have := b2 hv
    linarith
  · rw [if_pos ht, h4, h6]
    have := (b1 hv').trans (hle (abs_nonneg _))
    have := (b2 hv').trans (hle (abs_nonneg _))
    have := abs_nonneg (C 1)
    have := abs_nonneg (C 2)
    have := abs_nonneg (B 1)
    have := abs_nonneg (B 2)
    linarith

/-- The bounds behind the front. -/
theorem isCurveBound_strip {ξ : ℝ × ℝ → ℂ} {C : ℕ → ℝ} {θ c G h : ℝ → ℝ}
    {μ s t D K k : ℝ} (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (hκ : 0 ≤ κ) (hσ : |σ| = 1) (hK : 0 ≤ K)
    (hξ : ξ =ᶠ[𝓝 (s, t)] fun p => c p.2 * θ p.1 + G p.2 * (σ * I * deriv θ p.1))
    (hθ : ContDiff ℝ ∞ θ) (hc : ContDiff ℝ ∞ c) (hG : ContDiff ℝ ∞ G) (h0 : |θ s| ≤ C 0)
    (h1 : |deriv θ s| ≤ C 1 * Real.exp (-κ * |s|))
    (h2 : |deriv (deriv θ) s| ≤ C 2 * Real.exp (-κ * |s|))
    (h3 : |deriv (deriv (deriv θ)) s| ≤ C 3 * Real.exp (-κ * |s|)) (hc1 : |c t| ≤ 1)
    (hc' : |deriv c t| ≤ if t ≤ D - μ * d then 0 else k / μ) (hG0 : |G t| ≤ K * μ * h t)
    (hG1 : |deriv G t| ≤ h t) (hk : h t ≤ k) :
    IsCurveBound ((K + 1) * (k + 1) * (|C 0| + 2 * |C 1| + 2 * |C 2| + |C 3|)) κ μ d D h ξ s t := by
  have hw : Real.exp (-κ * |s|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])
  have hw0 := Real.exp_pos (-κ * |s|)
  set w := Real.exp (-κ * |s|)
  have hθ' : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.1 hθ).2
  have hθ'' : ContDiff ℝ ∞ (deriv (deriv θ)) := (contDiff_infty_iff_deriv.1 hθ').2
  have hd {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (s : ℝ) : deriv (fun s => (θ s : ℂ)) s = deriv θ s :=
    (hθ.differentiable (by simp) s).hasDerivAt.ofReal_comp.deriv
  have hd' {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (s : ℝ) :
      deriv (fun s => (σ * I * θ s : ℂ)) s = σ * I * deriv θ s :=
    ((hθ.differentiable (by simp) s).hasDerivAt.ofReal_comp.const_mul (σ * I : ℂ)).deriv
  have hof {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ fun s => (θ s : ℂ) :=
    ofRealCLM.contDiff.comp hθ
  obtain ⟨h4, h5⟩ := strip_eq (a := fun t => (c t : ℂ)) (b := fun s => (θ s : ℂ))
    (c := fun t => (G t : ℂ)) (e := fun s => (σ * I * (deriv θ s : ℝ) : ℂ)) hξ (hof hc) (hof hθ)
    (hof hG) (contDiff_const.mul (hof hθ'))
  simp only [hd hθ, hd' hθ'] at h4
  obtain ⟨h6, h7⟩ := strip_eq (a := fun t => (c t : ℂ)) (b := fun s => ((deriv θ s : ℝ) : ℂ))
    (c := fun t => (G t : ℂ)) (e := fun s => (σ * I * (deriv (deriv θ) s : ℝ) : ℂ)) h4 (hof hc)
    (hof hθ') (hof hG) (contDiff_const.mul (hof hθ''))
  have e1 := hξ.eq_of_nhds
  have e2 := h4.eq_of_nhds
  have e3 := h6.eq_of_nhds
  have hh : 0 ≤ h t := (abs_nonneg _).trans hG1
  have hk0 : 0 ≤ k := hh.trans hk
  have hn {a : ℝ} : ‖(σ * I * a : ℂ)‖ = |a| := by simp [hσ]
  have c0 := h0.trans (le_abs_self _)
  have c1 := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hw0.le)
  have c2 := h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hw0.le)
  have c3 := h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hw0.le)
  have p0 := abs_nonneg (C 0)
  have p1 := abs_nonneg (C 1)
  have p2 := abs_nonneg (C 2)
  have p3 := abs_nonneg (C 3)
  have hle {a : ℝ} (ha : 0 ≤ a) : a * w ≤ a := mul_le_of_le_one_right ha hw
  have hGk : |G t| ≤ K * k := by
    refine hG0.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    exact (mul_le_of_le_one_left hh hμ1).trans hk
  set M := (K + 1) * (k + 1) with hM
  have hM' : M = K * k + K + k + 1 := by ring
  have m0 : 0 ≤ K * k := mul_nonneg hK hk0
  have m1 : 1 ≤ M := by linarith
  have m2 : K ≤ M := by linarith
  have m3 : k ≤ M := by linarith
  have m4 : K * k ≤ M := by linarith
  have him (a : ℝ) {b : ℝ} {z : ℂ} (hz : z = c t * a + G t * (σ * I * b)) :
      |z.im| = |G t| * |b| := by
    rw [hz, ← abs_mul]
    have : (c t * a + G t * (σ * I * b) : ℂ).im = σ * (G t * b) := by
      simp
      ring
    rw [this, abs_mul, hσ, one_mul]
  have hnorm {a b x y : ℝ} {z : ℂ} (hz : z = x * a + y * (σ * I * b)) :
      ‖z‖ ≤ |x| * |a| + |y| * |b| := by
    rw [hz]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, hn, norm_real, norm_real, norm_real]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [him _ e1, him _ e2, ← mul_add]
    have h8 : |deriv θ s| + |deriv (deriv θ) s| ≤ |C 0| + 2 * |C 1| + 2 * |C 2| + |C 3| := by
      have := hle p1
      have := hle p2
      linarith
    calc |G t| * (|deriv θ s| + |deriv (deriv θ) s|)
        ≤ (K * μ * h t) * (|C 0| + 2 * |C 1| + 2 * |C 2| + |C 3|) :=
          mul_le_mul hG0 h8 (by positivity) (by positivity)
      _ ≤ (M * μ * h t) * (|C 0| + 2 * |C 1| + 2 * |C 2| + |C 3|) := by gcongr
      _ = _ := by ring
  · rw [hd hθ', hd' hθ''] at e3
    refine (add_le_add (hnorm e2) (hnorm e3)).trans ?_
    have h8 : |c t| * |deriv θ s| ≤ M * (|C 1| * w) :=
      mul_le_mul (hc1.trans m1) c1 (abs_nonneg _) (by linarith)
    have h9 : |c t| * |deriv (deriv θ) s| ≤ M * (|C 2| * w) :=
      mul_le_mul (hc1.trans m1) c2 (abs_nonneg _) (by linarith)
    have h10 : |G t| * |deriv (deriv θ) s| ≤ M * (|C 2| * w) :=
      mul_le_mul (hGk.trans m4) c2 (abs_nonneg _) (by linarith)
    have h11 : |G t| * |deriv (deriv (deriv θ)) s| ≤ M * (|C 3| * w) :=
      mul_le_mul (hGk.trans m4) c3 (abs_nonneg _) (by linarith)
    have h12 : 0 ≤ M * ((|C 0| + |C 1|) * w) := by positivity
    linarith
  · have hG2 := hG1.trans hk
    rw [hd hc, hd hG] at h5 h7
    refine (add_le_add (hnorm h5) (hnorm h7)).trans ?_
    have h8 : |deriv G t| * |deriv θ s| ≤ M * |C 1| :=
      mul_le_mul (hG2.trans m3) (c1.trans (hle p1)) (abs_nonneg _) (by linarith)
    have h9 : |deriv G t| * |deriv (deriv θ) s| ≤ M * |C 2| :=
      mul_le_mul (hG2.trans m3) (c2.trans (hle p2)) (abs_nonneg _) (by linarith)
    have h10 : 0 ≤ M * (|C 0| + |C 1| + |C 2| + |C 3|) := by positivity
    split_ifs at hc' ⊢ with ht
    · rw [abs_nonpos_iff.1 hc', abs_zero, zero_mul, zero_mul]
      linarith
    · have h11 : |deriv c t| * |θ s| ≤ M / μ * |C 0| :=
        mul_le_mul (hc'.trans (by gcongr)) c0 (abs_nonneg _) (by positivity)
      have h12 : |deriv c t| * |deriv θ s| ≤ M / μ * |C 1| :=
        mul_le_mul (hc'.trans (by gcongr)) (c1.trans (hle p1)) (abs_nonneg _) (by positivity)
      have h13 {a : ℝ} (ha : 0 ≤ a) : M * a ≤ M / μ * a :=
        mul_le_mul_of_nonneg_right
          ((le_div_iff₀ hμ).2 (mul_le_of_le_one_right (by linarith) hμ1)) ha
      have h14 := h13 p1
      have h15 := h13 p2
      have h16 : 0 ≤ M / μ * (|C 2| + |C 3|) := by positivity
      calc _ ≤ M / μ * |C 0| + M * |C 1| + (M / μ * |C 1| + M * |C 2|) := by linarith
        _ ≤ M / μ * (|C 0| + 2 * |C 1| + 2 * |C 2| + |C 3|) := by linarith
        _ = _ := by ring

/-- The curve near the edge has bounded derivatives. -/
theorem exists_derivBoundAt_front (B C : ℕ → ℝ) {μ : ℝ} (hμ : 0 < μ) : ∃ B' : ℕ → ℝ,
    ∀ {ξ R : ℝ × ℝ → ℂ} {θ : ℝ → ℝ} {w s t : ℝ}, 0 ≤ w →
      ξ =ᶠ[𝓝 (s, t)] (fun p => θ p.1 + μ * R (p.1, p.2 / μ)) → ContDiff ℝ ∞ θ →
      DerivBoundAt B w R (s, t / μ) →
      DerivBoundAt C w (fun p : ℝ × ℝ => ((deriv θ p.1 : ℝ) : ℂ)) (s, t) →
        ContDiffAt ℝ ∞ ξ (s, t) ∧ DerivBoundAt B' w (fun x => fderiv ℝ ξ x (1, 0)) (s, t) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (μ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hLp (p : ℝ × ℝ) : L p = (p.1, p.2 / μ) := by
    ext
    · simp [L]
    · simp [L, div_eq_inv_mul]
  obtain ⟨B', hB'⟩ := DerivBoundAt.exists_comp (E := ℝ × ℝ) (F := ℝ × ℝ) (G := ℂ)
    (fun k => B (k + 1)) fun _ => ‖L‖
  refine ⟨C + fun k => ‖ContinuousLinearMap.mul ℝ ℂ μ‖ * B' k,
    fun {ξ R θ w s t} hw hξ hθ hR hθ' => ?_⟩
  have hR' : ContDiffAt ℝ ∞ R (L (s, t)) := by
    rw [hLp]
    exact hR.contDiffAt
  refine ⟨?_, ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ hξ
    simp only [← hLp]
    exact ((ofRealCLM.contDiff.comp (hθ.comp contDiff_fst)).contDiffAt).add
      (contDiffAt_const.mul (hR'.comp (s, t) L.contDiff.contDiffAt))
  · have h1 : DerivBoundAt B' w (fun p => fderiv ℝ R (L p) (1, 0)) (s, t) := by
      refine hB' (Φ := fun p => fderiv ℝ R p (1, 0)) ?_ L.contDiff.contDiffAt ?_ hw
      · rw [hLp]
        exact hR.fderiv_apply (by simp)
      · rw [show fderiv ℝ L = fun _ => L from funext fun p => L.fderiv]
        exact .const le_rfl _
    have h2 := (front_eq (θ := fun s => (θ s : ℂ)) hμ hξ (ofRealCLM.contDiff.comp hθ)
      hR.contDiffAt).1
    refine (hθ'.add (h1.clm (.mul ℝ ℂ μ))).congr_eventuallyEq
      (h2.trans (Eventually.of_forall fun p => ?_))
    simp only [hLp, ContinuousLinearMap.mul_apply']
    rw [(hθ.differentiable (by simp) p.1).hasDerivAt.ofReal_comp.deriv]

/-- The curve behind the front has bounded derivatives. -/
theorem exists_derivBoundAt_strip (C : ℕ → ℝ) {c G : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hG : ContDiff ℝ ∞ G) (a b : ℝ) : ∃ B' : ℕ → ℝ,
    ∀ {ξ : ℝ × ℝ → ℂ} {θ : ℝ → ℝ} {w s t : ℝ}, t ∈ Icc a b →
      ξ =ᶠ[𝓝 (s, t)] (fun p => c p.2 * θ p.1 + G p.2 * (σ * I * deriv θ p.1)) → ContDiff ℝ ∞ θ →
      DerivBoundAt C w (fun p : ℝ × ℝ => ((deriv θ p.1 : ℝ) : ℂ)) (s, t) →
        ContDiffAt ℝ ∞ ξ (s, t) ∧ DerivBoundAt B' w (fun x => fderiv ℝ ξ x (1, 0)) (s, t) := by
  have hof {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ fun s => (θ s : ℂ) :=
    ofRealCLM.contDiff.comp hθ
  have hab : IsCompact (Icc a b) := isCompact_Icc
  obtain ⟨B₁, hB₁⟩ := DerivBoundAt.exists_comp_snd (E := ℝ) (hof hc) hab
  obtain ⟨B₂, hB₂⟩ := DerivBoundAt.exists_comp_snd (E := ℝ) (hof hG) hab
  obtain ⟨B₃, hB₃⟩ := DerivBoundAt.exists_bilinear (E := ℝ × ℝ) (.mul ℝ ℂ) B₁ C
  obtain ⟨B₄, hB₄⟩ := DerivBoundAt.exists_bilinear (E := ℝ × ℝ) (.mul ℝ ℂ) B₂ fun k =>
    ‖ContinuousLinearMap.mul ℝ ℂ (σ * I)‖ * C (k + 1)
  refine ⟨B₃ + B₄, fun {ξ θ w s t} ht hξ hθ hθ' => ?_⟩
  have hd {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (s : ℝ) : deriv (fun s => (θ s : ℂ)) s = deriv θ s :=
    (hθ.differentiable (by simp) s).hasDerivAt.ofReal_comp.deriv
  have h1 : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.1 hθ).2
  refine ⟨?_, ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ hξ
    exact (((hof hc).comp contDiff_snd).mul ((hof hθ).comp contDiff_fst)).contDiffAt.add
      (((hof hG).comp contDiff_snd).mul
        (contDiff_const.mul ((hof h1).comp contDiff_fst))).contDiffAt
  · have h2 := (strip_eq (a := fun t => (c t : ℂ)) (b := fun s => (θ s : ℂ))
      (c := fun t => (G t : ℂ)) (e := fun s => (σ * I * (deriv θ s : ℝ) : ℂ)) hξ (hof hc) (hof hθ)
      (hof hG) (contDiff_const.mul (hof h1))).1
    have h3 := hθ'.fderiv_apply (v := ((1 : ℝ), (0 : ℝ))) (by simp)
    have h4 := hB₃ (hB₁ s t ht) hθ'
    have h5 := hB₄ (hB₂ s t ht) (h3.clm (.mul ℝ ℂ (σ * I)))
    rw [one_mul] at h4 h5
    refine (h4.add h5).congr_eventuallyEq (h2.trans (Eventually.of_forall fun p => ?_))
    simp only [ContinuousLinearMap.mul_apply']
    rw [hd hθ, ((hasFDerivAt_comp_fst (hof h1) p).fderiv),
      ((h1.differentiable (by simp) p.1).hasDerivAt.ofReal_comp.const_mul (σ * I : ℂ)).deriv, hd h1]
    simp

end SeibergWitten.HeegaardPlug
