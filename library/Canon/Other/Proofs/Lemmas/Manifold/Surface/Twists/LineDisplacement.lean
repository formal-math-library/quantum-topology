import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Displacement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Displacements along one direction

A bounded displacement of a vector space along a fixed direction, which nowhere reverses that
direction, ends an isotopy. The profiles used to thin such displacements are linear near zero,
supported in a small interval, and of slope at most one and at least any given negative number.

## Main results

* `exists_isotopy_along`: the isotopy of a displacement along one direction;
* `exists_thin_linear_profile`: the profiles.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A bounded displacement `q ↦ q + w q • v` with `-1 < Dw(v)` ends a smooth family of
diffeomorphisms from the identity, each adding a multiple of the displacement. -/
theorem exists_isotopy_along {w : P → ℝ} (hw : ContDiff ℝ ∞ w) {B : ℝ} (hB : ∀ q, |w q| ≤ B)
    (v : P) (hpos : ∀ q, 0 < 1 + fderiv ℝ w q v) :
    ∃ T U : ℝ → P → P, ContDiff ℝ ∞ (uncurry T) ∧ ContDiff ℝ ∞ (uncurry U) ∧
      (∀ τ q, U τ (T τ q) = q) ∧ (∀ τ q, T τ (U τ q) = q) ∧ (∀ q, T 0 q = q) ∧
      (∀ q, T 1 q = q + w q • v) ∧ ∀ τ, ∃ c : ℝ, ∀ q, T τ q = q + c • (w q • v) := by
  set σ := Real.smoothTransition with hσ
  set φ : ℝ → P → P := fun τ q => q + (σ τ * w q) • v with hφ
  have hφs : ContDiff ℝ ∞ fun p : ℝ × P => φ p.1 p.2 :=
    contDiff_snd.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (hw.comp contDiff_snd)).smul contDiff_const)
  -- the map on one line in the direction of the displacement
  have hline : ∀ τ q, StrictMono fun r : ℝ => r + σ τ * w (q + r • v) := fun τ q => by
    have hd : ∀ r, HasDerivAt (fun r : ℝ => r + σ τ * w (q + r • v))
        (1 + σ τ * fderiv ℝ w (q + r • v) v) r := fun r => by
      have h1 : HasDerivAt (fun r : ℝ => q + r • v) v r := by
        simpa using ((hasDerivAt_id r).smul_const v).const_add q
      have h2 : HasDerivAt (fun r : ℝ => w (q + r • v)) (fderiv ℝ w (q + r • v) v) r :=
        (hw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r h1
      exact (hasDerivAt_id r).add (h2.const_mul _)
    refine strictMono_of_hasDerivAt_pos hd fun r => ?_
    have := hpos (q + r • v)
    have h0 : 0 ≤ σ τ := Real.smoothTransition.nonneg τ
    have h1 : σ τ ≤ 1 := Real.smoothTransition.le_one τ
    rcases h0.eq_or_lt with h | h
    · simp [← h]
    · nlinarith
  have hb : ∀ τ, Bijective (φ τ) := fun τ => by
    refine ⟨fun p q h => ?_, fun y => ?_⟩
    · simp only [hφ] at h
      set r := σ τ * w q - σ τ * w p with hr
      have hp : p = q + r • v := by rw [hr, sub_smul]; linear_combination (norm := module) h
      have h0 : (fun r : ℝ => r + σ τ * w (q + r • v)) r =
          (fun r : ℝ => r + σ τ * w (q + r • v)) 0 := by
        simp only [zero_smul, add_zero, zero_add, ← hp]
        rw [hr]
        ring
      rw [hp, (hline τ q).injective h0, zero_smul, add_zero]
    · have hc : Continuous fun r : ℝ => r + σ τ * w (y + r • v) :=
        continuous_id.add (continuous_const.mul (hw.continuous.comp
          (by fun_prop : Continuous fun r : ℝ => y + r • v)))
      have hbd : ∀ r : ℝ, |σ τ * w (y + r • v)| ≤ B := fun r => by
        rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg τ)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one τ)).trans
          (hB _)
      have h0 : (0 : ℝ) ∈ Icc ((fun r : ℝ => r + σ τ * w (y + r • v)) (-B))
          ((fun r : ℝ => r + σ τ * w (y + r • v)) B) := by
        have h1 := abs_le.1 (hbd (-B))
        have h2 := abs_le.1 (hbd B)
        constructor <;> simp only <;> linarith
      have hB0 : -B ≤ B := by linarith [(abs_nonneg (w y)).trans (hB y)]
      obtain ⟨r, -, hr⟩ := intermediate_value_Icc hB0 hc.continuousOn h0
      refine ⟨y + r • v, ?_⟩
      simp only [hφ] at hr ⊢
      rw [add_assoc, ← add_smul, hr, zero_smul, add_zero]
  have hd : ∀ τ q, Injective (fderiv ℝ (φ τ) q) := fun τ q => by
    have h1 : HasFDerivAt (φ τ) (ContinuousLinearMap.id ℝ P +
        (σ τ • fderiv ℝ w q).smulRight v) q :=
      (hasFDerivAt_id q).add
        (((hw.differentiable (by simp) q).hasFDerivAt.const_mul (σ τ)).smul_const v)
    rw [h1.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    simp only [add_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hu
    set k := σ τ * fderiv ℝ w q u with hk
    have hu' : u = -(k • v) := eq_neg_of_add_eq_zero_left hu
    have hk' : k * (1 + σ τ * fderiv ℝ w q v) = 0 := by
      have : fderiv ℝ w q u = -(k * fderiv ℝ w q v) := by
        conv_lhs => rw [hu', map_neg, map_smul, smul_eq_mul]
      linear_combination hk + σ τ * this
    have h0 : 0 ≤ σ τ := Real.smoothTransition.nonneg τ
    have h1 : σ τ ≤ 1 := Real.smoothTransition.le_one τ
    have hp := hpos q
    have hne : 1 + σ τ * fderiv ℝ w q v ≠ 0 := by
      rcases h0.eq_or_lt with h | h
      · simp [← h]
      · nlinarith
    rw [hu', (mul_eq_zero.1 hk').resolve_right hne, zero_smul, neg_zero]
  obtain ⟨ψ, hψ, hψφ, hφψ⟩ := exists_inverse_family hφs hb hd
  refine ⟨φ, ψ, hφs, hψ, hψφ, hφψ, fun q => ?_, fun q => ?_, fun τ => ⟨σ τ, fun q => ?_⟩⟩
  · simp [hφ, hσ, Real.smoothTransition.zero]
  · simp [hφ, hσ, Real.smoothTransition.one]
  · simp [hφ, smul_smul]

/-- A smooth function of one variable which is the identity near zero, vanishes outside a given
interval about zero, and has slope at most one and at least a given negative number. -/
theorem exists_thin_linear_profile {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 0 < r) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ᶠ s in 𝓝 0, h s = s) ∧ (∀ s, r ≤ |s| → h s = 0) ∧
      (∀ s, |h s| ≤ r) ∧ ∀ s, -δ ≤ deriv h s ∧ deriv h s ≤ 1 := by
  set σ := Real.smoothTransition with hσ
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, deriv σ y ≤ C := by
    have hsupp : HasCompactSupport (deriv σ) := by
      refine HasCompactSupport.intro (K := Icc 0 1) isCompact_Icc fun y hy => ?_
      rcases not_and_or.1 hy with hy | hy
      · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const _ _)
        filter_upwards [gt_mem_nhds (not_le.1 hy)] with z hz
        exact Real.smoothTransition.zero_of_nonpos hz.le
      · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_).trans (deriv_const _ _)
        filter_upwards [lt_mem_nhds (not_le.1 hy)] with z hz
        exact Real.smoothTransition.one_of_one_le hz.le
    obtain ⟨C, hC⟩ := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv
      (by simp)).bounded_above_of_compact_support hsupp
    exact ⟨C, fun y => (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hC y)⟩
  have hC0 : 0 ≤ C := by
    have h := hC 2
    rw [(show σ =ᶠ[𝓝 2] fun _ => (1 : ℝ) by
      filter_upwards [lt_mem_nhds one_lt_two] with z hz
      exact Real.smoothTransition.one_of_one_le hz.le).deriv_eq, deriv_const] at h
    exact h
  set κ := δ / (2 * C + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  set ρ := r * Real.exp (-(1 / κ)) with hρ
  have hρ0 : 0 < ρ := by positivity
  set g : ℝ → ℝ := fun s => 2 - κ * Real.log (1 + (s / ρ) ^ 2) with hg
  set h : ℝ → ℝ := fun s => s * σ (g s) with hh
  have hpos : ∀ s : ℝ, 0 < 1 + (s / ρ) ^ 2 := fun s => by positivity
  have hgs : ContDiff ℝ ∞ g := contDiff_const.sub (contDiff_const.mul
    ((contDiff_const.add ((contDiff_id.div_const ρ).pow 2)).log fun s => (hpos s).ne'))
  have hzero : ∀ s, r ≤ |s| → h s = 0 := fun s hs => by
    have h1 : Real.exp (2 / κ) ≤ 1 + (s / ρ) ^ 2 := by
      have h2 : Real.exp (1 / κ) ≤ |s / ρ| := by
        rw [abs_div, abs_of_pos hρ0, le_div_iff₀ hρ0, hρ, Real.exp_neg, mul_comm r, ← mul_assoc,
          mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
        exact hs
      have h3 : Real.exp (2 / κ) = Real.exp (1 / κ) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [h3, ← sq_abs (s / ρ)]
      linarith [pow_le_pow_left₀ (Real.exp_pos _).le h2 2]
    have h4 : 2 / κ ≤ Real.log (1 + (s / ρ) ^ 2) := by
      rw [Real.le_log_iff_exp_le (hpos s)]
      exact h1
    rw [div_le_iff₀ hκ0] at h4
    simp only [hh, hg]
    rw [hσ, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  refine ⟨h, contDiff_id.mul (Real.smoothTransition.contDiff.comp hgs), ?_, hzero, fun s => ?_,
    fun s => ?_⟩
  · have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), κ * Real.log (1 + (s / ρ) ^ 2) < 1 :=
      (Continuous.tendsto' (continuous_const.mul ((by fun_prop :
        Continuous fun s : ℝ => 1 + (s / ρ) ^ 2).log fun s => (hpos s).ne')) 0 0
          (by simp)).eventually (gt_mem_nhds one_pos)
    filter_upwards [h1] with s hs
    simp only [hh, hg]
    rw [hσ, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  · rcases le_or_gt r |s| with hs | hs
    · rw [hzero s hs, abs_zero]
      exact hr.le
    · simp only [hh]
      rw [abs_mul, hσ, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans hs.le
  · have hl : HasDerivAt (fun s => 1 + (s / ρ) ^ 2) (2 * (s / ρ) * (1 / ρ)) s := by
      simpa using (((hasDerivAt_id s).div_const ρ).pow 2).const_add 1
    have hgd : HasDerivAt g (-(κ * (2 * (s / ρ) * (1 / ρ) / (1 + (s / ρ) ^ 2)))) s :=
      ((hl.log (hpos s).ne').const_mul κ).const_sub 2
    have hσd : HasDerivAt σ (deriv σ (g s)) (g s) :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
    have hhd : deriv h s = σ (g s) -
        deriv σ (g s) * κ * (2 * ((s / ρ) ^ 2 / (1 + (s / ρ) ^ 2))) := by
      have h' : HasDerivAt h _ s := (hasDerivAt_id s).mul (hσd.comp s hgd)
      rw [h'.deriv]
      simp only [id_eq]
      field_simp
      ring
    have hq0 : 0 ≤ (s / ρ) ^ 2 / (1 + (s / ρ) ^ 2) := by positivity
    have hq1 : (s / ρ) ^ 2 / (1 + (s / ρ) ^ 2) ≤ 1 :=
      (div_le_one (hpos s)).2 (by linarith)
    have hd0 : 0 ≤ deriv σ (g s) := Real.smoothTransition.monotone.deriv_nonneg
    have hd1 := hC (g s)
    have hκC : C * κ * 2 ≤ δ := by
      rw [hκ, show C * (δ / (2 * C + 1)) * 2 = δ * (2 * C / (2 * C + 1)) by ring]
      exact mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).2 (by linarith))
    have ht0 : 0 ≤ deriv σ (g s) * κ * (2 * ((s / ρ) ^ 2 / (1 + (s / ρ) ^ 2))) :=
      mul_nonneg (mul_nonneg hd0 hκ0.le) (by positivity)
    have ht1 : deriv σ (g s) * κ * (2 * ((s / ρ) ^ 2 / (1 + (s / ρ) ^ 2))) ≤ δ :=
      (mul_le_mul (mul_le_mul_of_nonneg_right hd1 hκ0.le) (by linarith : _ ≤ (2 : ℝ))
        (by positivity) (mul_nonneg hC0 hκ0.le)).trans hκC
    rw [hhd]
    exact ⟨by linarith [Real.smoothTransition.nonneg (g s)],
      by linarith [Real.smoothTransition.le_one (g s)]⟩

end Canon
