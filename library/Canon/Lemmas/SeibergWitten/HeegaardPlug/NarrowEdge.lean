/-
The edges of a holomorphic disc that is made narrower.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideForm

/-!
# The edges of a narrow disc

If a holomorphic disc is made narrower, then its edges remain edges, with other bounds.

## Main results

* `SeibergWitten.HeegaardPlug.isEdge_const`: constant edges.
* `SeibergWitten.HeegaardPlug.IsEdge.comp_div`: the edges of a narrow disc.
-/

open Complex Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {σ κ ℓ : ℝ} {C : ℕ → ℝ} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ}

/-- The numbers that bound the derivatives of an edge are not negative. -/
theorem IsEdge.nonneg (h : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) (k : ℕ) : 0 ≤ C k := by
  have h0 : (0 : ℝ) ∈ Ioo (-ℓ) ℓ := ⟨by linarith, hℓ⟩
  cases k with
  | zero => exact (norm_nonneg _).trans (h.norm_le 0 0 h0)
  | succ k => simpa using (norm_nonneg _).trans (h.norm_iteratedFDeriv_le k 0 0 h0)

/-- Constant edges. -/
theorem isEdge_const {y : ℝ} (hy : |y| ≤ C 0) (hC : ∀ k, 0 ≤ C k) :
    IsEdge σ κ ℓ C ν fun _ => (y : ℂ) where
  contDiffOn := contDiffOn_const
  im_eq_zero _ := ofReal_im y
  fderiv_apply _ _ _ := by simp [quarterTurn]
  norm_le _ _ _ := by simpa using hy
  norm_iteratedFDeriv_le k s r _ := by
    rw [iteratedFDeriv_const_of_ne k.succ_ne_zero]
    simpa using mul_nonneg (hC _) (Real.exp_pos _).le

/-- **The edges of a narrow disc.** -/
theorem IsEdge.comp_div (h : IsEdge σ κ ℓ C ν f) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) {l : ℝ}
    (hl : l ∈ Icc (1 / 2) 1) :
    IsEdge σ κ (ℓ / 2) (fun k => 2 ^ k * C k) ν fun x => f (x.1 / l, x.2 / l) := by
  have hl0 : 0 < l := by linarith [hl.1]
  have hr {r : ℝ} (hr : r ∈ Ioo (-(ℓ / 2)) (ℓ / 2)) : r / l ∈ Ioo (-ℓ) ℓ := by
    rw [mem_Ioo, lt_div_iff₀ hl0, div_lt_iff₀ hl0]
    constructor <;> nlinarith [hr.1, hr.2, hl.1, hl.2]
  let g : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 l⁻¹ (inv_ne_zero hl0.ne'))
  have hg (x : ℝ × ℝ) : g x = (x.1 / l, x.2 / l) := by
    simp [g, Prod.ext_iff, Units.smul_def, div_eq_inv_mul]
  have hfg : (fun x : ℝ × ℝ => f (x.1 / l, x.2 / l)) = f ∘ g := funext fun x => by simp [hg]
  have hD (x v : ℝ × ℝ) : fderiv ℝ (f ∘ g) x v = l⁻¹ * fderiv ℝ f (g x) v := by
    rw [g.comp_right_fderiv]
    exact (map_smul (fderiv ℝ f (g x)) l⁻¹ v).trans real_smul
  have hq (ν a : ℂ) (r : ℝ) : quarterTurn ν (r * a) = r * quarterTurn ν a := by
    simp [quarterTurn]
    ring
  rw [hfg]
  refine ⟨h.contDiffOn.comp g.contDiff.contDiffOn fun x hx => ?_, fun s => ?_, fun s r hr' => ?_,
    fun s r hr' => ?_, fun k s r hr' => ?_⟩
  · rw [hg]
    exact ⟨trivial, hr hx.2⟩
  · simpa [hg] using h.im_eq_zero (s / l)
  · have h1 := h.fderiv_apply (s / l) (r / l) ⟨div_nonneg hr'.1 hl0.le,
      (hr ⟨by linarith [hr'.1], hr'.2⟩).2⟩
    rw [hD, hD, hq, Function.comp_apply, hg, h1]
    ring
  · simpa [hg] using h.norm_le _ _ (hr hr')
  · have h1 := h.norm_iteratedFDeriv_le k (s / l) (r / l) (hr hr')
    have h2 := g.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (g (s, r))) (k + 1)
    simp only [preimage_univ, iteratedFDerivWithin_univ] at h2
    have h3 : ‖(g : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)‖ ≤ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v => ?_
      change ‖l⁻¹ • v‖ ≤ _
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hl0.le]
      exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ two_pos (by linarith [hl.1]))
        (norm_nonneg v)
    have h4 : -κ * |s / l| ≤ -κ * |s| := by
      rw [abs_div, abs_of_pos hl0]
      have := le_div_self (abs_nonneg s) hl0 hl.2
      nlinarith
    have h5 := h.nonneg hℓ (k + 1)
    rw [h2]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hg, mul_comm, mul_assoc]
    gcongr
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4) h5)

end SeibergWitten.HeegaardPlug
