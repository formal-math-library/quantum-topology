/-
Smallness of the first covariant derivative of the rescaled fields.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.GaugeBootstrap
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.HeightInterpolation

/-!
# Smallness of the first covariant derivative

For a connection `A = O(y^(ε-1))` and a function `q = c + O(y^ε)`, the bounds of the scaling on
the covariant derivatives of `q` of order at most two make those of order one `O(y^(ε/2-1))`.

## Main results

* `KapustinWitten.StatementNotions.exists_norm_covDeriv_le`: the bound.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- A one-form from its components in a coframe. -/
theorem sum_coframe_frameComp {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {z : Coord}
    (hdet : (e z).det ≠ 0) (p : Coord → Fin 4 → 𝔸) (μ : Fin 4) :
    ∑ a, e z a μ • frameComp e p z a = p z μ := by
  simp only [frameComp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h : ∀ ν, ∑ a, e z a μ * (e z)⁻¹ ν a = (1 : Matrix (Fin 4) (Fin 4) ℝ) ν μ := fun ν => by
    rw [← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  simp [h, Matrix.one_apply]

variable {O O' : Set Coord} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ}
  {A : Coord → Fin 4 → 𝔸} {q : Coord → 𝔸} {c : 𝔸} {ε : ℝ}

/-- **The first covariant derivative is small.** -/
theorem exists_norm_covDeriv_le (hO : IsSlab O) (hO' : O' ⊆ O)
    (hseg : ∀ μ : Fin 4, ∀ z ∈ O', ∀ s ∈ Icc 0 (z 3), z + s • Pi.single μ 1 ∈ O)
    (he : ∀ m a μ, IsHeightBounded m 0 O fun z => e z a μ) (hdet : ∀ z ∈ O, (e z).det ≠ 0)
    (hei : ∀ m a μ, IsHeightBounded m 0 O fun z => (e z)⁻¹ a μ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hA : ∀ μ, IsHeightBounded 0 (ε - 1) O fun z => A z μ)
    (hq : ContDiffOn ℝ ∞ q O)
    (hb : ∀ l, ∃ C, ∀ z ∈ O,
      ‖covIter (fun w => (e w)⁻¹) (frameComp e A) l q z‖ ≤ C * z 3 ^ (-(l.length : ℝ)))
    (hc : ∃ C, ∀ z ∈ O, ‖q z - c‖ ≤ C * z 3 ^ ε) (a : Fin 4) :
    ∃ C, ∀ z ∈ O',
      ‖covDeriv (fun w => (e w)⁻¹) (frameComp e A) a q z‖ ≤ C * z 3 ^ (ε / 2 - 1) := by
  set E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ := fun w => (e w)⁻¹
  set Af := frameComp e A
  have hE : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E₀ z μ a) O := fun μ a => (hei 0 μ a).1
  have hAf : ∀ a, IsHeightBounded 0 (ε - 1) O fun z => Af z a := fun a => by
    refine (IsHeightBounded.sum hO Finset.univ fun μ _ => ?_).congr fun z _ => rfl
    have h := (hei 0 μ a).bilinear hO (ContinuousLinearMap.lsmul ℝ ℝ) (hA μ)
    rwa [zero_add] at h
  have hAfs : ∀ a, ContDiffOn ℝ ∞ (fun z => Af z a) O := fun a => (hAf a).1
  have hD : ∀ l, IsHeightBounded 0 (-(l.length : ℝ)) O (covIter E₀ Af l q) := fun l =>
    (hb l).elim fun C hC => .of_norm_le (contDiffOn_covIter hO.isOpen hE hAfs hq l) hC
  -- one derivative of `D q`
  have hD1 : ∀ a, IsHeightBounded 1 (-1) O (covIter E₀ Af [a] q) := fun a => by
    refine ((hD [a]).mono hO (s' := -1) (by simp)).succ hO
      (f' := fun μ z => ∑ b, e z b μ • (covIter E₀ Af [b, a] q z -
        bracketCLM (Af z b) (covIter E₀ Af [a] q z)))
      (fun μ z hz => fderiv_eq_sum_covDeriv (hdet z hz) Af _ μ) fun μ => .sum hO _ fun b _ => ?_
    have h1 := (hD [b, a]).mono hO (s' := -1 - 1) (by simp; norm_num)
    have h2 := (((hAf b).mono hO (s' := -1) (by linarith)).bilinear hO (-bracketCLM)
      ((hD [a]).mono hO (s' := -1) (by simp)))
    rw [show (-1 : ℝ) + -1 = -1 - 1 by ring] at h2
    have h3 := (he 0 b μ).bilinear hO (ContinuousLinearMap.lsmul ℝ ℝ) (h1.add hO h2)
    rw [zero_add] at h3
    exact h3.congr fun z _ => by
      simp only [ContinuousLinearMap.lsmul_apply, neg_apply, bracketCLM_apply]
      abel_nf
  set g : Fin 4 → Coord → 𝔸 := fun μ z => ∑ b, e z b μ • covIter E₀ Af [b] q z with hg
  have hg1 : ∀ μ, IsHeightBounded 1 (-1) O (g μ) := fun μ => .sum hO _ fun b _ => by
    have h := (he 1 b μ).bilinear hO (ContinuousLinearMap.lsmul ℝ ℝ) (hD1 b)
    rwa [zero_add] at h
  have hsmall : ∀ μ, ∃ C, ∀ z ∈ O', ‖g μ z‖ ≤ C * z 3 ^ (ε / 2 - 1) := fun μ => by
    obtain ⟨C₁, hC₁⟩ := hc
    have hq0 := (hD []).mono hO (s' := 0) (by simp)
    obtain ⟨C₂, hC₂⟩ := ((hA μ).bilinear hO bracketCLM hq0).exists_norm_le
    obtain ⟨C₃, hC₃⟩ := ((hg1 μ).fderiv_apply hO (Pi.single μ 1)).exists_norm_le
    set C := max (max C₁ C₂) C₃
    have hmax : ∀ {C' : ℝ}, C' ≤ C → ∀ {z : Coord} (p : ℝ), z ∈ O →
        C' * z 3 ^ p ≤ C * z 3 ^ p := fun h z p hz =>
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (hO.pos z hz).le _)
    refine exists_norm_le_of_interpolation (O := O) (C := C)
      (fun z hz => ⟨hO.pos z (hO' hz), hO.le_one z (hO' hz)⟩) (hseg μ) hε hε1
      (f := fun z => q z - c)
      (fun z hz => ((hq.contDiffAt (hO.isOpen.mem_nhds hz)).differentiableAt (by simp)).sub_const c)
      (fun z hz => ((hg1 μ).1.contDiffAt (hO.isOpen.mem_nhds hz)).differentiableAt (by simp))
      (fun z hz => (hC₁ z hz).trans
        (hmax ((le_max_left _ _).trans (le_max_left _ _)) _ hz))
      (fun z hz => ?_) (fun z hz => ?_)
    · refine (le_of_eq ?_).trans (((hC₂ z hz).trans_eq (by rw [add_zero])).trans
        (hmax ((le_max_right _ _).trans (le_max_left _ _)) _ hz))
      have hsub : fderiv ℝ (fun w => q w - c) z = fderiv ℝ q z := fderiv_sub_const c
      rw [← norm_neg (bracketCLM (A z μ) _), hsub, fderiv_eq_sum_covDeriv (hdet z hz) Af q μ]
      refine congrArg norm ?_
      simp only [hg, covIter, smul_sub, Finset.sum_sub_distrib]
      rw [← sum_coframe_frameComp (hdet z hz) A μ, map_sum, FunLike.coe_sum, Finset.sum_apply]
      simp only [map_smul, smul_apply, Af]
      abel
    · refine ((hC₃ z hz).trans_eq ?_).trans (hmax (le_max_right _ _) _ hz)
      norm_num
  choose C hC using hsmall
  obtain ⟨B, hB⟩ : ∃ B : Fin 4 → ℝ, ∀ μ, ∀ z ∈ O, |(e z)⁻¹ μ a| ≤ B μ := by
    choose B hB using fun μ => (hei 0 μ a).exists_norm_le
    exact ⟨B, fun μ z hz => by simpa using hB μ z hz⟩
  refine ⟨∑ μ, B μ * C μ, fun z hz => ?_⟩
  have hrep : covDeriv E₀ Af a q z = ∑ μ, (e z)⁻¹ μ a • g μ z := by
    simp only [hg, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have h : ∀ b, ∑ μ, (e z)⁻¹ μ a * e z b μ = (1 : Matrix (Fin 4) (Fin 4) ℝ) b a := fun b => by
      rw [← Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet z (hO' hz))), Matrix.mul_apply]
      exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
    simp [h, Matrix.one_apply, covIter]
  rw [hrep, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul (hB μ z (hO' hz)) (hC μ z hz) (norm_nonneg _)
    ((abs_nonneg _).trans (hB μ z (hO' hz)))

end KapustinWitten.StatementNotions

end
