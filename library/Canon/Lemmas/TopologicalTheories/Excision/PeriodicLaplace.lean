/-
The Laplace equation for smooth periodic functions.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Canon.Lemmas.Analysis.EllipticTorus.Embedding

/-!
# The Laplace equation on the torus

For a smooth periodic `f` with values in a finite-dimensional space there are a constant `m` and a
smooth periodic `u` with `Δ u = f - m`, by division of the Fourier coefficients, and a smooth
periodic solution of `Δ u = 0` is constant.

## Main results

* `EllipticTorus.exists_laplace_eq_sub`: the equation has a solution up to a constant.
* `EllipticTorus.eq_of_laplace_eq_zero`: periodic harmonic functions are constant.
-/

open scoped ContDiff
open Finset

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Complex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- The factor of the coefficient `n` in the flat Laplacian. -/
def laplaceFactor (n : ι → ℤ) : ℂ := ∑ i, (2 * Real.pi * Complex.I * (n i : ℂ)) ^ 2

omit [DecidableEq ι] in
/-- It is minus `4 π² |n|²`. -/
theorem laplaceFactor_eq (n : ι → ℤ) :
    laplaceFactor n = ((-(4 * Real.pi ^ 2 * ∑ i, (n i : ℝ) ^ 2) : ℝ) : ℂ) := by
  simp [laplaceFactor, mul_pow, Finset.mul_sum, mul_comm, mul_left_comm]
  ring_nf

omit [DecidableEq ι] in
/-- Away from zero it has norm at least one. -/
theorem one_le_norm_laplaceFactor {n : ι → ℤ} (hn : n ≠ 0) : 1 ≤ ‖laplaceFactor n‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  have h1 : (1 : ℝ) ≤ (n i : ℝ) ^ 2 := mod_cast (sq_pos_of_ne_zero hi : 0 < n i ^ 2)
  have h2 : (1 : ℝ) ≤ ∑ j, (n j : ℝ) ^ 2 :=
    h1.trans (single_le_sum (f := fun j => (n j : ℝ) ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
  rw [laplaceFactor_eq, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
  have h3 : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  nlinarith

/-- The second derivative along a coordinate multiplies the coefficient by a square. -/
theorem partialAlong_partialAlong_fourierSeries (i : ι) {c : (ι → ℤ) → V}
    (hc : ∀ r, kerNorm r c ≠ ⊤) : partialAlong i (partialAlong i (fourierSeries c)) =
      fourierSeries fun n => (2 * Real.pi * Complex.I * (n i : ℂ)) ^ 2 • c n := by
  have h := partialList_fourierSeries [i, i] (hc 2)
  simpa [partialList, sq] using h

/-- The Laplacian of a series. -/
theorem laplace_fourierSeries {c : (ι → ℤ) → V} (hc : ∀ r, kerNorm r c ≠ ⊤) (x : ι → ℝ) :
    ∑ i, partialAlong i (partialAlong i (fourierSeries c)) x =
      fourierSeries (fun n => laplaceFactor n • c n) x := by
  have hs : ∀ i, kerNorm 0 (fun n => (2 * Real.pi * Complex.I * (n i : ℂ)) ^ 2 • c n) ≠ ⊤ :=
    fun i => by
    refine ne_top_of_le_ne_top ?_ (kerNorm_smul_le 0 (C := (2 * Real.pi) ^ 2) (j := 2)
      (fun n => ?_) c)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hc _)
    · simpa [sq] using norm_prod_map_le [i, i] n
  simp only [partialAlong_partialAlong_fourierSeries _ hc, fourierSeries, laplaceFactor,
    Finset.sum_smul, Finset.smul_sum]
  exact (Summable.tsum_finsetSum fun i _ => summable_character_smul (hs i) x).symm

/-- The equation `Δ u = f` has a solution up to a constant. -/
theorem exists_laplace_eq_sub_complex {f : (ι → ℝ) → V} (hf : IsPeriodic f)
    (hd : ContDiff ℝ ∞ f) : ∃ (m : V) (u : (ι → ℝ) → V), IsPeriodic u ∧ ContDiff ℝ ∞ u ∧
      ∀ x, ∑ i, partialAlong i (partialAlong i u) x = f x - m := by
  let q : (ι → ℤ) → ℂ := fun n => if n = 0 then 0 else (laplaceFactor n)⁻¹
  have hq : ∀ n, ‖q n‖ ≤ 1 * weight n ^ 0 := fun n => by
    by_cases hn : n = 0
    · simp [q, hn]
    · simpa [q, hn] using inv_le_one_of_one_le₀ (one_le_norm_laplaceFactor hn)
  have hr : ∀ r, kerNorm r (fun n => q n • coeff f n) ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (kerNorm_coeff_ne_top (r + 0) hf hd)) (kerNorm_smul_le r hq _)
  refine ⟨coeff f 0, fourierSeries fun n => q n • coeff f n, isPeriodic_fourierSeries _,
    contDiff_infty_fourierSeries hr, fun x => ?_⟩
  rw [laplace_fourierSeries hr]
  have hs := summable_norm_of_kerNorm (kerNorm_coeff_ne_top 0 hf hd)
  have h0 : Summable fun n => character n x • coeff f n :=
    summable_character_smul (kerNorm_coeff_ne_top 0 hf hd) x
  conv_rhs => rw [← tsum_character_smul_coeff hf hd.continuous hs x, h0.tsum_eq_add_tsum_ite 0]
  rw [character_zero, one_smul, add_sub_cancel_left]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [q, hn]
  · have hne : laplaceFactor n ≠ 0 := fun h =>
      absurd (one_le_norm_laplaceFactor hn) (by simp [h])
    simp [q, hn, smul_smul, mul_inv_cancel₀ hne]

/-- A periodic harmonic function is the constant of its mean. -/
theorem eq_coeff_zero_of_laplace_eq_zero {f : (ι → ℝ) → V} (hf : IsPeriodic f)
    (hd : ContDiff ℝ ∞ f) (h : ∀ x, ∑ i, partialAlong i (partialAlong i f) x = 0) (x : ι → ℝ) :
    f x = coeff f 0 := by
  have hr := fun r => kerNorm_coeff_ne_top r hf hd
  have e := eq_fourierSeries hf hd.continuous (hr 0)
  have hL : kerNorm 0 (fun n => laplaceFactor n • coeff f n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (kerNorm_smul_le 0 (C := Fintype.card ι * (2 * Real.pi) ^ 2)
      (j := 2) (fun n => ?_) _)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hr _)
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ((2 * Real.pi) ^ 2 *
        weight n ^ 2) fun i _ => ?_).trans_eq ?_)
      · simpa [sq] using norm_prod_map_le [i, i] n
      · simp [mul_assoc]
  have hz : fourierSeries (fun n => laplaceFactor n • coeff f n) = fourierSeries 0 := by
    funext y
    rw [← laplace_fourierSeries hr y, ← e, h y]
    simp [fourierSeries]
  have hc := congrArg coeff hz
  rw [coeff_fourierSeries hL, coeff_fourierSeries (by simp [kerNorm])] at hc
  have hn : ∀ n, n ≠ 0 → coeff f n = 0 := fun n hn =>
    (smul_eq_zero.1 (congrFun hc n)).resolve_left fun h0 =>
      absurd (one_le_norm_laplaceFactor hn) (by simp [h0])
  conv_lhs => rw [e]
  rw [fourierSeries, tsum_eq_single 0 fun n hn' => by rw [hn n hn', smul_zero], character_zero,
    one_smul]

end Complex

section Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Derivatives commute with linear maps. -/
theorem partialAlong_clm_comp {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] (L : W →L[ℝ] W') {f : (ι → ℝ) → W}
    (hf : ContDiff ℝ ∞ f) (i : ι) :
    partialAlong i (fun y => L (f y)) = fun y => L (partialAlong i f y) := funext fun y => by
  simp [partialAlong, fderiv_fun_comp y L.differentiableAt (hf.differentiable (by simp) y)]

/-- Derivatives of smooth functions are smooth. -/
theorem contDiff_partialAlong {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : (ι → ℝ) → W} (hf : ContDiff ℝ ∞ f) (i : ι) : ContDiff ℝ ∞ (partialAlong i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- The Laplacian commutes with linear maps. -/
theorem laplace_clm_comp {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] (L : W →L[ℝ] W') {f : (ι → ℝ) → W}
    (hf : ContDiff ℝ ∞ f) (x : ι → ℝ) :
    ∑ i, partialAlong i (partialAlong i fun y => L (f y)) x =
      L (∑ i, partialAlong i (partialAlong i f) x) := by
  simp [partialAlong_clm_comp L hf, partialAlong_clm_comp L (contDiff_partialAlong hf _), map_sum]

/-- The equation `Δ u = f` has a periodic solution up to a constant. -/
theorem exists_laplace_eq_sub {f : (ι → ℝ) → V} (hf : IsPeriodic f) (hd : ContDiff ℝ ∞ f) :
    ∃ (m : V) (u : (ι → ℝ) → V), IsPeriodic u ∧ ContDiff ℝ ∞ u ∧
      ∀ x, ∑ i, partialAlong i (partialAlong i u) x = f x - m := by
  let b := Module.finBasis ℝ V
  let P : Fin (Module.finrank ℝ V) → V →L[ℝ] ℂ := fun k =>
    Complex.ofRealCLM.comp (b.coord k).toContinuousLinearMap
  let R : Fin (Module.finrank ℝ V) → ℂ →L[ℝ] V := fun k => Complex.reCLM.smulRight (b k)
  choose m u hu hud he using fun k => exists_laplace_eq_sub_complex (V := ℂ)
    (f := fun y => P k (f y)) (hf.comp (P k)) ((P k).contDiff.comp hd)
  have hR : ∀ k, ContDiff ℝ ∞ fun y => R k (u k y) := fun k => (R k).contDiff.comp (hud k)
  refine ⟨∑ k, R k (m k), fun y => ∑ k, R k (u k y), fun x n => ?_, ContDiff.sum fun k _ => hR k,
    fun x => ?_⟩
  · exact Finset.sum_congr rfl fun k _ => congrArg (R k) (hu k x n)
  · have hlin : ∀ i, partialAlong i (partialAlong i fun y => ∑ k, R k (u k y)) x =
        ∑ k, R k (partialAlong i (partialAlong i (u k)) x) := fun i => by
      have e : (partialAlong i fun y => ∑ k, R k (u k y)) =
          fun y => ∑ k, R k (partialAlong i (u k) y) := funext fun y => by
        rw [partialAlong, fderiv_fun_sum fun k _ => (hR k).differentiable (by simp) y,
          _root_.sum_apply]
        exact Finset.sum_congr rfl fun k _ =>
          congrFun (partialAlong_clm_comp (R k) (hud k) i) y
      have hd' : ∀ k, DifferentiableAt ℝ (fun y => R k (partialAlong i (u k) y)) x := fun k =>
        ((R k).contDiff.comp (contDiff_partialAlong (hud k) i)).differentiable (by simp) x
      rw [e, partialAlong, fderiv_fun_sum fun k _ => hd' k, _root_.sum_apply]
      exact Finset.sum_congr rfl fun k _ =>
        congrFun (partialAlong_clm_comp (R k) (contDiff_partialAlong (hud k) i) i) x
    simp only [hlin]
    rw [Finset.sum_comm]
    simp only [← map_sum, he, map_sub, Finset.sum_sub_distrib]
    congr 1
    simp [P, R, b.sum_repr]

/-- A periodic harmonic function is constant. -/
theorem eq_of_laplace_eq_zero {f : (ι → ℝ) → V} (hf : IsPeriodic f) (hd : ContDiff ℝ ∞ f)
    (h : ∀ x, ∑ i, partialAlong i (partialAlong i f) x = 0) (x y : ι → ℝ) : f x = f y := by
  let b := Module.finBasis ℝ V
  refine b.ext_elem fun k => ?_
  let P : V →L[ℝ] ℂ := Complex.ofRealCLM.comp (b.coord k).toContinuousLinearMap
  have e := eq_coeff_zero_of_laplace_eq_zero (V := ℂ) (f := fun z => P (f z)) (hf.comp P)
    (P.contDiff.comp hd) fun z => by rw [laplace_clm_comp P hd, h, map_zero]
  simpa [P] using (e x).trans (e y).symm

end Real

end EllipticTorus

end
