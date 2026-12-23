/-
The explicit field along a holomorphic curve, far from the curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode
import Canon.Lemmas.SeibergWitten.VortexSurface.ProfileDecay
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexEquations

/-!
# The explicit field far from the curve

Far from the zeros of a normal section the explicit field is close to the vacuum: to the unit
section in suitable lengths, with the connection for which it solves the Dirac equation.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_pathDirac_le`: the size of the Dirac operator.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_sub_vacuumForm_le`
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} [CompactSpace Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

include hn

/-- The Dirac operator is bounded by the spinor and its first derivatives. -/
theorem exists_norm_pathDirac_le : ∃ C, 0 ≤ C ∧ ∀ (φ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y),
    ‖pathDirac he u 0 φ t y‖ ≤ C * ‖φ t y‖ + ∑ k, ‖pathDeriv e φ t y (unit k)‖ := by
  have h1 (q : ℍ[ℝ]) : ∃ C, ∀ y, ‖dirac he u y 0 q 0‖ ≤ C := by
    have h2 : Continuous fun y => pathDirac he u 0 (fun _ _ => q) 0 y :=
      (contMDiff_pathDirac (P := 0) (φ := fun _ _ => q) hn contMDiff_const
        contMDiff_const).continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h2.continuousOn
    refine ⟨C, fun y => (le_of_eq ?_).trans (hC y (mem_univ y))⟩
    have h3 : (fun i => frameDeriv e i (fun _ : Y => q) y) = 0 :=
      funext fun i => FrameHodge.frameDeriv_constant q i y
    simp [pathDirac, h3]
  choose C hC using fun k => h1 (unit k)
  refine ⟨∑ k, |C k|, by positivity, fun φ t y => ?_⟩
  have h2 (a b : ℍ[ℝ]) : dirac he u y 0 (a + b) 0 = dirac he u y 0 a 0 + dirac he u y 0 b 0 := by
    rw [← dirac_add, add_zero]
  have h3 (c : ℝ) (a : ℍ[ℝ]) : dirac he u y 0 (c • a) 0 = c • dirac he u y 0 a 0 := by
    rw [← dirac_smul, smul_zero]
  have h4 (q : ℍ[ℝ]) : ‖dirac he u y 0 q 0‖ ≤ (∑ k, |C k|) * ‖q‖ := by
    have h5 : q = q.re • unit 0 + (q.imI • unit 1 + (q.imJ • unit 2 + q.imK • unit 3)) := by
      have h : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
      ext <;> simp [h, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    have h6 (c : ℝ) (k : Fin 4) (hc : |c| ≤ ‖q‖) : ‖c • dirac he u y 0 (unit k) 0‖ ≤
        |C k| * ‖q‖ := by
      rw [norm_smul, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul ((hC k y).trans (le_abs_self _)) hc (abs_nonneg _) (abs_nonneg _)
    have h7 : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    have h8 {c : ℝ} (hc : c ^ 2 ≤ ‖q‖ ^ 2) : |c| ≤ ‖q‖ := abs_le_of_sq_le_sq hc (norm_nonneg _)
    nth_rw 1 [h5]
    rw [h2, h2, h2, h3, h3, h3, h3, Finset.sum_mul, Fin.sum_univ_four, add_assoc, add_assoc]
    refine norm_add_le_of_le (h6 _ _ (h8 ?_)) (norm_add_le_of_le (h6 _ _ (h8 ?_))
      (norm_add_le_of_le (h6 _ _ (h8 ?_)) (h6 _ _ (h8 ?_)))) <;>
      nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have h5 : dirac he u y 0 (φ t y) (fun i => frameDeriv e i (φ t) y) =
      dirac he u y 0 (φ t y) 0 + ∑ i, imQ (Pi.single i 1) * frameDeriv e i (φ t) y := by
    rw [← add_zero (φ t y), ← zero_add fun i => frameDeriv e i (φ t) y, dirac_add]
    simp [dirac, spinorDeriv, clifford]
  have h6 (i : Fin 3) : ‖imQ (Pi.single i 1) * frameDeriv e i (φ t) y‖ =
      ‖frameDeriv e i (φ t) y‖ := by
    rw [norm_mul, norm_imQ (by simp), one_mul]
  have h7 : pathDeriv e φ t y (unit 0) = deriv (fun s => φ s y) t := by simp [pathDeriv, unit]
  have h8 (i : Fin 3) : pathDeriv e φ t y (unit i.succ) = frameDeriv e i (φ t) y := by
    fin_cases i <;> simp [pathDeriv, unit]
  have h9 : ∑ k, ‖pathDeriv e φ t y (unit k)‖ = ‖deriv (fun s => φ s y) t‖ +
      ∑ i, ‖frameDeriv e i (φ t) y‖ := by
    rw [Fin.sum_univ_succ, h7]
    simp only [h8]
  rw [pathDirac, h5, h9, Pi.zero_apply, Pi.zero_apply, star_zero, zero_mul, zero_mul, smul_zero,
    sub_zero]
  have h10 := norm_sub_le (deriv (fun s => φ s y) t) (dirac he u y 0 (φ t y) 0 +
    ∑ i, imQ (Pi.single i 1) * frameDeriv e i (φ t) y)
  have h11 := norm_add_le (dirac he u y 0 (φ t y) 0)
    (∑ i, imQ (Pi.single i 1) * frameDeriv e i (φ t) y)
  have h12 := (norm_sum_le Finset.univ fun i => imQ (Pi.single i 1) *
    frameDeriv e i (φ t) y).trans_eq (Finset.sum_congr rfl fun i _ => h6 i)
  linarith [h4 (φ t y)]

variable (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
include hn1 hv1

/-- Far from the curve the connection of the vacuum is bounded. -/
theorem IsNormalSection.exists_norm_vacuumForm_sub_le {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    (hσ : IsNormalSection he u v Ω σ P B) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ t y, c ≤ ‖σ t y‖ → ‖vacuumForm he u v σ t y - P t y‖ ≤ C := by
  obtain ⟨K, hK, hdir⟩ := exists_norm_pathDirac_le hn
  obtain ⟨L, hL⟩ := hσ.exists_norm_le []
  choose M hM using fun k => hσ.exists_norm_le [k]
  refine ⟨(c ^ 2)⁻¹ * (∑ k, 2 * (L * M k) + 2 * ((K * L + ∑ k, M k + 1 / 2 * (L * L)) * L)),
    fun t y hs => ?_⟩
  have hs0 : 0 < ‖σ t y‖ := hc.trans_le hs
  obtain ⟨hL1, hL2, -⟩ := hL t y
  change ‖σ t y‖ ≤ L at hL1
  change ‖P t y‖ ≤ L at hL2
  have hL0 : 0 ≤ L := hs0.le.trans hL1
  have hM' (k) : ‖pathDeriv e σ t y (unit k)‖ ≤ M k := (hM k t y).1
  have h1 : ‖pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y‖ ≤ ∑ k, 2 * (L * M k) := by
    refine norm_sum_le_of_le _ fun k _ => ?_
    have h2 := pathDeriv_comp (e := e) (g := fun q : ℍ[ℝ] => ‖q‖ ^ 2)
      (hσ.contMDiff.mdifferentiableAt (x := (t, y)) (by simp))
      (hasStrictFDerivAt_norm_sq _).hasFDerivAt.differentiableAt (unit k)
    have h3 : ‖unit k‖ = 1 := by
      have h : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
      fin_cases k <;> simp [h, norm_imQ]
    rw [norm_smul, h3, mul_one, h2, (hasStrictFDerivAt_norm_sq _).hasFDerivAt.fderiv]
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, Real.norm_eq_abs,
      abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hL1 (hM' k) (norm_nonneg _) hL0)) zero_le_two
  have h2 : ‖pathDirac he u P σ t y‖ ≤ K * L + ∑ k, M k + 1 / 2 * (L * L) := by
    rw [pathDirac_eq_sub 0 P]
    refine norm_sub_le_of_le ((hdir σ t y).trans (add_le_add (mul_le_mul_of_nonneg_left hL1 hK)
      (Finset.sum_le_sum fun k _ => hM' k))) ?_
    rw [Pi.zero_apply, Pi.zero_apply, sub_zero, norm_smul, norm_mul, norm_mul, norm_star,
      norm_imQ (hn1 y), mul_one, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hL2 hL1 (norm_nonneg _) hL0) (by norm_num)
  rw [vacuumForm_sub P (norm_pos_iff.1 hs0) (hn1 y), norm_smul, norm_star, norm_inv, norm_pow,
    norm_norm]
  refine mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ hc.le hs 2))
    (norm_sub_le_of_le ?_ ?_) (norm_nonneg _) (by positivity)
  · rw [norm_mul, norm_star, norm_imQ (hv1 t y), mul_one]
    exact h1
  · rw [norm_mul, norm_mul, norm_mul, norm_star, norm_imQ (hn1 y), mul_one]
    have h3 : ‖(2 : ℍ[ℝ])‖ = 2 := (Quaternion.norm_coe 2).trans abs_two
    rw [h3]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h2 hL1 (norm_nonneg _)
      ((norm_nonneg _).trans h2)) zero_le_two

variable {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ} (hf : IsProfile κ f)
include hv hκ hf

/-- **The explicit field far from the curve** is near the vacuum. -/
theorem IsNormalSection.exists_norm_sub_vacuumForm_le {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    (hσ : IsNormalSection he u v Ω σ P B) {c : ℝ} (hc : 0 < c) :
    ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ t y, c ≤ ‖σ t y‖ →
      ‖vortexForm he u v f ρ P σ t y - vacuumForm he u v σ t y‖ ≤ C / ρ ∧
      ‖vortexSpinor κ f ρ σ B t y - (ρ * √(2 * κ) / ‖σ t y‖) • σ t y‖ ≤ C / ρ := by
  obtain ⟨δ, hδ, D, hD, hdec⟩ := hf.exists_decay hκ
  obtain ⟨W, hW⟩ := hσ.exists_norm_vacuumForm_sub_le hn hn1 hv1 hc
  obtain ⟨L, hL⟩ := hσ.exists_norm_le []
  refine ⟨2 * D * |W| / (δ ^ 2 * c) + (√(2 * κ) * (2 * D) / (δ ^ 2 * c ^ 2) +
    √(κ / 2) * (4 * D ^ 2) * |L| / (δ ^ 2 * c)), max 1 c⁻¹, fun ρ hρ t y hs => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le ((le_max_left _ _).trans hρ)
  have hs0 : 0 < ‖σ t y‖ := hc.trans_le hs
  set x := ρ * ‖σ t y‖ with hx
  have hxc : c * ρ ≤ x := by
    rw [hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hs hρ0.le
  have hx1 : 1 ≤ x := by
    refine le_trans ?_ hxc
    rw [← div_le_iff₀' hc, one_div]
    exact (le_max_right _ _).trans hρ
  obtain ⟨h1, h2, h3, h4⟩ := hdec x (by positivity)
  have h5 : Real.exp (-(δ * x)) ≤ 2 / (δ ^ 2 * x ^ 2) := by
    have h6 := Real.quadratic_le_exp_of_nonneg (x := δ * x) (by positivity)
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith [show 0 ≤ δ * x by positivity]
  have hxx : c * ρ ≤ x ^ 2 := hxc.trans (by nlinarith)
  have hL0 : 0 ≤ |L| := abs_nonneg L
  constructor
  · have h6 : vortexForm he u v f ρ P σ t y - vacuumForm he u v σ t y =
        -(1 + x ^ 2 * slope f x) • (vacuumForm he u v σ t y - P t y) := by
      rw [vortexForm_eq hf hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul P]
      module
    rw [h6, norm_smul, norm_neg, Real.norm_eq_abs]
    calc |1 + x ^ 2 * slope f x| * ‖vacuumForm he u v σ t y - P t y‖
        ≤ D * (2 / (δ ^ 2 * x ^ 2)) * |W| := by
          refine mul_le_mul (h3.trans (mul_le_mul_of_nonneg_left h5 hD.le))
            ((hW t y hs).trans (le_abs_self W)) (norm_nonneg _) (by positivity)
      _ ≤ D * (2 / (δ ^ 2 * (c * ρ))) * |W| := by gcongr
      _ = 2 * D * |W| / (δ ^ 2 * c) / ρ := by field_simp
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · set a := x * Real.exp (f x) with ha
    have ha0 : 0 ≤ a := by positivity
    have h6 : vortexSpinor κ f ρ σ B t y - (ρ * √(2 * κ) / ‖σ t y‖) • σ t y =
        (ρ * √(2 * κ) * (a - 1) / ‖σ t y‖) • σ t y +
          (√(κ / 2) * (1 - a ^ 2) * Real.exp (-f x)) • B t y := by
      have h7 : ρ ^ 2 * √(2 * κ) * Real.exp (f x) = ρ * √(2 * κ) * a / ‖σ t y‖ := by
        rw [ha, hx]
        field_simp
      rw [vortexSpinor, ← hx, ← ha, h7]
      module
    have h7 : ‖(ρ * √(2 * κ) * (a - 1) / ‖σ t y‖) • σ t y‖ ≤
        √(2 * κ) * (2 * D) / (δ ^ 2 * c ^ 2) / ρ := by
      have h9 : |a - 1| ≤ D * (2 / (δ ^ 2 * (c * ρ) ^ 2)) := by
        rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
        refine le_trans (by nlinarith) ((h2.trans (mul_le_mul_of_nonneg_left h5 hD.le)).trans ?_)
        gcongr
      rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hs0.ne', Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left h9 (by positivity)).trans_eq ?_
      field_simp
    have h8 : ‖(√(κ / 2) * (1 - a ^ 2) * Real.exp (-f x)) • B t y‖ ≤
        √(κ / 2) * (4 * D ^ 2) * |L| / (δ ^ 2 * c) / ρ := by
      have h9 : (1 - a ^ 2) * Real.exp (-f x) ≤ 4 * D ^ 2 / (δ ^ 2 * (c * ρ)) := by
        calc (1 - a ^ 2) * Real.exp (-f x) ≤ D * (2 / (δ ^ 2 * x ^ 2)) * (D * (2 * x)) :=
              mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left h5 hD.le))
                (h4.trans (mul_le_mul_of_nonneg_left (by linarith) hD.le)) (Real.exp_pos _).le
                (by positivity)
          _ = 4 * D ^ 2 / (δ ^ 2 * x) := by
              field_simp
              ring
          _ ≤ _ := by gcongr
      rw [norm_smul, mul_assoc, norm_mul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (mul_nonneg h1 (Real.exp_pos _).le)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h9 (by positivity))
        ((hL t y).2.2.trans (le_abs_self L)) (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    rw [h6]
    refine (norm_add_le_of_le h7 h8).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hρ0.le

end SeibergWitten.VortexSurface
