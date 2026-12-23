/-
The polynomials of an end with many sheets change slowly.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.PotentialSize
import Canon.Lemmas.SeibergWitten.VortexEnd.Basic
import Mathlib.Analysis.Complex.Liouville

/-!
# The polynomials of an end with many sheets

The sheets of a holomorphic curve over a cylinder are holomorphic and tend to zero, hence so do
their derivatives.  Therefore the polynomial with these zeros changes slowly in comparison with the
size of the vortex.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.exists_norm_deriv_le`: the derivative of the polynomial.
-/

open Complex Filter Metric Polynomial SeibergWitten.PlaneVortex Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- The derivatives of the sheets tend to zero. -/
theorem IsSheets.exists_norm_deriv_sheet_le (ha : IsSheets τ φ S a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S', S ≤ S' ∧ ∀ i b, S' < b.re → ‖deriv (a i) b‖ ≤ δ := by
  have h1 : ∀ᶠ b in comap re atTop, ∀ i, ‖a i b‖ < δ := eventually_all.2 fun i =>
    (tendsto_zero_iff_norm_tendsto_zero.1 (ha.tendsto i)).eventually_lt_const hδ
  obtain ⟨s, -, h2⟩ := (atTop_basis.comap re).eventually_iff.1 h1
  refine ⟨max S s + 1, by linarith [le_max_left S s], fun i b hb => ?_⟩
  have h3 (c : ℂ) (hc : c ∈ closedBall b 1) : max S s < c.re := by
    have h4 := (abs_le.1 ((abs_re_le_norm (c - b)).trans (mem_closedBall_iff_norm.1 hc))).1
    rw [sub_re] at h4
    linarith
  have h4 := norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
    (DifferentiableOn.diffContOnCl_ball (U := {b | S < b.re}) (ha.differentiableOn i)
      fun c hc => (le_max_left S s).trans_lt (h3 c hc))
    fun c hc => (h2 ((le_max_right S s).trans (h3 c (sphere_subset_closedBall hc)).le) i).le
  rwa [div_one] at h4

/-- **The polynomials change slowly** far out on the end. -/
theorem IsSheets.exists_norm_deriv_le (ha : IsSheets τ φ S a) (hκ : 0 < κ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S', S ≤ S' ∧ ∀ ρ b z, 0 < ρ → S' < b.re →
      ‖deriv (fun c => (sheetPolynomial ρ a c).eval z) b‖ *
        Real.exp (potential κ (sheetPolynomial ρ a b) z) ≤ δ * ρ := by
  obtain ⟨K, hK⟩ := exists_exp_potential_le hκ m
  have hK0 : 0 ≤ K := (by positivity : (0 : ℝ) ≤ _).trans (hK 0 0).2
  obtain ⟨S', hS, hd⟩ := ha.exists_norm_deriv_sheet_le (δ := δ / (m * K + 1)) (by positivity)
  refine ⟨S', hS, fun ρ b z hρ hb => ?_⟩
  have h1 (i : Fin m) : HasDerivAt (fun c => z - ρ * a i c) (-(ρ * deriv (a i) b)) b :=
    ((((ha.differentiableOn i).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
      (hS.trans_lt hb))).hasDerivAt.const_mul _).const_sub z)
  have h2 : HasDerivAt (fun c => (sheetPolynomial ρ a c).eval z)
      (∑ i, (∏ j ∈ Finset.univ.erase i, (z - ρ * a j b)) • (-(ρ * deriv (a i) b))) b := by
    simpa only [sheetPolynomial, eval_prod, eval_sub, eval_X, eval_C] using
      HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h1 i
  have h3 (i : Fin m) : ‖∏ j ∈ Finset.univ.erase i, (z - ρ * a j b)‖ *
      Real.exp (potential κ (sheetPolynomial ρ a b) z) ≤ K := by
    refine le_trans ?_ (hK (fun i => ρ * a i b) z).2
    rw [mul_comm, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc ∏ j ∈ Finset.univ.erase i, ‖z - ρ * a j b‖
        ≤ ∏ j ∈ Finset.univ.erase i, (1 + ‖z - ρ * a j b‖) :=
          Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => by linarith
      _ ≤ ∏ j, (1 + ‖z - ρ * a j b‖) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          exact le_mul_of_one_le_left (Finset.prod_nonneg fun j _ => by positivity)
            (by linarith [norm_nonneg (z - ρ * a i b)])
  rw [h2.deriv]
  calc _ ≤ (∑ i, ‖∏ j ∈ Finset.univ.erase i, (z - ρ * a j b)‖ * (ρ * (δ / (m * K + 1)))) *
        Real.exp (potential κ (sheetPolynomial ρ a b) z) := by
        refine mul_le_mul_of_nonneg_right (norm_sum_le_of_le _ fun i _ => ?_) (Real.exp_pos _).le
        rw [norm_smul, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
        gcongr
        exact hd i b hb
    _ = ∑ i, (‖∏ j ∈ Finset.univ.erase i, (z - ρ * a j b)‖ *
        Real.exp (potential κ (sheetPolynomial ρ a b) z)) * (ρ * (δ / (m * K + 1))) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ _i : Fin m, K * (ρ * (δ / (m * K + 1))) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h3 i) (by positivity)
    _ = m * K / (m * K + 1) * (δ * ρ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ δ * ρ := mul_le_of_le_one_left (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))

end SeibergWitten.VortexEnd
