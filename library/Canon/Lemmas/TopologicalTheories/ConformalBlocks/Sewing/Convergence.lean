/-
Formal forms killed by an analytic family, with an equation in the parameter, converge.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.Pairing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.RegularSingular
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Convergence of formal forms

Let the functions of the parameter be those analytic on a disc, and let a form with values in
formal series converge on a disc.  Times `t ^ a` its sum has the derivative which the equation
`(D + a) F_D = [t ^ D] G` prescribes.

## Main definitions

* `FarTopology.ConformalBlocks.analyticFunctions`, with `taylorHom`: the ring and its expansion.

## Main results

* `FarTopology.ConformalBlocks.hasDerivAt_rpow_mul_sum`.
-/

noncomputable section

open scoped TensorProduct Topology
open CFT LieAlgebra LieAlgebra.AffineLaurent Submodule TopologicalRecursion Filter

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

attribute [local instance] parameterCommRing

/-- The functions analytic on the disc of radius `r`. -/
def analyticFunctions (r : ℝ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f (Metric.ball 0 r)}
  mul_mem' hf hg := hf.mul hg
  add_mem' hf hg := hf.add hg
  algebraMap_mem' _ := analyticOnNhd_const

variable {r₀ : ℝ} (hr₀ : 0 < r₀)

include hr₀ in
/-- A function of the ring is analytic at zero. -/
theorem analyticAt_zero (f : analyticFunctions r₀) : AnalyticAt ℂ f.1 0 :=
  f.2 0 (Metric.mem_ball_self hr₀)

/-- The Taylor expansion at zero, a map of algebras. -/
def taylorHom : analyticFunctions r₀ →ₐ[ℂ] PowerSeries ℂ where
  toFun f := taylorSeries f.1
  map_one' := (taylorSeries_const 1).trans (map_one _)
  map_mul' f g := taylorSeries_mul (analyticAt_zero hr₀ f) (analyticAt_zero hr₀ g)
  map_zero' := (taylorSeries_const 0).trans (map_zero _)
  map_add' f g := taylorSeries_add (analyticAt_zero hr₀ f) (analyticAt_zero hr₀ g)
  commutes' c := taylorSeries_const c

@[simp]
theorem taylorHom_apply (f : analyticFunctions r₀) : taylorHom hr₀ f = taylorSeries f.1 := rfl

/-- A formal series sums to a value at a point. -/
theorem hasSum_taylorSeries_of_analyticOnNhd {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    HasSum (fun n => PowerSeries.coeff n (taylorSeries f) * z ^ n) (f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball (fun w hw => (hf w hw).differentiableAt
    |>.differentiableWithinAt) hz).congr_fun fun n => ?_
  simp [taylorSeries, div_eq_inv_mul]
  ring

/-- Sums of series at a point multiply. -/
theorem hasSum_mul_series {A B : PowerSeries ℂ} {z a b : ℂ}
    (hA : HasSum (fun n => PowerSeries.coeff n A * z ^ n) a)
    (hB : HasSum (fun n => PowerSeries.coeff n B * z ^ n) b) :
    HasSum (fun n => PowerSeries.coeff n (A * B) * z ^ n) (a * b) := by
  have h : ∀ n, PowerSeries.coeff n (A * B) * z ^ n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (PowerSeries.coeff p.1 A * z ^ p.1) * (PowerSeries.coeff p.2 B * z ^ p.2) := fun n => by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_mul_mul_comm, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
  simp only [h]
  rw [← hA.tsum_eq, ← hB.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    hA.summable.norm hB.summable.norm]
  exact ((summable_norm_sum_mul_antidiagonal_of_summable_norm hA.summable.norm
    hB.summable.norm).of_norm).hasSum

/-- The coefficients of a series which sums at a point are geometrically bounded. -/
theorem exists_norm_coeff_le {A : PowerSeries ℂ} {ρ : ℝ} (hρ : 0 < ρ) {a : ℂ}
    (hA : HasSum (fun n => PowerSeries.coeff n A * (ρ : ℂ) ^ n) a) :
    ∃ M, 0 ≤ M ∧ ∀ n, ‖PowerSeries.coeff n A‖ ≤ M * ρ⁻¹ ^ n := by
  refine ⟨∑' n, ‖PowerSeries.coeff n A * (ρ : ℂ) ^ n‖, tsum_nonneg fun n => norm_nonneg _,
    fun n => ?_⟩
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hρ n)]
  refine le_of_eq_of_le ?_ (hA.summable.norm.le_tsum n fun j _ => norm_nonneg _)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {κ : LinearMap.BilinForm ℂ g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {ρ : ∀ i, LevelModule hκ hκs ℓ (H i)} (hsm : ∀ i, IsSmoothModule (ρ i))
  {φ : (⨂[ℂ] i, H i) →ₗ[ℂ] PowerSeries ℂ}

variable {E : Set (seriesFamilies (analyticFunctions r₀) ι)}

omit [Fintype ι] [DecidableEq ι] in
/-- The derivative of `t ^ a` times the sum of a convergent form at a fixed tensor. -/
theorem hasDerivAt_rpow_mul_sum {r : ℝ} {Φ : ℂ → Module.Dual ℂ (⨂[ℂ] i, H i)}
    (hΦ : ∀ v, ∀ z ∈ Metric.ball (0 : ℂ) r,
      HasSum (fun D => PowerSeries.coeff D (φ v) * z ^ D) (Φ z v))
    (v : ⨂[ℂ] i, H i) {t : ℝ} (ht : 0 < t) (htr : t < r) (a : ℝ) {b : ℂ}
    (hb : HasSum (fun D : ℕ => ((D : ℂ) + a) * PowerSeries.coeff D (φ v) * (t : ℂ) ^ D) b) :
    HasDerivAt (fun s : ℝ => ((s ^ a : ℝ) : ℂ) * Φ s v) (((t ^ (a - 1) : ℝ) : ℂ) * b) t := by
  obtain ⟨ρ', htρ, hρr⟩ := exists_between htr
  have hρ' : 0 < ρ' := ht.trans htρ
  have hmem : ∀ s : ℝ, 0 ≤ s → s < r → (s : ℂ) ∈ Metric.ball (0 : ℂ) r := fun s hs hsr => by
    rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hs]
  obtain ⟨M, -, hM⟩ := exists_norm_coeff_le hρ' (hΦ v _ (hmem _ hρ'.le hρr))
  have h := hasDerivAt_rpow_smul_powerSeries (c := fun D => PowerSeries.coeff D (φ v)) hM ht
    (by rwa [abs_of_pos (inv_pos.2 hρ'), ← div_eq_mul_inv, div_lt_one hρ']) a
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [smul_eq_mul, ← hb.tsum_eq]
    congr 1
    exact tsum_congr fun D => by simp only [smul_eq_mul]; exact mul_comm _ _
  · filter_upwards [Ioo_mem_nhds ht htr] with s hs
    rw [smul_eq_mul, ← (hΦ v _ (hmem s hs.1.le hs.2)).tsum_eq]
    congr 1
    exact tsum_congr fun D => by rw [smul_eq_mul, mul_comm]

end FarTopology.ConformalBlocks
