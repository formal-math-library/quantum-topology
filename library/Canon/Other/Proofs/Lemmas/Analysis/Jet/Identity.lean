import Canon.Other.Proofs.Lemmas.Analysis.Jet
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Order

/-!
# The identity theorem for jets

The Taylor coefficients of a power series are its coefficients, and two functions holomorphic on a
connected open set containing zero are equal there when their Taylor coefficients at zero agree, so
when all their jets at zero agree.
-/

noncomputable section

open Filter Topology

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

namespace Canon.Jet

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {U : Set ℂ}
  {f g : ℂ → 𝔸}

/-- Functions holomorphic on a connected open neighbourhood of zero with equal Taylor coefficients
at zero are equal. -/
theorem eqOn_of_taylor_eq (hU : IsOpen U) (hU' : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (h : ∀ k, taylor f k = taylor g k) : Set.EqOn f g U := by
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU) hU' h0 ?_
  have hd : AnalyticAt ℂ (fun z => f z - g z) 0 :=
    (hf.analyticAt (hU.mem_nhds h0)).sub (hg.analyticAt (hU.mem_nhds h0))
  have hk : ∀ k, iteratedDeriv k (fun z => f z - g z) 0 = 0 := fun k => by
    have hk := h k
    rw [taylor, taylor, (smul_right_injective 𝔸
      (inv_ne_zero (Nat.cast_ne_zero.2 k.factorial_ne_zero) : (k.factorial : ℂ)⁻¹ ≠ 0)).eq_iff]
      at hk
    rw [iteratedDeriv_fun_sub (hf.analyticAt (hU.mem_nhds h0)).contDiffAt
      (hg.analyticAt (hU.mem_nhds h0)).contDiffAt, hk, sub_self]
  filter_upwards [analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hd).2 fun i _ => hk i)] with z hz
  exact sub_eq_zero.1 hz

/-- Functions holomorphic on a connected open neighbourhood of zero with equal jets at zero are
equal. -/
theorem eqOn_of_jet_eq (hU : IsOpen U) (hU' : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (h : ∀ n, jet n f = jet n g) : Set.EqOn f g U := by
  refine eqOn_of_taylor_eq hU hU' h0 hf hg fun k => ?_
  have e := congrFun (congrFun (h (k + 1)) 0) (Fin.last k)
  simpa [jet_apply] using e

/-- Taylor coefficients commute with continuous linear maps. -/
theorem taylor_clm {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] (L : 𝔸 →L[ℂ] 𝔹) {f : ℂ → 𝔸}
    (hf : AnalyticAt ℂ f 0) (k : ℕ) : taylor (fun z => L (f z)) k = L (taylor f k) := by
  rw [taylor, taylor, map_smul, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  congr 1
  exact congrArg (fun M => M fun _ : Fin k => (1 : ℂ))
    (L.iteratedFDeriv_comp_left (hf.contDiffAt (n := k)) le_rfl)

/-- The Taylor coefficients at zero of a power series are its coefficients. -/
theorem taylor_tsum_pow_smul {a : ℕ → 𝔸} (ha : Summable fun m => ‖a m‖) (k : ℕ) :
    taylor (fun z : ℂ => ∑' m, z ^ m • a m) k = a k := by
  refine (hasSum_taylor (F := fun m (z : ℂ) => z ^ m • a m) one_pos ha
    (fun m => (differentiableOn_id.pow m).smul_const (a m)) (fun m z hz => ?_) k).unique ?_
  · rw [norm_smul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le)
  · have e : ∀ m, taylor (fun z : ℂ => z ^ m • a m) k = if m = k then a m else 0 := fun m => by
      rw [taylor_smul_const (f := fun z => z ^ m) (analyticAt_id.pow m), taylor, iteratedDeriv_pow]
      rcases lt_trichotomy m k with h | rfl | h
      · simp [Nat.descFactorial_eq_zero_iff_lt.2 h, h.ne]
      · simp [Nat.descFactorial_self, Nat.factorial_ne_zero]
      · simp [zero_pow (Nat.sub_ne_zero_of_lt h), h.ne']
    simp only [e]
    convert hasSum_ite_eq k (a k) using 2 with m
    split_ifs with h <;> simp [h]

end Canon.Jet
