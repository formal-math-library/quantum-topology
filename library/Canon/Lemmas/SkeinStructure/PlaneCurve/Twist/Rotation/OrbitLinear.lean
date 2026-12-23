/-
Orbit series are linear in the series of symmetric functions.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.StableCuts
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.TypeLinear

/-!
# Orbit series and the series of symmetric functions

An invariant function of a nilpotent pair is a combination of the Euler characteristics of the
cuts of given types, and the series of these are linear in the series of symmetric functions.

## Main results

* `SkeinStructure.PlaneCurve.exists_orbitSeries_eq`
-/

open Set Module Polynomial
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- **The orbit series are linear in the series of symmetric functions.** -/
theorem exists_orbitSeries_eq (n : ℕ) (φ : ∀ d : ℕ, End ℂ (Fin d → ℂ) → Dual ℂ (Fin d → ℂ) → ℤ)
    (hφ : ∀ d (e : (Fin d → ℂ) ≃ₗ[ℂ] Fin d → ℂ) a η,
      φ d (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap) = φ d a η) :
    ∃ c : YoungDiagram →₀ PowerSeries ℤ, ∀ W : Polynomial (PowerSeries ℂ), W.Monic →
      W.map PowerSeries.constantCoeff = Polynomial.X ^ n →
      orbitSeries φ W = c.sum fun μ r => r * schurSeries μ (symSeries W) := by
  obtain ⟨c, hc⟩ := exists_coeff_typeCut n (φ n) (hφ n)
  choose k hk using exists_typeCutSet_inter_finrank_eq n
  choose C hC using fun xy : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ =>
    exists_orbitSeries_typeCut_eq n (k xy.1) xy.1 xy.2
  refine ⟨c.sum fun xy r => PowerSeries.C r • C xy, fun W hW h0 => ?_⟩
  have hn : W.natDegree = n := by
    rw [← hW.natDegree_map PowerSeries.constantCoeff, h0, natDegree_X_pow]
  subst hn
  ext l
  obtain ⟨N, m, a, η, hchar, hsum⟩ := exists_coeff_orbitSeries_eq_sum W hW l
  have hnil : ∀ i, IsNilpotent (a i) := fun i =>
    ⟨W.natDegree, by simpa [hchar i, h0] using LinearMap.aeval_self_charpoly (a i)⟩
  rw [hsum φ hφ, Finsupp.sum_sum_index (by simp) (by intros; rw [add_mul]), map_finsuppSum]
  calc ∑ i, m i • φ W.natDegree (a i) (η i)
      = ∑ i, ∑ xy ∈ c.support, c xy * (m i • subspaceChi (typeCutSet (a i) (η i) xy.1 xy.2 ∩
          {U | finrank ℂ U = k xy.1})) := Finset.sum_congr rfl fun i _ => by
        rw [hc _ _ (hnil i), Finsupp.sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun xy _ => by rw [hk xy.1 _ _ _ (hnil i), mul_smul_comm]
    _ = ∑ xy ∈ c.support, c xy * PowerSeries.coeff l
          ((C xy).sum fun μ r => r * schurSeries μ (symSeries W)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xy _ => ?_
        rw [← hC xy W hW h0, hsum _ fun d e a η => subspaceChi_typeCutSet_inter_conj e a η _ _
          (· = k xy.1), Finset.mul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun xy _ => ?_
        dsimp only
        rw [Finsupp.sum_smul_index' (by simp)]
        simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum, PowerSeries.coeff_C_mul]

end SkeinStructure.PlaneCurve

end
