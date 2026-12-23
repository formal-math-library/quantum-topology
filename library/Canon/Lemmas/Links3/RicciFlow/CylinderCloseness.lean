/-
Closeness to the round cylinder in its coordinates.
-/
import Canon.Lemmas.Links3.RicciFlow.CylinderNorm
import Canon.Published3.RicciFlow.CylinderCloseness

/-!
# Closeness to the round cylinder in coordinates

A metric is close to the round cylinder with its covariant derivatives up to an order exactly when
its derivatives in coordinates up to this order are close to those of the cylinder, in the norms
that the homotheties preserve. The two errors are comparable, with a constant that depends on the
dimension and the order only.

* `Published3.RicciFlow.exists_norm_iteratedFDeriv_le`
* `Published3.RicciFlow.exists_isCloseToCylinder`
-/

open Finset

namespace Published3.RicciFlow

/-- Where a metric is close to the round cylinder, its derivatives in coordinates are close to those
of the cylinder. -/
theorem exists_norm_iteratedFDeriv_le (n k : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) U ε,
      IsCloseToCylinder g U k ε → ∀ y ∈ U, y ≠ 0 → ∀ j ≤ k,
        ‖y‖ ^ (j + 2) * ‖iteratedFDeriv ℝ j (fun z => g z - roundCylinder z) y‖ ≤ C * ε := by
  obtain ⟨C, hC0, hC⟩ := exists_scaledJetNorm_le_sqrt_tensorNormSq n k
  refine ⟨C * (k + 1), by positivity, fun g U ε h y hy h0 j hj => ?_⟩
  obtain ⟨h1, h2⟩ := h y hy h0
  have h3 := hC (fun z => g z - roundCylinder z) _ (fun _ _ => rfl) y h0
    (h1.sub ((_root_.Riemannian.Neck.isMetricOn_cylinder.contDiffAt h0).of_le
      (by exact_mod_cast le_top)))
  refine (single_le_sum (f := fun i => ‖y‖ ^ (i + 2) *
    ‖iteratedFDeriv ℝ i (fun z => g z - roundCylinder z) y‖) (fun i _ => by positivity)
      (mem_range.2 (Nat.lt_succ_of_le hj))).trans (h3.trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  exact (sum_le_card_nsmul _ _ ε fun i hi => h2 i (Nat.lt_succ_iff.1 (mem_range.1 hi))).trans_eq
    (by simp)

/-- Where the derivatives of a metric in coordinates are close to those of the round cylinder, the
metric is close to the cylinder. -/
theorem exists_isCloseToCylinder (n k : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) U ε,
      (∀ y ∈ U, y ≠ 0 → ContDiffAt ℝ k g y ∧ ∀ j ≤ k,
        ‖y‖ ^ (j + 2) * ‖iteratedFDeriv ℝ j (fun z => g z - roundCylinder z) y‖ ≤ ε) →
      IsCloseToCylinder g U k (C * ε) := by
  choose C hC0 hC using exists_sqrt_tensorNormSq_le_scaledJetNorm n
  refine ⟨(∑ j ∈ range (k + 1), C j) * (k + 1), mul_nonneg (sum_nonneg fun j _ => hC0 j)
    (by positivity), fun g U ε h y hy h0 => ⟨(h y hy h0).1, fun j hj => ?_⟩⟩
  obtain ⟨h1, h2⟩ := h y hy h0
  have hε : 0 ≤ ε := (by positivity : (0 : ℝ) ≤ _).trans (h2 0 (Nat.zero_le k))
  refine (hC j (fun z => g z - roundCylinder z) _ (fun _ _ => rfl) y h0
    ((h1.sub ((_root_.Riemannian.Neck.isMetricOn_cylinder.contDiffAt h0).of_le
      (by exact_mod_cast le_top))).of_le (by exact_mod_cast hj))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul (single_le_sum (fun i _ => hC0 i) (mem_range.2 (Nat.lt_succ_of_le hj))) ?_
    (sum_nonneg fun i _ => by positivity) (sum_nonneg fun i _ => hC0 i)
  refine (sum_le_card_nsmul _ _ ε fun i hi =>
    h2 i ((Nat.lt_succ_iff.1 (mem_range.1 hi)).trans hj)).trans ?_
  rw [card_range, nsmul_eq_mul]
  gcongr
  exact_mod_cast Nat.succ_le_succ hj

end Published3.RicciFlow
