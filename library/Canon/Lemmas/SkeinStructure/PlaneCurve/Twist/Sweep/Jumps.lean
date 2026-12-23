/-
The two sides of a jump.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Invariance

/-!
# The two sides of a jump

At an even index the Euler characteristic of the good chains is the one at both neighbours.

## Main results

* `SkeinStructure.PlaneCurve.subspaceChi_goodChains_succ`,
  `SkeinStructure.PlaneCurve.subspaceChi_goodChains_pred`.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {μ : YoungDiagram} {D j l : ℕ}

/-- The good chains at a neighbour of an even index have the Euler characteristic of those there. -/
theorem subspaceChi_goodChains_neighbour (hf : f.Monic) (hn : 0 < f.natDegree)
    (hμ : μ.cells.card = f.natDegree) (hdiv : ∀ q, 0 < q → q ≤ 2 * f.natDegree → 2 * q ∣ D)
    {J J₁ : ℕ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hJ : 2 ∣ J) (hJD : J < D) (hJ₁ : J₁ ≤ D)
    (hJJ : (J₁ : ℤ) = J - σ) :
    subspaceChi (goodChains f μ D J₁ l) = subspaceChi (goodChains f μ D J l) := by
  have hord : KeepsOrder f.natDegree D J σ := keepsOrder_of_dvd hdiv hJ hσ
  have hD : 0 < D := by omega
  have hnD : f.natDegree ≤ D :=
    (Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_of_dvd hD (hdiv _ hn (by omega)))
  exact subspaceChi_goodChains_sweep hf hn hμ hσ hJD hord hJ₁ hJJ hnD

/-- The good chains just after an even index. -/
theorem subspaceChi_goodChains_succ (hf : f.Monic) (hn : 0 < f.natDegree)
    (hμ : μ.cells.card = f.natDegree)
    (hD : ∀ q, 0 < q → q ≤ 2 * f.natDegree → 2 * q ∣ D) (hj : 2 ∣ j) (hjD : j + 1 < D) :
    subspaceChi (goodChains f μ D (j + 1) l) = subspaceChi (goodChains f μ D j l) :=
  subspaceChi_goodChains_neighbour hf hn hμ hD (σ := -1) (Or.inr rfl) hj (by omega) hjD.le
    (by push_cast; ring)

/-- The good chains just before an even index. -/
theorem subspaceChi_goodChains_pred (hf : f.Monic) (hn : 0 < f.natDegree)
    (hμ : μ.cells.card = f.natDegree)
    (hD : ∀ q, 0 < q → q ≤ 2 * f.natDegree → 2 * q ∣ D) (hj : ¬2 ∣ j) (hjD : j + 1 < D) :
    subspaceChi (goodChains f μ D j l) = subspaceChi (goodChains f μ D (j + 1) l) :=
  subspaceChi_goodChains_neighbour hf hn hμ hD (σ := 1) (Or.inl rfl) (by omega) hjD (by omega)
    (by push_cast; ring)

end SkeinStructure.PlaneCurve

end
