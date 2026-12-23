/-
The twist theorem for the series of symmetric functions.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.ContentSum
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.SeriesAlgebra
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.LastSum
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Homogeneous
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Start.Coefficient
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Jumps

/-!
# The twist theorem

Along the chains at `t = j / D` the Euler number of the good chains does not change; at the two
ends it is the Schur coefficient of the series of the twist and, shifted by the twist exponent,
that of the series of the polynomial.

## Main statements

* `SkeinStructure.PlaneCurve.schurSeries_twistPoly`: the twist multiplies each Schur coefficient
  by a power of `Q`.
* `SkeinStructure.PlaneCurve.twistSeries_symSeries`: the same for the series.
-/

open Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable (f : Polynomial (PowerSeries ℂ)) (μ : YoungDiagram)

/-- **The twist theorem.** The Schur coefficient at `μ` of the series of the twisted polynomial
is that of the series of `f` times the power of `Q` with exponent `n.choose 2 - contentSum μ`. -/
theorem schurSeries_twistPoly (hf : f.Monic) (hμ : μ.cells.card = f.natDegree) :
    schurSeries μ (symSeries (twistPoly f)) =
      PowerSeries.X ^ (((f.natDegree.choose 2 : ℕ) : ℤ) - μ.contentSum).toNat *
        schurSeries μ (symSeries f) := by
  rcases Nat.eq_zero_or_pos f.natDegree with hn | hn
  · obtain rfl : f = 1 := hf.natDegree_eq_zero.1 hn
    have hc : μ.cells = ∅ := Finset.card_eq_zero.1 (hμ.trans hn)
    simp [twistPoly, YoungDiagram.contentSum, hc]
  set D := 2 * (2 * f.natDegree + 2).factorial with hD
  have hdvd : ∀ q, 0 < q → q ≤ 2 * f.natDegree → 2 * q ∣ D := fun q hq hle =>
    Nat.mul_dvd_mul_left 2 (Nat.dvd_factorial hq (by omega))
  have hle : 2 * f.natDegree + 2 ≤ D := by
    have := Nat.self_le_factorial (2 * f.natDegree + 2)
    omega
  ext l
  have hchain : ∀ j < D,
      subspaceChi (goodChains f μ D j l) = subspaceChi (goodChains f μ D 0 l) := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      rw [← ih (by omega)]
      rcases Decidable.em (2 ∣ j) with h | h
      · exact subspaceChi_goodChains_succ hf hn hμ hdvd h hj
      · exact (subspaceChi_goodChains_pred hf hn hμ hdvd h hj).symm
  have hc : μ.contentSum ≤ (f.natDegree.choose 2 : ℕ) := hμ ▸ contentSum_le μ
  have hs : schurSign μ * schurSign μ = 1 := by
    rw [schurSign, ← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [coeff_schurSeries_twistPoly hf hn hμ D l (by omega), ← hchain (D - 1) (by omega),
    subspaceChi_goodChains_last hf hn hμ D l hle, PowerSeries.coeff_X_pow_mul']
  split_ifs with h h' h'
  · rw [← mul_assoc, hs, one_mul]
    congr 2
    omega
  · omega
  · omega
  · rw [mul_zero]

/-- The twist of the series of a polynomial is the series of the twisted polynomial. -/
theorem twistSeries_symSeries (hf : f.Monic) :
    symSeries (twistPoly f) = twistSeries (symSeries f) := by
  refine ext_schurSeries fun μ => ?_
  rw [schurSeries_twistSeries]
  by_cases hμ : μ.cells.card = f.natDegree
  · rw [schurSeries_twistPoly f μ hf hμ, twistExponent, hμ]
  · have hz : ∀ g : Polynomial (PowerSeries ℂ), g.Monic → g.natDegree = f.natDegree →
        schurSeries μ (symSeries g) = 0 := fun g hg hd => PowerSeries.ext fun l => by
      rw [schurSeries, PowerSeries.coeff_mk, repr_coeff_symSeries_eq_zero g hg l μ (hd ▸ hμ),
        map_zero]
    rw [twistPoly, hz _ ((monic_scaleRoots_iff _).2 hf) (natDegree_scaleRoots f _), hz f hf rfl,
      mul_zero]

end SkeinStructure.PlaneCurve

end
