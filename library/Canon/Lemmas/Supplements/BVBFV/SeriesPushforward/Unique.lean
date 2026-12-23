/-
The BV pushforward of a series over a Lagrangian subspace is unique.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Closed
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LagrangianUnique
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward

/-!
# Uniqueness of BV pushforwards of series

A pushforward over a Lagrangian subspace does not depend on the frame, also if the subspace has
oddly many even coordinates and the pushforward is a half-integral power of `ħ` times a series.

## Main results

* `Supplements.SeriesPushforward.eq_of_isSeriesPushforward`: pushforwards are unique.
* `Supplements.SeriesPushforward.mem_of_isSeriesPushforward`: pushforwards are formal functions.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.SeriesPushforward

open BVBFV QuantisationTheory.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
  {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
  {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
  {Φ Φ' : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing} {p : ℕ}

/-- **Pushforwards over a Lagrangian subspace are unique**, with the same power of `√ħ`, for
functions whose constant does not vanish at order zero. -/
theorem eq_of_isSeriesPushforward (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
    (h : IsSeriesPushforward n aPart deg deg' M L F Φ p)
    (h' : IsSeriesPushforward n aPart deg deg' M L F Φ' p) : Φ = Φ' := by
  obtain ⟨hF, hM, m, de, e, f, σ, q, g, z, d, Ψ, hL, hpar, hq, hg, hg2, hgeq, hc, hΨ, rfl⟩ := h
  obtain ⟨-, -, m', de', e', f', σ', q', g', z', d', Ψ', hL', hpar', hq', -, hg2', hgeq', hc', hΨ',
    rfl⟩ := h'
  rw [comap_frameMap M _ _ hF, exponential_quadraticExponent] at hgeq hgeq'
  obtain ⟨rfl, hz⟩ := Supplements.eq_of_isLagrangianFrame hF h0 hL hL' hpar hpar' hq
    (fun r s => (hq' r s).2) q'.det_ne_zero hg hg2 hg2' hgeq hgeq' (isSeriesExpectation_iff.1 hΨ)
    (isSeriesExpectation_iff.1 hΨ')
  have h1 := ((gaussianIntegral_mul_eq_iff hq q.det_ne_zero
    (frameBerezinian_pos hM.1 hL.2.1 hL.2.2.2.2 hpar)).1 hc).2.trans (hz.trans
      ((gaussianIntegral_mul_eq_iff hq' q'.det_ne_zero
        (frameBerezinian_pos hM.1 hL'.2.1 hL'.2.2.2.2 hpar')).1 hc').2.symm)
  congr 2
  obtain rfl | hz' := eq_or_ne z' 0
  · rw [map_zero, HahnSeries.single_eq_zero_iff] at h1
    rw [h1, hbarMonomial_zero, hbarMonomial_zero]
  · obtain ⟨hd, rfl⟩ := (single_eq_single_iff hz').1 h1
    rw [add_right_cancel hd]

/-- **Formal functions are pushed forward to formal functions.** -/
theorem mem_of_isSeriesPushforward (h : IsSeriesPushforward n aPart deg deg' M L F Φ p) :
    Φ ∈ formalFunctions _ StateRing := by
  obtain ⟨-, -, m, de, e, f, σ, q, g, z, d, Ψ, -, -, -, hg, -, -, -, hΨ, rfl⟩ := h
  exact Submodule.smul_mem _ _ (mem_of_isSeriesExpectation hg (isSeriesExpectation_iff.1 hΨ))

end Supplements.SeriesPushforward
