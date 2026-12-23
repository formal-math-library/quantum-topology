/-
Limits of curves extended over the points of concentration.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Local.Limit
import Canon.Lemmas.Symplectic.GromovCompactness.Puncture.Extend

/-!
# Limits of curves

The limit of a subsequence off the points of concentration has finite energy, so it extends over
them to a curve on the whole open set.

## Main results

* `IsCurveSetting.exists_subseq_limit`: the subsequence, the limit on the whole set, the masses.
-/

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **Limits of curves.**  Curves on open sets exhausting `D`, of converging structures and of
energy at most `A`, have a subsequence that converges with all derivatives off finitely many
points to a curve on the whole of `D` of energy at most `A`; at each of the points at least the
quantum concentrates. -/
theorem IsCurveSetting.exists_subseq_limit [FiniteDimensional ℝ W] (h : IsCurveSetting L e Ω J) :
    ∃ ħ > 0, ∀ (S : Set (ℝ × ℝ)), IsCurveSide S → ∀ (κ : ℕ → ℕ), Tendsto κ atTop atTop →
      ∀ (D : Set (ℝ × ℝ)), IsOpen D → ∀ (D' : ℕ → Set (ℝ × ℝ)) (v : ℕ → ℝ × ℝ → X),
      (∀ n, IsHolomorphicOn L (J (some (κ n))) S (D' n) (v n)) →
      (∀ z ∈ D ∩ S, ∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ D' n) →
      ∀ A : ℝ, (∀ n, energyOn Ω e S (v n) (D' n) ≤ ENNReal.ofReal A) →
      ∃ (ψ : ℕ → ℕ) (B : Finset (ℝ × ℝ)) (w : ℝ × ℝ → X), StrictMono ψ ∧ ↑B ⊆ D ∩ S ∧
        IsHolomorphicOn L (J none) S D w ∧
        TendstoSmoothlyOn e S (D \ ↑B) (fun n => v (ψ n)) w ∧
        energyOn Ω e S w D ≤ ENNReal.ofReal A ∧
        ∀ z ∈ B, ∃ m ≥ ħ, HasMassAt Ω e S (fun n => v (ψ n)) z m := by
  obtain ⟨ħ, hħ, hmain⟩ := h.exists_subseq_puncturedLimit
  refine ⟨ħ, hħ, fun S hS κ hκ D hD D' v hv hexh A hA => ?_⟩
  obtain ⟨ψ, B, w, hψ, hBS, hw, hconv, hE, hm⟩ := hmain S hS κ hκ D hD D' v hv hexh A hA
  obtain ⟨w', hw', hww'⟩ := h.exists_extend_finset hS hD hBS hw
    (hE.trans_lt ENNReal.ofReal_lt_top).ne
  have heq : EqOn w' w (S \ ↑B) := fun z hz => hww' hz.2
  refine ⟨ψ, B, w', hψ, hBS, hw', hconv.congr_compl disjoint_sdiff_left heq, ?_, hm⟩
  rwa [energyOn_congr_compl hS.isSideSet.isClosed.measurableSet hD.measurableSet heq]

end Symplectic.GromovCompactness
