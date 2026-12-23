/-
The sequences at the points of concentration of a root limit.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Datum

/-!
# The sequences at the points of a root limit

Translated to a point of concentration of a root limit, the readings have one point of
concentration, on the half plane for a point of the edge and on the plane otherwise.

## Main results

* `IsRootLimit.exists_isBubbleSeq`: the sequence at a point.
* `IsRootLimit.eventually_half_quantum_le`: small squares about a point carry half a quantum.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {ħ : ℝ} {κ : ℕ → ℕ} {F : ℕ → OnePoint ℂ → X} {E₀ : ℕ → ℝ} {C : ℝ} {w w' : ℝ × ℝ → X}
  {B : Finset (ℝ × ℝ)} {mass : ℝ × ℝ → ℝ}

/-- Every square about a point of a root limit eventually carries half a quantum. -/
theorem IsRootLimit.eventually_half_quantum_le (h : IsRootLimit L e Ω (J none) ħ F E₀ w w' B mass)
    (hF : IsDiscSequence L e Ω J κ F E₀ C) (hħ : 0 < ħ) {z : ℝ × ℝ} (hz : z ∈ B) {r : ℝ}
    (hr : 0 < r) : ∀ᶠ n in atTop,
      ħ / 2 ≤ (energyOn Ω e halfPlane (halfReading (F n) 1) (closedBall z r)).toReal := by
  obtain ⟨δ, hδ, hm⟩ := h.hasMassAt z hz (ħ / 2) (half_pos hħ)
  filter_upwards [hm (min r δ) ⟨lt_min hr hδ, min_le_right _ _⟩] with n hn
  refine le_trans ?_ (ENNReal.toReal_mono (ne_top_of_le_ne_top
    (hF.energy_ne_top n preservesHalfSphere_one) (energyOn_mono (subset_univ _)))
    (energyOn_mono (closedBall_subset_closedBall (min_le_left r δ))))
  linarith [(abs_le.1 hn).1, h.le_mass z hz]

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **The sequence at a point of a root limit.** -/
theorem IsRootLimit.exists_isBubbleSeq (h : IsRootLimit L e Ω (J none) ħ F E₀ w w' B mass)
    (hF : IsDiscSequence L e Ω J κ F E₀ C) (hħ : 0 < ħ) {z : ℝ × ℝ} (hz : z ∈ B) :
    ∃ ρ : ℝ, IsBubbleSeq L e Ω (J ∘ Option.map κ) (nodeSide z) ρ
      (fun n => halfReading (F n) 1 ∘ affineMap z 1) (w ∘ affineMap z 1) (mass z) := by
  obtain ⟨S', ρ, hin, hout, hseq⟩ := exists_isBubbleSeq_translate (J := J ∘ Option.map κ)
    (Or.inr rfl : IsCurveSide halfPlane) (h.subset hz) one_pos
    (fun n => hF.holomorphic n 1 preservesHalfSphere_one) (fun _ => subset_univ _)
    (fun n => ne_top_of_le_ne_top (hF.energy_ne_top n preservesHalfSphere_one)
      (energyOn_mono (subset_univ _)))
    h.holomorphic h.tendsto (h.hasMassAt z hz) (hħ.trans_le (h.le_mass z hz))
  obtain rfl : S' = nodeSide z := by
    rw [scalingCentres_halfPlane] at hin hout
    by_cases h0 : z.1 = 0
    · rw [hin h0, nodeSide_of_eq_zero h0]
    · rw [hout h0, nodeSide_of_ne_zero h0]
  exact ⟨ρ, hseq⟩

end Symplectic.GromovCompactness
