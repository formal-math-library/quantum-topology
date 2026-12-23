/-
Lines of the Seiberg-Witten equations that run from one generator to another.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Labelling
import Canon.Lemmas.SeibergWitten.VortexSurface.LineEnergy

/-!
# The ends of lines

A solution of the Seiberg-Witten equations that runs from one monopole to another, up to a gauge
transformation, is near the generators of these monopoles at early and late times.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.frequently_hasLabel`
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The ends of a line** that runs from one monopole to another. -/
theorem PlugField.frequently_hasLabel {M S : Type*} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε : ℝ}
    {F : PlugField o ι a b c thin T L} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {x y : SymmetricProductSpace S g} {k m : ℕ}
    {r : ℝ} (hr : 1 ≤ r) {W : ℝ → M → Fin 3 → ℝ} {y₁ y₂ : MonopoleFloer.Field M}
    {z : ℝ → MonopoleFloer.Field M} (hz : IsMovingLine he u W y₁ y₂ z) (hy₁ : IsSmoothField y₁)
    (h₁ : F.HasLabel (direction he u) ε x k (y₁.1, (√r)⁻¹ • y₁.2))
    (h₂ : F.HasLabel (direction he u) ε y m (y₂.1, (√r)⁻¹ • y₂.2)) {D : ℝ}
    (hD : ∫ q, ‖starCurvature he u y₁.1 q‖ ∂frameVolume e ≤ D) :
    (∃ᶠ t in atBot, (∃ p, F.HasLabel (direction he u) ε x k p ∧
      ∀ w, ‖(√r)⁻¹ • (z t).2 w - p.2 w‖ ≤ 1 / 16) ∧
        ∫ q, ‖starCurvature he u (z t).1 q‖ ∂frameVolume e ≤ D + 1) ∧
    ∃ᶠ t in atTop, ∃ p, F.HasLabel (direction he u) ε y m p ∧
      ∀ w, ‖(√r)⁻¹ • (z t).2 w - p.2 w‖ ≤ 1 / 16 := by
  have h3 {a b : ℍ[ℝ]} (h : ‖a - b‖ < 1 / 16) : ‖(√r)⁻¹ • a - (√r)⁻¹ • b‖ ≤ 1 / 16 := by
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hr))).trans h.le
  refine ⟨(Filter.Eventually.and ?_ ?_).frequently, ?_⟩
  · filter_upwards [hz.tendsto_atBot.2 [] (1 / 16) (by norm_num)] with t ht
    exact ⟨_, h₁, fun w => h3 (ht w)⟩
  · filter_upwards [eventually_integral_norm_starCurvature_le hdir
      (fun t => (isSmoothField_slice hz.smooth t).1) hy₁.1 hz.tendsto_atBot.1] with t ht
    exact ht.trans (add_le_add_left hD 1)
  · obtain ⟨γ, hγ, h4⟩ := hz.exists_tendsto_atTop
    refine Filter.Eventually.frequently ?_
    filter_upwards [h4.2 [] (1 / 16) (by norm_num)] with t ht
    exact ⟨((gaugeField he u γ y₂).1, (√r)⁻¹ • (gaugeField he u γ y₂).2),
      PlugField.HasLabel.of_eq_spinorSMul hn hdir h₂ hγ fun w => (spinorSMul_smul _ _ _ _).symm,
      fun w => h3 (ht w)⟩

end SeibergWitten.HeegaardPlug
