/-
The directions of a moving field have limits.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeUnit

/-!
# The limits of the direction of a moving field

The solutions near a surface are turned by the direction of the moving field. At both ends of the
time this direction tends to those of the fields at rest.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.tendsto_exchangeUnit`
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}

/-- **The directions of the moving field tend to those of its ends.** -/
theorem SolvableSurface.tendsto_exchangeUnit (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁)
    (y : M) :
    Tendsto (fun t => N.exchangeUnit (R.field t).field y) atBot (𝓝 (N.exchangeUnit G₁.field y)) ∧
      Tendsto (fun t => N.exchangeUnit (R.field t).field y) atTop
        (𝓝 (N.exchangeUnit G₂.field y)) := by
  obtain ⟨c, hc, h1⟩ := R.hasSurface.exists_pos
  obtain ⟨h2, h3⟩ := R.isMovingField.isSteady.2 y
  have key {l : Filter ℝ} [l.NeBot] {v : M → Fin 3 → ℝ}
      (h : Tendsto (fun t => (R.field t).field y) l (𝓝 (v y))) :
      Tendsto (fun t => N.exchangeUnit (R.field t).field y) l (𝓝 (N.exchangeUnit v y)) := by
    by_cases hy : y ∈ R.ends
    · have h4 (t : ℝ) := R.field_eq t y (.inl (interior_subset (R.hasSurface.subset_interior hy)))
      simp only [h4] at h
      have h5 := tendsto_nhds_unique h tendsto_const_nhds
      simp only [exchangeUnit, h4, h5]
      exact tendsto_const_nhds
    · have h4 : Continuous fun v : Fin 3 → ℝ => v ⬝ᵥ v := continuous_id.dotProduct continuous_id
      have h5 := (h4.tendsto _).comp h
      have h6 : c ^ 2 ≤ v y ⬝ᵥ v y := ge_of_tendsto' h5 fun t => by
        simp only [Function.comp_apply]
        rw [(R.isFilled t).field_eq y hy, smul_dotProduct, dotProduct_smul,
          (R.isFilled t).dotProduct_self, smul_eq_mul, smul_eq_mul, mul_one, ← pow_two]
        exact pow_le_pow_left₀ hc.le (h1 t y) 2
      refine (tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto _).comp h5) ?_).smul h
      exact (Real.sqrt_pos.2 ((pow_pos hc 2).trans_le h6)).ne'
  exact ⟨key h2, key h3⟩

end SeibergWitten.HeegaardPlug.AlignedField
