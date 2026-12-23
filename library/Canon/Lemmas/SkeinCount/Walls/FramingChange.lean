/-
Lemmas only: framing changes have local terms.
-/
import Canon.Lemmas.SkeinCount.Walls.FramingChange.Class
import Canon.Lemmas.SkeinCount.Walls.FramingChange.LocalTerm

/-!
# Framing changes

On branes on `Circle × ℂ` in a six-manifold the count has a local term at a framing change
(`SkeinsOnBranes.WeightedScheme.exists_hasLocalTerm_framingChange`): the boundary class
gains the power of `a` which the linking number loses.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.WeightedScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

/-- **The local term at a framing change.** -/
theorem exists_hasLocalTerm_framingChange (hdim : finrank ℝ E = 6) (hγ : Continuous γ)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (h : IsFramingChange B S.time S.curve S.moduli γ t₀ c)
    (hw : ∃ w, S.HasLocalWeight γ (Icc 0 1 \ {t₀}) t₀ c w) :
    ∃ P, S.HasLocalTerm γ (Icc 0 1 \ {t₀}) t₀ (insert c (S.nodalOver (γ t₀) c)) P := by
  obtain ⟨d⟩ := h.nonempty_data ht₀ hw
  exact d.exists_hasLocalTerm hdim hγ (d.exists_eventually_ofClass hγ)

end SkeinsOnBranes.WeightedScheme

end
