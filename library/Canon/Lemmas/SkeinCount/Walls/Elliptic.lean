/-
Lemmas only: the local term at an elliptic crossing.
-/
import Canon.Lemmas.SkeinCount.Walls.Elliptic.Class
import Canon.Lemmas.SkeinCount.Walls.Elliptic.LocalTerm

/-!
# Elliptic crossings

Along a family of branes on `Circle × ℂ` in a six-manifold, an elliptic crossing and the nodal
curve over it have a local term
(`SkeinsOnBranes.WeightedScheme.exists_hasLocalTerm_ellipticCrossing`).
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.WeightedScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

/-- **The local term at an elliptic crossing.** -/
theorem exists_hasLocalTerm_ellipticCrossing (hdim : finrank ℝ E = 6) (hγ : Continuous γ)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (h : IsEllipticCrossing B S.time S.curve S.moduli S.weight γ t₀ c) :
    ∃ P, S.HasLocalTerm γ (Icc 0 1 \ {t₀}) t₀ (insert c (S.nodalOver (γ t₀) c)) P :=
  let ⟨d⟩ := h.nonempty_data ht₀
  d.exists_hasLocalTerm hdim hγ (d.exists_eventually_class hγ)

end SkeinsOnBranes.WeightedScheme

end
