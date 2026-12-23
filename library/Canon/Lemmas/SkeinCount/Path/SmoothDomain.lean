/-
Lemmas only: curves near a curve without nodes have none.
-/
import Canon.Geometry.SkeinCount.CurveSpace
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism

/-!
# Curves near a smooth one

In a space of curves the curves with smooth domains form an open set.  The Euler characteristic of
the smoothed domain is locally constant, and near a curve without nodes all normalised domains are
homeomorphic; a node would make the first smaller than that of the second.

## Main results

* `SkeinsOnBranes.HasCurveTopology.eventually_nodes_eq_empty`
-/

open Set Filter Topology AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {Ω : Type*} [TopologicalSpace Ω] {curve : Ω → NodalMap E X}

/-- Curves near a curve with a smooth domain have smooth domains. -/
theorem HasCurveTopology.eventually_nodes_eq_empty (h : HasCurveTopology curve) {c₀ : Ω}
    (h₀ : (curve c₀).nodes = ∅) : ∀ᶠ c in 𝓝 c₀, (curve c).nodes = ∅ := by
  filter_upwards [h.1.eventually_eq c₀, h.2 c₀ ∅ isOpen_empty
    (fun p q hpq => absurd (h₀ ▸ hpq) (Finset.notMem_empty _)) 0 (fun _ => ∅) (fun _ => ∅)
    fun i => i.elim0] with c hχ ⟨V, ψ, _, hV, hψ, hinj, _, _, hrest⟩
  have hVu : V = univ := by simpa using hV
  subst hVu
  have hsurj : Function.Surjective ψ := fun y => by
    by_contra hy
    exact hrest ⟨y, by simpa using hy, rfl⟩
  let e : (curve c₀).carrier ≃ₜ (curve c).carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨injOn_univ.1 hinj, hsurj⟩)
      (continuousOn_univ.1 hψ.continuousOn)
  by_contra hn
  refine ((curve c).smoothedEuler_lt_normalisation hn).ne ?_
  rw [hχ, NodalMap.smoothedEuler, h₀, Finset.sum_empty, sub_zero,
    eulerCharacteristic_eq_of_homeomorph e]
  simp only [NodalMap.smoothedEuler, NodalMap.normalisation, Finset.sum_empty, sub_zero]
  rfl

end SkeinsOnBranes

end
