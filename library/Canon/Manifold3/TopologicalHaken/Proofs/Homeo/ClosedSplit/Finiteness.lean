/-
The tree of a torus decomposition has finitely many orbits of edges.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SolSides
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.TorusSplitting

/-!
# Finitely many edges

The cut surface of a torus decomposition has one component for each torus, so the edges of its
tree fall into finitely many orbits.

## Main results

* `LowDimensionalTopology.Chambers.exists_finite_edges`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)

namespace LowDimensionalTopology.Chambers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [ConnectedSpace M] {x₀ : M} {C : TwoSidedCut M}

/-- **Finitely many orbits of edges.** -/
theorem exists_finite_edges {𝒯 : Set (Set M)} (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (hC : C.surface = ⋃₀ 𝒯) :
    ∃ s : Finset (Piece x₀ C.surfaceᶜ × Piece x₀ C.surfaceᶜ),
      ∀ a b, (C.graph x₀).Adj a b → ∃ g : FundamentalGroup M x₀, (g • a, g • b) ∈ s := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := (NormalSurfaces.TorusFamily.finite h).to_subtype
  have hT := fun T : 𝒯 => NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h T.2
  let e : ∀ T : 𝒯, Circle × Circle ≃ₜ (T : Set M) := fun T =>
    (NormalSurfaces.TorusFamily.nonempty_homeomorph (hT T)).some
  let pt : 𝒯 → M := fun T => (e T (1, 1) : M)
  have hpt : ∀ T, pt T ∈ C.surface := fun T => hC ▸ ⟨T, T.2, (e T (1, 1)).2⟩
  let d : 𝒯 → Piece x₀ C.surface := fun T =>
    Piece.of (hpt T) (qmk (PathConnectedSpace.somePath x₀ (pt T)))
  refine ⟨((finite_range fun T => (C.minus (d T), C.plus (d T))).union
    (finite_range fun T => (C.plus (d T), C.minus (d T)))).toFinset, fun a b hab => ?_⟩
  have hmove : ∀ u : Piece x₀ C.surface, ∃ (g : FundamentalGroup M x₀) (T : 𝒯), g • u = d T :=
    fun u => by
    obtain ⟨q, hq, p, rfl⟩ := u.exists_of
    obtain ⟨T, hT', hqT⟩ := hC.subset hq
    have hj : JoinedIn (T : Set M) q (pt ⟨T, hT'⟩) := by
      let η := PathConnectedSpace.somePath ((e ⟨T, hT'⟩).symm ⟨q, hqT⟩) (1, 1)
      exact ⟨(η.map (continuous_subtype_val.comp (e ⟨T, hT'⟩).continuous)).cast (by simp) rfl,
        fun t => (e ⟨T, hT'⟩ (η t)).2⟩
    obtain ⟨g, hg⟩ := exists_smul_of_joinedIn (hj.mono (hC ▸ subset_sUnion_of_mem hT')) hq
      (hpt ⟨T, hT'⟩) p (qmk (PathConnectedSpace.somePath x₀ (pt ⟨T, hT'⟩)))
    exact ⟨g, ⟨T, hT'⟩, hg⟩
  rcases (C.graph_adj_iff exists_nhds_loops_null).1 hab with ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩ <;>
    obtain ⟨g, T, hg⟩ := hmove u <;> refine ⟨g, (Set.Finite.mem_toFinset _).2 ?_⟩
  · exact .inl ⟨T, by rw [← h1, ← h2, ← C.minus_smul, ← C.plus_smul, hg]⟩
  · exact .inr ⟨T, by rw [← h1, ← h2, ← C.minus_smul, ← C.plus_smul, hg]⟩

end LowDimensionalTopology.Chambers

end
