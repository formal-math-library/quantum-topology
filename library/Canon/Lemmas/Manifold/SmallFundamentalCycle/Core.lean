/-
Fundamental cycles with small simplices.
-/
import Canon.Lemmas.SingularHomology.SubdivisionCarried
import Canon.Manifold.FundamentalCycle

/-!
# Changing a fundamental cycle by a boundary

* `Manifold.IsFundamentalCycle.of_boundary_eq_sub_sub`: a chain that differs from a fundamental
  cycle by a boundary and a chain in `∂M` is a fundamental cycle, as soon as its boundary lies in
  `∂M`.
-/

open scoped Manifold
open AlgebraicTopology

noncomputable section

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- A chain that differs from a fundamental cycle by a boundary and a chain in `∂M` is a
fundamental cycle, as soon as its boundary lies in `∂M`. -/
theorem IsFundamentalCycle.of_boundary_eq_sub_sub {n : ℕ} {μ μ' : singularChain M n}
    (hμ : IsFundamentalCycle o μ)
    (hμ' : singularChainBoundary M n μ' ∈ singularChainsIn M (I.boundary M) (n - 1))
    {v : singularChain M n} (hv : v ∈ singularChainsIn M (I.boundary M) n)
    {w : singularChain M (n + 1)} (hw : singularChainBoundary M (n + 1) w = μ - μ' - v) :
    IsFundamentalCycle o μ' := by
  obtain ⟨hn, -, hloc⟩ := hμ
  refine ⟨hn, hμ', fun x hx => ?_⟩
  by_contra hG
  obtain ⟨a, b, t₀, τ, w₀, u, c, hb, hsign, ht₀, hsum, hτ, hu, hw₀⟩ := hloc x hx
  have hsub : I.boundary M ⊆ ({x}ᶜ : Set M) := Set.subset_compl_singleton_iff.2 fun h =>
    (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx h
  have hv' := singularChainsIn_mono hsub n hv
  have key : singularChainBoundary M (n + 1) (w₀ - w) = μ' - Finsupp.single τ c - (u - v) := by
    rw [map_sub, hw₀, hw]
    generalize Finsupp.single τ c = e
    show μ - e - u - (μ - μ' - v) = _
    abel
  exact hG ⟨a, b, t₀, τ, w₀ - w, u - v, c, hb, hsign, ht₀, hsum, hτ, Submodule.sub_mem _ hu hv',
    key⟩

end Manifold
