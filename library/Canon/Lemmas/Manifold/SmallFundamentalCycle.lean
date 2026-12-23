/-
Fundamental cycles with small simplices.
-/
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.Manifold.SmallFundamentalCycle.Core
import Canon.Lemmas.SingularHomology.SubdivisionCarried
import Canon.Manifold.FundamentalCycle

/-!
# Fundamental cycles with small simplices

Changing a fundamental cycle by a boundary and a chain in the boundary of the manifold gives a
fundamental cycle.  So for a family with interiors covering the manifold some fundamental cycle
consists of small simplices, and it has the cap classes of the original one.

## Main results

* `Manifold.IsFundamentalCycle.exists_small`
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
private theorem isFundamentalCycle_of_boundary_eq_sub_sub {n : ℕ} {μ μ' : singularChain M n}
    (hμ : IsFundamentalCycle o μ)
    (hμ' : singularChainBoundary M n μ' ∈ singularChainsIn M (I.boundary M) (n - 1))
    {v : singularChain M n} (hv : v ∈ singularChainsIn M (I.boundary M) n)
    {w : singularChain M (n + 1)} (hw : singularChainBoundary M (n + 1) w = μ - μ' - v) :
    IsFundamentalCycle o μ' := by
  obtain ⟨hn, -, hloc⟩ := hμ
  refine ⟨hn, hμ', fun x hx => ?_⟩
  obtain ⟨a, b, t₀, τ, w₀, u, c, hb, hsign, ht₀, hsum, hτ, hu, hw₀⟩ := hloc x hx
  have hsub : I.boundary M ⊆ ({x}ᶜ : Set M) := Set.subset_compl_singleton_iff.2 fun h =>
    (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx h
  have hv' := singularChainsIn_mono hsub n hv
  have key : singularChainBoundary M (n + 1) (w₀ - w) = μ' - Finsupp.single τ c - (u - v) := by
    rw [map_sub, hw₀, hw]
    generalize Finsupp.single τ c = e
    show μ - e - u - (μ - μ' - v) = _
    abel
  exact ⟨a, b, t₀, τ, w₀ - w, u - v, c, hb, hsign, ht₀, hsum, hτ, Submodule.sub_mem _ hu hv',
    key⟩

/-- **Small fundamental cycles.**  For a fundamental cycle `μ` of degree `p + q + 1` and a
family with interiors covering `M` there is a fundamental cycle with small simplices that gives
every relative cocycle the cap class it has with `μ`. -/
theorem IsFundamentalCycle.exists_small {p q : ℕ} {μ : singularChain M (p + (q + 1))}
    (hμ : IsFundamentalCycle o μ) {𝒰 : Set (Set M)} (h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ) :
    ∃ μ' : singularChain M (p + (q + 1)), IsFundamentalCycle o μ' ∧
      (∀ τ ∈ μ'.support, ∃ V ∈ 𝒰, ∀ t, SingularSimplex.toMap τ t ∈ V) ∧
      ∀ α : relativeCocycles ℤ M ℤ (I.boundary M) (q + 1), ∀ x,
        IsHomologyIntersectionForm.IsCapClass μ α.1 x →
          IsHomologyIntersectionForm.IsCapClass μ' α.1 x := by
  obtain ⟨μ', hμ', hsmall, v, hv, w, hw⟩ :=
    exists_small_boundary_eq_sub_sub h𝒰 (n := p + q) (μ := μ) hμ.2.1
  have hfc := isFundamentalCycle_of_boundary_eq_sub_sub hμ (μ' := μ') hμ' hv hw
  exact ⟨μ', hfc, hsmall, fun α x hα => hα.of_sub_sub_mem α.2 hμ.2.1 hfc.2.1 hv hw⟩

end Manifold
