import Canon.Lemmas.MarkedSurface.Moves.VertexChart

/-!
# Pairwise disjoint vertex charts of a simple diagram

The points of a finite subset of a simple diagram have pairwise disjoint star charts, each
containing the closed disc of radius `3` (the closed half disc, for a half-planar chart at a
marked point of the boundary), none of which contains a marked point other than its centre, and
those at marked points lying in a given open set round the marked points
(`MarkedSurface.IsSimpleDiagram.exists_vertexCharts`).  The charts are those of
`MarkedSurface.IsSimpleDiagram.exists_vertexChart`, taken inside pairwise disjoint open sets
round the points.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M L : Set S}

/-- **Pairwise disjoint vertex charts.**  The points of a finite subset `𝒱` of a simple diagram
have pairwise disjoint star charts `(Ω v, c v, dirs v)` whose images contain the closed disc of
radius `3` (the closed half disc, for a half-planar chart at a marked point of the boundary);
the chart at `v` contains no marked point other than `v`, at a point which is not marked the
star is the real axis, and the charts at the marked points lie in a given open set `W` that
contains the marked points. -/
theorem IsSimpleDiagram.exists_vertexCharts [T2Space S] (hM : M.Finite)
    (hL : IsSimpleDiagram M L) {W : Set S} (hW : IsOpen W) (hMW : M ⊆ W) (𝒱 : Finset S)
    (h𝒱 : ∀ v ∈ 𝒱, v ∈ L) :
    ∃ (Ω : S → Set S) (c : S → S → ℂ) (dirs : S → Finset ℂ),
      (∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, v ≠ v' → Disjoint (Ω v) (Ω v')) ∧
      ∀ v ∈ 𝒱, v ∈ Ω v ∧ c v v = 0 ∧ Ω v ∩ M ⊆ {v} ∧ (v ∈ M → Ω v ⊆ W) ∧
        (∀ w ∈ dirs v, ‖w‖ = 1) ∧ (v ∉ M → dirs v = {1, -1}) ∧
        L ∩ Ω v = Ω v ∩ c v ⁻¹' star (dirs v) ∧
        ((∃ e : OpenPartialHomeomorph S ℂ, e.source = Ω v ∧ (∀ y ∈ Ω v, e y = c v y) ∧
            Metric.closedBall 0 3 ⊆ e.target) ∨
          (v ∈ M ∧ (∀ w ∈ dirs v, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane,
            e.source = Ω v ∧ (∀ y ∈ Ω v, (e y : ℂ) = c v y) ∧
            {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} ⊆ e.target)) := by
  classical
  obtain ⟨U, hU, hUd⟩ := 𝒱.finite_toSet.t2_separation
  -- one chart at every point of `𝒱`, inside its open set and away from the other marked points
  have key : ∀ v : S, ∃ (Ω : Set S) (c : S → ℂ) (dirs : Finset ℂ), v ∈ 𝒱 →
      Ω ⊆ U v ∧ v ∈ Ω ∧ c v = 0 ∧ Ω ∩ M ⊆ {v} ∧ (v ∈ M → Ω ⊆ W) ∧
        (∀ w ∈ dirs, ‖w‖ = 1) ∧ (v ∉ M → dirs = {1, -1}) ∧
        L ∩ Ω = Ω ∩ c ⁻¹' star dirs ∧
        ((∃ e : OpenPartialHomeomorph S ℂ, e.source = Ω ∧ (∀ y ∈ Ω, e y = c y) ∧
            Metric.closedBall 0 3 ⊆ e.target) ∨
          (v ∈ M ∧ (∀ w ∈ dirs, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane,
            e.source = Ω ∧ (∀ y ∈ Ω, (e y : ℂ) = c y) ∧
            {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} ⊆ e.target)) := by
    intro v
    by_cases hv : v ∈ 𝒱
    · have hcl : IsClosed (M \ {v}) := (hM.subset sdiff_subset).isClosed
      have hO₁ : IsOpen (U v ∩ (M \ {v})ᶜ) := (hU v).2.inter hcl.isOpen_compl
      have hv₁ : v ∈ U v ∩ (M \ {v})ᶜ := ⟨(hU v).1, fun h => h.2 rfl⟩
      by_cases hvM : v ∈ M
      · obtain ⟨Ω, c, dirs, hΩ, hvΩ, hcv, hd, hd', hLΩ, hch⟩ :=
          hL.exists_vertexChart (h𝒱 v hv) (hO₁.inter hW) ⟨hv₁, hMW hvM⟩
        refine ⟨Ω, c, dirs, fun _ => ⟨fun y hy => (hΩ hy).1.1, hvΩ, hcv, ?_,
          fun _ y hy => (hΩ hy).2, hd, hd', hLΩ, hch⟩⟩
        rintro y ⟨hy, hyM⟩
        by_contra hne
        exact (hΩ hy).1.2 ⟨hyM, hne⟩
      · obtain ⟨Ω, c, dirs, hΩ, hvΩ, hcv, hd, hd', hLΩ, hch⟩ :=
          hL.exists_vertexChart (h𝒱 v hv) hO₁ hv₁
        refine ⟨Ω, c, dirs, fun _ => ⟨fun y hy => (hΩ hy).1, hvΩ, hcv, ?_,
          fun h => absurd h hvM, hd, hd', hLΩ, hch⟩⟩
        rintro y ⟨hy, hyM⟩
        by_contra hne
        exact (hΩ hy).2 ⟨hyM, hne⟩
    · exact ⟨∅, fun _ => 0, ∅, fun h => absurd h hv⟩
  choose Ω c dirs h using key
  refine ⟨Ω, c, dirs, fun v hv v' hv' hne => ?_, fun v hv => (h v hv).2⟩
  exact (hUd (Finset.mem_coe.2 hv) (Finset.mem_coe.2 hv') hne).mono (h v hv).1 (h v' hv').1

end MarkedSurface
