/-
General position of two curve diagrams, from general position at every point of the first.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.Basic
import Canon.Lemmas.MarkedSurface.ResolutionCharts

/-!
# General position from general position at every point

Two curve diagrams `K`, `L` on a marked surface which are in general position at every point of
`K` (`MarkedSurface.IsGeneralAt`) are in general position
(`MarkedSurface.InGeneralPosition`): they are transverse and their union is a curve diagram.

Near a point of one diagram off the other the union is that diagram, because diagrams are
closed; at a common point that is not marked the chart in which `K` and `L` are the two axes
shows the union as the cross; at a common marked point the star of the union is part of the
hypothesis.

## Main results

* `MarkedSurface.inGeneralPosition_of_forall_isGeneralAt`: the statement above.
-/

open Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- A set that agrees near `p` with one that looks like `A` in a chart at `p` does so too. -/
private theorem exists_chart_of_inter_eq {K K' U : Set S} {p : S} {A : Set ℂ}
    (hK : ∃ e : OpenPartialHomeomorph S ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (K ∩ e.source) = A ∩ e.target)
    (hU : IsOpen U) (hp : p ∈ U) (h : K ∩ U = K' ∩ U) :
    ∃ e : OpenPartialHomeomorph S ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (K' ∩ e.source) = A ∩ e.target := by
  obtain ⟨e, hpe, hp0, hKe⟩ := hK
  refine ⟨e.restrOpen U hU, ⟨hpe, hp⟩, hp0, ?_⟩
  ext z
  constructor
  · rintro ⟨x, ⟨hxK', hxs, hxU⟩, rfl⟩
    have hxK : x ∈ K := ((Set.ext_iff.1 h x).2 ⟨hxK', hxU⟩).1
    have hA : e x ∈ A ∩ e.target := (Set.ext_iff.1 hKe (e x)).1 ⟨x, ⟨hxK, hxs⟩, rfl⟩
    exact ⟨hA.1, (e.restrOpen U hU).map_source ⟨hxs, hxU⟩⟩
  · rintro ⟨hzA, hzt, hzU⟩
    obtain ⟨x, ⟨hxK, hxs⟩, rfl⟩ := (Set.ext_iff.1 hKe z).2 ⟨hzA, hzt⟩
    have hxU : x ∈ U := by
      have h1 : e.symm (e x) ∈ U := hzU
      rwa [e.left_inv hxs] at h1
    exact ⟨x, ⟨((Set.ext_iff.1 h x).1 ⟨hxK, hxU⟩).1, hxs, hxU⟩, rfl⟩

/-- If two curve diagrams are in general position at every point of the first, they are in
general position: transverse, with a curve diagram as union. -/
theorem inGeneralPosition_of_forall_isGeneralAt [T2Space S] {K L : Set S}
    (hK : IsCurveDiagram M K) (hL : IsCurveDiagram M L) (h : ∀ x ∈ K, IsGeneralAt M K L x) :
    InGeneralPosition M K L := by
  have hKc : IsClosed K := hK.isCompact.isClosed
  have hLc : IsClosed L := hL.isCompact.isClosed
  -- off `L` the union is `K`, and off `K` it is `L`
  have hoffL : K ∩ Lᶜ = (K ∪ L) ∩ Lᶜ := by
    rw [Set.union_inter_distrib_right, Set.inter_compl_self, Set.union_empty]
  have hoffK : L ∩ Kᶜ = (K ∪ L) ∩ Kᶜ := by
    rw [Set.union_inter_distrib_right, Set.inter_compl_self, Set.empty_union]
  refine ⟨⟨fun p hp hpM => ?_, fun p hp hpM => ?_⟩, hK.isCompact.union hL.isCompact,
    fun p hp hpM => ?_, fun p hp hpM => ?_, ?_⟩
  · rcases h p hp.1 with h1 | ⟨-, he⟩ | ⟨h3, -⟩
    · exact absurd hp.2 h1
    · exact he
    · exact absurd h3 hpM
  · rcases h p hp.1 with h1 | ⟨h2, -⟩ | ⟨-, hU, -⟩
    · exact absurd hp.2 h1
    · exact absurd hpM h2
    · exact hU
  · by_cases hpK : p ∈ K
    · rcases h p hpK with h1 | ⟨-, e, hpe, hp0, hKe, hLe⟩ | ⟨h3, -⟩
      · exact (hK.unmarked p hpK hpM).imp
          (fun h' => exists_chart_of_inter_eq h' hLc.isOpen_compl h1 hoffL)
          fun h' => exists_chart_of_inter_eq h' hLc.isOpen_compl h1 hoffL
      · refine Or.inr ⟨e, hpe, hp0, ?_⟩
        rw [Set.union_inter_distrib_right, Set.image_union, hKe, hLe,
          ← Set.union_inter_distrib_right]
        congr 1
        ext z
        simp [cross, or_comm]
      · exact absurd h3 hpM
    · have hpL : p ∈ L := hp.resolve_left hpK
      exact (hL.unmarked p hpL hpM).imp
        (fun h' => exists_chart_of_inter_eq h' hKc.isOpen_compl hpK hoffK)
        fun h' => exists_chart_of_inter_eq h' hKc.isOpen_compl hpK hoffK
  · by_cases hpK : p ∈ K
    · rcases h p hpK with h1 | ⟨h2, -⟩ | ⟨-, -, hdirs⟩
      · obtain ⟨dirs, hne, hnorm, hd⟩ := hK.marked p hpK hpM
        exact ⟨dirs, hne, hnorm, hd.imp
          (fun h' => exists_chart_of_inter_eq h' hLc.isOpen_compl h1 hoffL)
          fun h' => ⟨h'.1, h'.2.of_inter_eq hLc.isOpen_compl h1 hoffL⟩⟩
      · exact absurd hpM h2
      · exact hdirs
    · have hpL : p ∈ L := hp.resolve_left hpK
      obtain ⟨dirs, hne, hnorm, hd⟩ := hL.marked p hpL hpM
      exact ⟨dirs, hne, hnorm, hd.imp
        (fun h' => exists_chart_of_inter_eq h' hKc.isOpen_compl hpK hoffK)
        fun h' => ⟨h'.1, h'.2.of_inter_eq hKc.isOpen_compl hpK hoffK⟩⟩
  · rw [Set.union_inter_distrib_right]
    exact hK.finite_marked.union hL.finite_marked

end MarkedSurface
