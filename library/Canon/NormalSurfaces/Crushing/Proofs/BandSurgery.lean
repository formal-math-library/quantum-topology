/-
The surgery of a three-manifold along the spheres through bands.
-/
import Canon.Lemmas.TopManifold.Closed
import Canon.NormalSurfaces.Crushing.Proofs.BandFilling

/-!
# Manifolds after surgery

The result of a surgery of a three-manifold along a family of spheres is charted by the caps and
by the charts off the spheres.  So a three-manifold with balls and bands gives, by surgery along
the spheres through the bands, a closed three-manifold with a filling.

## Main definitions

* `NormalSurfaces.FamilySurgery.chartedSpace`: the charts of the result.

## Main results

* `NormalSurfaces.exists_bandSurgery`.
-/

open Set Metric Topology

noncomputable section

namespace NormalSurfaces

variable {ι W V : Type} [TopologicalSpace W] [TopologicalSpace V]

/-- Every point of the result of a surgery of a charted space lies in a chart. -/
theorem FamilySurgery.exists_chart [Finite ι] [T2Space W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] (s : FamilySurgery ι W V) (y : V) :
    ∃ e : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 3)), y ∈ e.source := by
  by_cases hy : y ∈ s.centres
  · obtain ⟨q, rfl⟩ := hy
    refine ⟨((s.isOpenEmbedding_cap q.1 q.2).toOpenPartialHomeomorph _).symm, ?_⟩
    simp
  · obtain ⟨x, hx, rfl⟩ := s.image_map.superset hy
    let O : TopologicalSpace.Opens W := ⟨s.middlesᶜ, s.isClosed_middles.isOpen_compl⟩
    have hO : Nonempty O := ⟨⟨x, hx⟩⟩
    let m := IsOpenEmbedding.toOpenPartialHomeomorph (X := O) (fun z : O => s.map z)
      s.isOpenEmbedding_map
    refine ⟨m.symm.trans ((O.openPartialHomeomorphSubtypeCoe hO).trans
      (chartAt (EuclideanSpace ℝ (Fin 3)) x)), ?_⟩
    have h1 : s.map x ∈ m.target := by
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
    have h2 : m.symm (s.map x) = ⟨x, hx⟩ :=
      m.injOn (m.map_target h1) trivial (m.right_inv h1)
    refine ⟨h1, ?_⟩
    simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]
    rw [h2]
    exact ⟨by simp, by simp⟩

/-- The charts of the result of a surgery. -/
@[reducible] def FamilySurgery.chartedSpace [Finite ι] [T2Space W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] (s : FamilySurgery ι W V) :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) V where
  atlas := univ
  chartAt y := (s.exists_chart y).choose
  mem_chart_source y := (s.exists_chart y).choose_spec
  chart_mem_atlas _ := mem_univ _

/-- **Surgery along the spheres through bands.**  Balls and bands in a closed three-manifold give
a surgery along spheres after which the closed three-manifold is filled in from the core. -/
theorem exists_bandSurgery [CompactSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] {J L : Type} [Finite J] [Finite L]
    (D : BandedBalls W J L) :
    ∃ (κ : Type) (_ : Finite κ) (S : BandSlabs D κ) (V : Type) (_ : TopologicalSpace V),
      CompactSpace V ∧ T2Space V ∧ SecondCountableTopology V ∧ LocallyConnectedSpace V ∧
      TopManifold.IsClosedManifold 3 V ∧
      ∃ s : FamilySurgery L W V, s.c = S.bicollar := by
  obtain ⟨κ, hκ, ⟨S⟩⟩ := D.nonempty_bandSlabs
  have : LocallyConnectedSpace W :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) W
  obtain ⟨V, _, hc, hT, hs2, hl, s, hs⟩ := exists_familySurgery S.bicollar
    S.isOpenEmbedding_bicollar S.disjoint_bicollar
  let := s.chartedSpace
  exact ⟨κ, hκ, S, V, inferInstance, hc, hT, hs2, hl, .of_chartedSpace, s, hs⟩

end NormalSurfaces
