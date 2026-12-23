/-
Triangulations of closed manifolds of dimension two and three are combinatorial.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.ClosedSurface
import Canon.Lemmas.RefinedNotions.ClosedPLManifold
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Proofs.Manifold
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.SurfaceComplex

/-!
# Closed piecewise linear manifolds have combinatorial triangulations

`Topology.ClosedPLManifold` asks for a triangulation of a topological manifold. In dimension `2`
and `3` the links of its vertices are piecewise linear spheres, so the triangulation is
combinatorial, and the notion is that of a piecewise linear manifold without boundary that carries
an orientation.

## Main results

* `RefinedNotions.ClosedPLManifold.isCombinatorialManifold_complex`: the triangulation.
* `RefinedNotions.ClosedPLManifold.nonempty_iff`: the comparison with combinatorial manifolds.
-/

open Set Geometry Geometry.SimplicialComplex Canon Topology

noncomputable section

namespace RefinedNotions.ClosedPLManifold

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E}

/-- A finite complex whose polyhedron is a surface is a combinatorial surface. -/
theorem isCombinatorialManifoldWithBoundary_two (hK : K.faces.Finite)
    (hM : TopManifold.IsTopologicalManifold 2 K.space) :
    K.IsCombinatorialManifoldWithBoundary 2 := by
  have hS : TriangleSurface.IsSurface (topFaces hK 2) :=
    { card_eq t ht := ((mem_topFaces hK).1 ht).2
      degree_le e he := NormalSurfaces.Conjugacy.degree_le_two hK hM subset_rfl he
      star_connected v s hs hvs t ht hvt :=
        (NormalSurfaces.Conjugacy.reflTransGen_adj_star hK hM hs hvs ht hvt).lift id
          fun a b ⟨ha, hb, e, he, h⟩ => by
            obtain ⟨h2, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
            exact ⟨(Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 hb).1, e,
              TriangleSurface.mem_edges.2 ⟨h2, t, (Finset.mem_filter.1 ht).1, het⟩, h⟩ }
  have hT : K.toPreAbstractSimplicialComplex =
      Published2.Links.TriangleSurface.complex (topFaces hK 2) := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun hs => ?_, ?_⟩)
    · exact ⟨K.nonempty_of_mem_faces hs,
        NormalSurfaces.Conjugacy.exists_triangle_superset hK hM hs⟩
    · rintro ⟨hs, t, ht, hst⟩
      exact K.down_closed ((mem_topFaces hK).1 ht).1 hst hs
  exact (Published2.Links.TriangleSurface.isCombinatorialManifoldWithBoundary_iff_isSurface
    hS.card_eq hT).2 hS

/-- In dimension `2` and `3` every triangulation of a topological manifold without boundary is
piecewise linear: the links of its vertices are piecewise linear spheres. -/
theorem isCombinatorialManifold {n : ℕ} (hn : n = 2 ∨ n = 3) (hK : K.faces.Finite)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) K.space] : K.IsCombinatorialManifold n := by
  have hM : TopManifold.IsTopologicalManifold n K.space := ⟨inferInstance, inferInstance,
    fun x => .inl ⟨chartAt _ x, mem_chart_source _ x⟩⟩
  have hb : K.IsCombinatorialManifoldWithBoundary n := by
    rcases hn with rfl | rfl
    · exact isCombinatorialManifoldWithBoundary_two hK hM
    · exact ShortProofs.TuraevViroExtended.isCombinatorialManifoldWithBoundary_of_topological hK
        hM.toOther
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨hK, fun v hv => (hb.2 v hv).resolve_right fun h => ?_⟩
  have hvb := HandleCalculus.mem_plBoundary_of_link_ball hK hv h
  exact (mem_plBoundary_iff_mem_manifoldBoundary (HandleCalculus.isPLManifoldSet_space hb)
    ⟨v, hvb.1⟩).1 hvb ⟨chartAt _ _, mem_chart_source _ _⟩

/-- The polyhedron of a combinatorial manifold has charts in Euclidean space. -/
theorem nonempty_chartedSpace {m : ℕ} (h : K.IsCombinatorialManifold (m + 1)) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) K.space) := by
  have hb : K.IsCombinatorialManifoldWithBoundary (m + 1) := ⟨h.1, fun v hv => .inl (h.2 v hv)⟩
  have hX := HandleCalculus.isPLManifoldSet_space hb
  have hchart : ∀ x : K.space, ∃ e : OpenPartialHomeomorph K.space
      (EuclideanSpace ℝ (Fin (m + 1))), x ∈ e.source := fun x => by
    by_contra hx
    have hxb := (mem_plBoundary_iff_mem_manifoldBoundary hX x).2 hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 x.2
    obtain ⟨s, hst, hsn, hxs⟩ := exists_mem_openFace hxt
    have hs := K.down_closed ht hst hsn
    obtain ⟨U, f, hf, hxU⟩ := hX x x.2
    obtain ⟨t, ht, hst, hc, w, hw, hwt, huniq⟩ :=
      (mem_plBoundary_iff_exists_face h.1 hf hs hxs hxU).1 hxb
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    have hvK := K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    obtain ⟨V, g, hg, hvV⟩ := hX v (K.convexHull_subset_space hvK (by simp))
    exact Published2.Links.PiecewiseLinear.notMem_plBoundary_of_link_sphere h.1 hvK (h.2 v hvK)
      ((mem_plBoundary_iff_exists_face h.1 hg hvK (by simp [openFace_singleton]) hvV).2
        ⟨t, ht, Finset.singleton_subset_iff.2 (hst hv), hc, w, hw, hwt, huniq⟩)
  choose e he using hchart
  exact ⟨{ atlas := range e
           chartAt := e
           mem_chart_source := he
           chart_mem_atlas := mem_range_self }⟩

end Complex

open scoped Classical

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-- The triangulation of a closed piecewise linear manifold of dimension `2` or `3` is
combinatorial. -/
theorem isCombinatorialManifold_complex (hn : n = 2 ∨ n = 3) (X : ClosedPLManifold n M) :
    X.complex.IsCombinatorialManifold n := by
  let := X.chartedSpace
  let := X.homeo.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let := ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) M X.complex.space
  exact isCombinatorialManifold hn X.finite_faces

/-- In dimension `2` and `3` a space is a closed oriented piecewise linear manifold exactly when it
has a triangulation by a combinatorial manifold without boundary, with an orientation. -/
theorem nonempty_iff (hn : n = 2 ∨ n = 3) : Nonempty (ClosedPLManifold n M) ↔
    ∃ X : PLManifold n M, X.complex.IsCombinatorialManifold n ∧
      Nonempty (X.complex.Orientation n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · rintro ⟨X⟩
    have h := isCombinatorialManifold_complex hn X
    exact ⟨⟨X.N, X.complex, ⟨h.1, fun v hv => .inl (h.2 v hv)⟩, X.homeo⟩, h,
      ⟨toOrientation X.toOrientedTriangulation⟩⟩
  · rintro ⟨X, h, ⟨ω⟩⟩
    obtain ⟨c⟩ := nonempty_chartedSpace h
    let := X.homeo.symm.toOpenPartialHomeomorph.singletonChartedSpace rfl
    exact ⟨{ toOrientedTriangulation := ofOrientation h.1 X.homeo ω
             chartedSpace := ChartedSpace.comp (EuclideanSpace ℝ (Fin (m + 1))) X.complex.space M
             dim_le := by omega }⟩

end RefinedNotions.ClosedPLManifold
