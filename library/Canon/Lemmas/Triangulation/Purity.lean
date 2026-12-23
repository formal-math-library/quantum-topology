/-
Every simplex of a C1 triangulation of a manifold with boundary lies in one of top dimension.
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Triangulation.Linearisation

/-!
# Purity of `C¹` triangulations of manifolds with boundary

Interior points are dense, and at an interior point the differentials of the simplices through it
fill the model space.  Hence near every point there is a simplex of top dimension, and every
simplex lies in one.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open Set Filter Topology Module AbstractSimplicialComplex
open scoped Manifold

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {T : TriangulationB M}

/-- A simplex of top dimension passes through every interior point. -/
theorem IsOfClass.exists_top_through (hT : T.IsOfClass I 1) (y : T.complex.stdRealization)
    (hint : I.IsInteriorPoint (T.toHomeomorph y)) :
    ∃ t ∈ T.complex.faces,
      t.card = finrank ℝ E + 1 ∧ (y : Fin T.numVertices → ℝ) ∈ closedFace t := by
  classical
  obtain ⟨L, hinj, -, hcov, -⟩ := hT.exists_linearisation y hint
  by_contra! hcon
  let F : Finset (Finset (Fin T.numVertices)) :=
    Finset.univ.filter fun t => t ∈ T.complex.faces ∧ (y : Fin T.numVertices → ℝ) ∈ closedFace t
  have hne : ∀ t : F, ∃ b, b ∈ t.1 := fun t =>
    (T.complex.isRelLowerSet_faces (Finset.mem_filter.1 t.2).2.1).1
  choose b hb using hne
  choose j hj1 hjs hjv using fun t : F => exists_edgeParametrisation (hb t)
  obtain ⟨w, -, hw⟩ := LinearMap.nonempty_open_not_subset_biUnion (Finset.univ : Finset F)
    (fun t => LinearMap.range ((L t.1).comp (j t)).toLinearMap) (fun t _ htop => by
      obtain ⟨ht, hyt⟩ := (Finset.mem_filter.1 t.2).2
      have hA : Function.Injective ((L t.1).comp (j t)).toLinearMap :=
        (injective_iff_map_eq_zero _).2 fun c hc => funext fun i => by
          simpa [hj1] using congrFun (hinj t.1 ht hyt (j t c) (hjs t c).1 (hjs t c).2 hc) i
      have h := LinearMap.finrank_range_of_inj hA
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
        Finset.card_erase_of_mem (hb t)] at h
      have := (T.complex.isRelLowerSet_faces ht).1.card_pos
      exact hcon t ht (by omega) hyt)
    isOpen_univ univ_nonempty
  obtain ⟨t, ht, hyt, u, hu, hu0, -, hLu⟩ := hcov F (fun t ht => (Finset.mem_filter.1 ht).2.1)
    ((eventually_mem_closedFace_through y).mono fun z ⟨t, ht, hyt, hzt⟩ =>
      ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht, hyt⟩, hzt⟩) w
  exact hw ⟨t, ht⟩ (Finset.mem_univ _) ⟨_, (congrArg (L t) (hjv ⟨t, ht⟩ u hu hu0)).trans hLu⟩

/-- Every simplex lies in a simplex of top dimension, also at the boundary. -/
theorem IsOfClass.exists_top_containing (hT : T.IsOfClass I 1)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) :
    ∃ t ∈ T.complex.faces, t.card = finrank ℝ E + 1 ∧ s ⊆ t := by
  classical
  obtain ⟨x, -, -, hxs⟩ := exists_barycentre hs
  have h : ∀ᶠ y : T.complex.stdRealization in 𝓝 x, ∀ t : Finset (Fin T.numVertices),
      (y : Fin T.numVertices → ℝ) ∈ closedFace t → (x : Fin T.numVertices → ℝ) ∈ closedFace t :=
    eventually_all.2 fun t => by
      by_cases hx : (x : Fin T.numVertices → ℝ) ∈ closedFace t
      · exact Eventually.of_forall fun _ _ => hx
      · exact ((continuous_subtype_val.tendsto x).eventually
          ((isClosed_closedFace t).isOpen_compl.mem_nhds hx)).mono fun y hy h => absurd h hy
  obtain ⟨y, hy, hyi⟩ := mem_closure_iff_nhds.1
    (I.dense_interior (M := M) (T.toHomeomorph x)) _
    (T.toHomeomorph.isOpenMap.image_mem_nhds h)
  obtain ⟨y', hy', rfl⟩ := hy
  obtain ⟨t, ht, htc, hyt⟩ := hT.exists_top_through y' hyi
  exact ⟨t, ht, htc, hxs t (hy' t hyt)⟩

end TriangulationB
