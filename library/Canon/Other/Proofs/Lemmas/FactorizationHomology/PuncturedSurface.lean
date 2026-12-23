import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Manifold.Surface.FiniteType
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Punctured surfaces as manifolds without boundary

A surface of genus `g` with `p` punctures is Hausdorff, locally homeomorphic to the plane, and,
being connected, path connected.
-/

open TopologicalSpace Topology Set

noncomputable section

namespace Canon

/-- A point with a chart into `ℝⁿ` has an open neighbourhood homeomorphic to `ℝⁿ`. -/
theorem exists_opens_homeomorph_of_mem_interior {n : ℕ} {M : Type*} [TopologicalSpace M] {x : M}
    (hx : x ∈ manifoldInterior n M) :
    ∃ A : Opens M, x ∈ A ∧ Nonempty ((A : Set M) ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨e, he⟩ := hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source he))
  let β : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M :=
    (OpenPartialHomeomorph.univBall (e x) ε).trans e.symm
  have hβ : β.source = univ := by
    refine eq_univ_of_forall fun v ↦ ⟨by simp, hball ?_⟩
    rw [← OpenPartialHomeomorph.univBall_target _ hε]
    exact (OpenPartialHomeomorph.univBall (e x) ε).map_source (by simp)
  have h := β.isOpenEmbedding hβ
  exact ⟨⟨range β, h.isOpen_range⟩, ⟨0, by simp [β, e.left_inv he]⟩,
    ⟨h.isEmbedding.toHomeomorph.symm⟩⟩

variable {g p : ℕ} {F : Type*} [TopologicalSpace F]

/-- A punctured closed surface is Hausdorff. -/
theorem IsPuncturedClosedSurface.t2Space (h : IsPuncturedClosedSurface g p F) : T2Space F := by
  obtain ⟨S, _, hS, V, -, ⟨f⟩⟩ := h
  have := hS.orientable.1.t2Space
  exact f.isEmbedding.t2Space

/-- Every point of a punctured closed surface has a chart into the plane. -/
theorem IsPuncturedClosedSurface.mem_manifoldInterior (h : IsPuncturedClosedSurface g p F) (x : F) :
    x ∈ manifoldInterior 2 F := by
  obtain ⟨S, _, hS, V, -, ⟨f⟩⟩ := h
  have := hS.orientable.1.t2Space
  have hi : (f x : S) ∈ manifoldInterior 2 S := by
    by_contra hb
    exact hS.boundaryComponents.some.isEmpty.false (ConnectedComponents.mk ⟨_, hb⟩)
  obtain ⟨e, he⟩ := hi
  have hne : Nonempty F := ⟨x⟩
  let j : OpenPartialHomeomorph F S :=
    ((V.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal).comp
      f.isOpenEmbedding).toOpenPartialHomeomorph _
  exact ⟨j.trans e, mem_univ _, he⟩

/-- Every point of a punctured closed surface has an open neighbourhood homeomorphic to the
plane. -/
theorem IsPuncturedClosedSurface.exists_opens_homeomorph (h : IsPuncturedClosedSurface g p F)
    (x : F) : ∃ A : Opens F, x ∈ A ∧ Nonempty ((A : Set F) ≃ₜ EuclideanSpace ℝ (Fin 2)) :=
  exists_opens_homeomorph_of_mem_interior (h.mem_manifoldInterior x)

/-- A punctured closed surface with a point is path connected. -/
theorem IsPuncturedClosedSurface.pathConnectedSpace (h : IsPuncturedClosedSurface g p F) (x : F) :
    PathConnectedSpace F := by
  obtain ⟨S, _, hS, V, -, ⟨f⟩⟩ := h
  have := hS.orientable.1.t2Space
  have := hS.connectedSpace
  choose e he using fun y : S ↦ (show y ∈ manifoldInterior 2 S by
    by_contra hb
    exact hS.boundaryComponents.some.isEmpty.false (ConnectedComponents.mk ⟨_, hb⟩))
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := mem_range_self }
  have hc : IsPreconnected ((univ : Set S) \ V) :=
    isPreconnected_diff_finite (E := EuclideanSpace ℝ (Fin 2))
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      isOpen_univ isPreconnected_univ V.finite_toSet
  rw [← compl_eq_univ_sdiff] at hc
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have := V.finite_toSet.isClosed.isOpen_compl.locallyPathConnectedSpace
  have := Subtype.preconnectedSpace hc
  have : ConnectedSpace ((V : Set S)ᶜ : Set S) := ⟨⟨f x⟩⟩
  have : PathConnectedSpace ((V : Set S)ᶜ : Set S) :=
    pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact f.symm.surjective.pathConnectedSpace f.symm.continuous

end Canon

end
