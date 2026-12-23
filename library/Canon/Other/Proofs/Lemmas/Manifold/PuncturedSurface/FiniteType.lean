import Canon.Other.Proofs.Lemmas.FactorizationHomology.PuncturedSurface
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.Rank
import Canon.Other.Proofs.Skein.Curves

/-!
# Punctured closed surfaces as surfaces of finite type

A surface of genus `g` with `p` punctures is a connected surface of finite type, in every
universe.

## Main results

* `Canon.IsPuncturedClosedSurface.isFiniteTypeSurface`
* `Canon.IsPuncturedClosedSurface.connectedSpace`
* `Canon.IsFiniteTypeSurface.exists_isPuncturedClosedSurface`
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Canon

variable {g p : ℕ} {F : Type*} [TopologicalSpace F]

/-- A surface `F_{g,p}` is a surface of finite type. -/
theorem IsPuncturedClosedSurface.isFiniteTypeSurface [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    (h : IsPuncturedClosedSurface g p F) : IsFiniteTypeSurface (𝓡 2) F := by
  obtain ⟨S, _, hS, V, -, ⟨f⟩⟩ := h
  choose e he using hS.mem_manifoldInterior
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := mem_range_self }
  exact ⟨finrank_euclideanSpace_fin, S, inferInstance, inferInstance, hS.compactSpace,
    hS.orientable.1.t2Space, hS.connectedSpace, hS.orientable, V, ⟨f⟩⟩

/-- A surface `F_{g,p}` is connected, in particular not empty. -/
theorem IsPuncturedClosedSurface.connectedSpace (h : IsPuncturedClosedSurface g p F) :
    ConnectedSpace F := by
  obtain ⟨x⟩ : Nonempty F := by
    obtain ⟨S, _, hS, V, -, ⟨f⟩⟩ := h
    have := hS.connectedSpace
    obtain ⟨y⟩ := ‹ConnectedSpace S›.toNonempty
    obtain ⟨e, he⟩ := hS.mem_manifoldInterior y
    obtain ⟨z, hz⟩ : ((V : Set S)ᶜ).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
      refine infinite_of_mem_nhds (e y) (e.open_target.mem_nhds (e.map_source he)) ?_
      rw [← e.image_source_eq_target]
      exact ((hne ▸ V.finite_toSet : (univ : Set S).Finite).subset (subset_univ _)).image e
    exact ⟨f.symm ⟨z, hz⟩⟩
  have := h.pathConnectedSpace x
  infer_instance

/-- A surface of finite type is an `F_{g,p}` for some `g` and `p`. -/
theorem IsFiniteTypeSurface.exists_isPuncturedClosedSurface {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H F] (h : IsFiniteTypeSurface I F) :
    ∃ g p : ℕ, IsPuncturedClosedSurface g p F := by
  obtain ⟨-, S, _, _, _, _, hS, ho, V, hf⟩ := h
  obtain ⟨x⟩ := hS.toNonempty
  obtain ⟨g, b, hgb, -, -⟩ := ho.exists_isSurfaceOfType x
  have : IsEmpty (manifoldBoundary 2 S) :=
    Set.isEmpty_coe_sort.2
      (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace)
  obtain rfl : b = 0 := by
    obtain ⟨e⟩ := hgb.boundaryComponents
    by_contra hb
    obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe (e.symm ⟨0, Nat.pos_of_ne_zero hb⟩)
    exact IsEmpty.false y
  exact ⟨g, V.card, S, inferInstance, hgb, V, rfl, hf⟩

end Canon

end
