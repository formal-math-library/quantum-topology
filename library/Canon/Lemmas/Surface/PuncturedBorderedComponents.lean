/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Surface.PuncturedBordered
import Canon.Lemmas.Surface.PuncturedFiniteType

/-!
# The connected components of a punctured bordered surface

A compact surface minus a finite set of points has finitely many connected components: finitely
many of them cover the compact surface together with one small neighbourhood of each removed
point, and such a neighbourhood, which stays connected when its point is removed, lies in one
component.  So a punctured bordered surface has finitely many components.  Each of them is open
and closed, as in every surface.

## Main statements

* `Surface.isClopen_connectedComponent`: the connected components of a surface are open and
  closed.
* `Surface.finite_connectedComponents_of_finite_compl`: a subset of a compact surface with a
  finite complement has finitely many connected components.
* `Surface.IsPuncturedBordered.t2Space`: a punctured bordered surface is Hausdorff.
* `Surface.IsPuncturedBordered.finite_connectedComponents`: a punctured bordered surface has
  finitely many connected components.
-/

open Set Function Topology

open scoped Manifold ContDiff

universe u

namespace Surface

/-- The connected components of a surface are open and closed. -/
theorem isClopen_connectedComponent {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (x : S) : IsClopen (connectedComponent x) :=
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩

/-- A subset of a compact surface whose complement is finite has finitely many connected
components. -/
theorem finite_connectedComponents_of_finite_compl {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T1Space K] [ChartedSpace (EuclideanHalfSpace 2) K] {V : Set K}
    (hV : Vᶜ.Finite) : Finite (ConnectedComponents V) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) K
  have hVo : IsOpen V := compl_compl V ▸ hV.isClosed.isOpen_compl
  -- a neighbourhood of every removed point that stays connected without the point
  have hW : ∀ p : K, (Vᶜ \ {p})ᶜ ∈ 𝓝 p := fun p =>
    (hV.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  choose D hDo hpD hDW hDc using fun p => exists_isOpen_diff_singleton_isPreconnected p (hW p)
  have hDV : ∀ p, D p \ {p} ⊆ V := fun p z hz => by
    by_contra hzV
    exact hDW p hz.1 ⟨hzV, hz.2⟩
  -- finitely many components cover the rest
  have hA : IsCompact (⋃ p ∈ Vᶜ, D p)ᶜ :=
    (isOpen_biUnion fun p _ => hDo p).isClosed_compl.isCompact
  have hAV : (⋃ p ∈ Vᶜ, D p)ᶜ ⊆ V := fun x hx => by
    by_contra hxV
    exact hx (mem_biUnion hxV (hpD x))
  obtain ⟨t, htA, hcov⟩ := hA.elim_nhds_subcover (connectedComponentIn V) fun x hx =>
    hVo.connectedComponentIn.mem_nhds (mem_connectedComponentIn (hAV hx))
  -- the finite set of base points: those of the cover, and one in every punctured neighbourhood
  have hz : ∀ p, ∃ z, (D p \ {p}).Nonempty → z ∈ D p \ {p} := fun p => by
    by_cases h : (D p \ {p}).Nonempty
    · exact ⟨h.some, fun _ => h.some_mem⟩
    · exact ⟨p, fun h' => absurd h' h⟩
  choose z hz using hz
  have hT : (↑t ∪ z '' Vᶜ : Set K).Finite := t.finite_toSet.union (hV.image z)
  have key : ∀ x ∈ V, ∃ y ∈ (↑t ∪ z '' Vᶜ : Set K), y ∈ V ∧ x ∈ connectedComponentIn V y := by
    intro x hx
    by_cases hxA : x ∈ (⋃ p ∈ Vᶜ, D p)ᶜ
    · obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (hcov hxA)
      exact ⟨y, Or.inl hyt, hAV (htA y hyt), hxy⟩
    · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (not_not.1 hxA)
      have hxD : x ∈ D p \ {p} := ⟨hxp, fun h => hp (h ▸ hx)⟩
      exact ⟨z p, Or.inr (mem_image_of_mem z hp), hDV p (hz p ⟨x, hxD⟩),
        (hDc p).subset_connectedComponentIn (hz p ⟨x, hxD⟩) (hDV p) hxD⟩
  have := hT.to_subtype
  refine Finite.of_surjective (fun y : {y : (↑t ∪ z '' Vᶜ : Set K) // (y : K) ∈ V} =>
    ConnectedComponents.mk (⟨y.1, y.2⟩ : V)) fun c => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, hyT, hyV, hxy⟩ := key x hx
  refine ⟨⟨⟨y, hyT⟩, hyV⟩, ?_⟩
  rw [connectedComponentIn_eq_image hyV] at hxy
  obtain ⟨x', hx', hxx⟩ := hxy
  have : x' = ⟨x, hx⟩ := Subtype.ext hxx
  exact (ConnectedComponents.coe_eq_coe'.2 (this ▸ hx')).symm

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- A punctured bordered surface is Hausdorff: it is homeomorphic to an open subset of a compact
Hausdorff surface. -/
protected theorem IsPuncturedBordered.t2Space (hS : IsPuncturedBordered o) : T2Space S := by
  obtain ⟨K, _, _, _, oK, P, U, e, _, _, -⟩ := hS
  exact e.toHomeomorph.isEmbedding.t2Space

/-- A punctured bordered surface has finitely many connected components. -/
theorem IsPuncturedBordered.finite_connectedComponents (hS : IsPuncturedBordered o) :
    Finite (ConnectedComponents S) := by
  obtain ⟨K, _, _, _, oK, P, U, e, _, _, hP, -, -, hU, -⟩ := hS
  have hfin : Finite (ConnectedComponents (U : Set K)) :=
    finite_connectedComponents_of_finite_compl (by rw [hU, compl_compl]; exact hP)
  refine Finite.of_surjective e.symm.continuous.connectedComponentsMap fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact ⟨ConnectedComponents.mk (e x), by
    rw [Continuous.connectedComponentsMap, Continuous.connectedComponentsLift_apply_coe]
    simp⟩

end Surface
