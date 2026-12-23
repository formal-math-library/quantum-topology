/-
Surfaces of type `(g, n, p)` are connected Hausdorff spaces, compact when `p = 0`.
-/
import Canon.Lemmas.Surface.ComplementConnected
import Canon.Lemmas.Surface.StandardSurface

/-!
# Compactness and connectedness of surfaces of finite type

A surface of type `(g, n, 0)` is homeomorphic to the standard closed surface of genus `g` with
`n` open discs removed, a closed subset of a compact space.  This file contains lemmas only:

* `Surface.IsOfType.compactSpace`: a surface without punctures is compact;
* `Surface.IsOfType.t2Space`: a surface of any type is Hausdorff;
* `Surface.IsOfType.connectedSpace`: a surface of any type is connected.
-/

namespace Surface

/-- A surface without punctures is compact. -/
theorem IsOfType.compactSpace {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (h : IsOfType S g n 0) : CompactSpace S := by
  obtain ⟨D, P, hD, -, -, hP, ⟨e⟩⟩ := h
  have hP' : P = ∅ := Finset.card_eq_zero.1 hP
  subst hP'
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  have hopen : IsOpen ((⋃ j, D j '' Metric.ball 0 1) ∪
      ((∅ : Finset (standard g)) : Set (standard g))) := by
    rw [Finset.coe_empty, Set.union_empty]
    exact isOpen_iUnion fun j => (hD j).isOpenMap _ Metric.isOpen_ball
  have : CompactSpace ↥((⋃ j, D j '' Metric.ball 0 1) ∪
      ((∅ : Finset (standard g)) : Set (standard g)))ᶜ :=
    isCompact_iff_compactSpace.1 hopen.isClosed_compl.isCompact
  exact e.symm.compactSpace

/-- A surface of any type is a Hausdorff space. -/
theorem IsOfType.t2Space {S : Type*} [TopologicalSpace S] {g n p : ℕ}
    (h : IsOfType S g n p) : T2Space S := by
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := h
  exact e.symm.t2Space

/-- A surface of any type is connected: removing open discs with disjoint closures and finitely
many points from the connected standard surface does not disconnect it. -/
theorem IsOfType.connectedSpace {S : Type*} [TopologicalSpace S] {g n p : ℕ}
    (h : IsOfType S g n p) : ConnectedSpace S := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  have : ConnectedSpace ↥((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (standard g)))ᶜ :=
    isConnected_iff_connectedSpace.1
      (StandardModel.isConnected_compl_discs_union g D hD hdisj P.finite_toSet hDP)
  exact e.symm.surjective.connectedSpace e.symm.continuous

end Surface
