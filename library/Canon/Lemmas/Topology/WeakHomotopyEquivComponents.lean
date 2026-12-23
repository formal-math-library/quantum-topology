import Canon.Lemmas.Topology.WeakHomotopyEquivHomeomorph
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Weak homotopy equivalences and path components; one-point compactifications of points

* `ContinuousMap.IsWeakHomotopyEquiv.joined_of_joined_apply`,
  `ContinuousMap.IsWeakHomotopyEquiv.exists_joined_apply`: a weak homotopy equivalence is
  injective and surjective on path components.
* `ContinuousMap.isWeakHomotopyEquiv_of_unique`: a map between one-point spaces is a weak
  homotopy equivalence.
* `Joined.eq_in_totallyDisconnectedSpace`: points of a totally disconnected space that are
  joined by a path are equal.
* `OnePoint.eq_infty_or_eq_coe`, `OnePoint.discreteTopology_of_subsingleton`: the one-point
  compactification of a space with at most one point is a discrete space with at most two
  points.
-/

open scoped Topology.Homotopy ContinuousMap unitInterval OnePoint

universe u v

section WeakEquivalence

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A weak homotopy equivalence is injective on path components. -/
theorem ContinuousMap.IsWeakHomotopyEquiv.joined_of_joined_apply {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquiv) {x y : X} (h : Joined (f x) (f y)) : Joined x y := by
  obtain ⟨p⟩ := h
  exact Quotient.exact (hf.1.1 (a₁ := ZerothHomotopy.mk x) (a₂ := ZerothHomotopy.mk y)
    (ZerothHomotopy.sound p))

/-- A weak homotopy equivalence is surjective on path components. -/
theorem ContinuousMap.IsWeakHomotopyEquiv.exists_joined_apply {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquiv) (y : Y) : ∃ x, Joined (f x) y := by
  obtain ⟨a, ha⟩ := hf.1.2 (ZerothHomotopy.mk y)
  induction a using ZerothHomotopy.rec with
  | mk x => exact ⟨x, Quotient.exact ha⟩

/-- A map between one-point spaces is a weak homotopy equivalence. -/
theorem ContinuousMap.isWeakHomotopyEquiv_of_unique [Unique X] [Unique Y] (f : C(X, Y)) :
    f.IsWeakHomotopyEquiv := by
  have h : f = ((Homeomorph.homeomorphOfUnique X Y : X ≃ₜ Y) : C(X, Y)) := by
    ext x
    exact Subsingleton.elim _ _
  rw [h]
  exact Homeomorph.isWeakHomotopyEquiv _

/-- Points of a totally disconnected space that are joined by a path are equal. -/
theorem Joined.eq_in_totallyDisconnectedSpace [TotallyDisconnectedSpace X] {x y : X}
    (h : Joined x y) : x = y := by
  obtain ⟨p⟩ := h
  have hr : (Set.range p).Subsingleton := (isPreconnected_range p.continuous).subsingleton
  simpa using hr ⟨0, rfl⟩ ⟨1, rfl⟩

end WeakEquivalence

namespace OnePoint

variable {S : Type u} [TopologicalSpace S]

omit [TopologicalSpace S] in
/-- A point of the one-point compactification of a space with at most one point is the point
at infinity or the given point. -/
theorem eq_infty_or_eq_coe [Subsingleton S] (s : S) (p : OnePoint S) :
    p = ∞ ∨ p = (s : OnePoint S) := by
  induction p using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe x => exact Or.inr (congrArg _ (Subsingleton.elim x s))

/-- The one-point compactification of a space with at most one point is discrete. -/
theorem discreteTopology_of_subsingleton [Subsingleton S] : DiscreteTopology (OnePoint S) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun p => ?_
  induction p using OnePoint.rec with
  | infty =>
    refine (isOpen_iff_of_mem (Set.mem_singleton _)).mpr ⟨?_, ?_⟩
    · rw [coe_preimage_infty, Set.compl_empty]
      exact isClosed_univ
    · exact (Set.subsingleton_of_subsingleton).isCompact
  | coe x =>
    have h : ({(x : OnePoint S)} : Set (OnePoint S)) = (↑) '' (Set.univ : Set S) := by
      rw [Set.image_univ]
      ext p
      constructor
      · rintro rfl
        exact ⟨x, rfl⟩
      · rintro ⟨y, rfl⟩
        exact congrArg _ (Subsingleton.elim y x)
    rw [h]
    exact isOpen_image_coe.mpr isOpen_univ

end OnePoint
