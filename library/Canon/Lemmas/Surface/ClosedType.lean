/-
Closed surfaces among the surfaces of finite type.
-/
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TypeCompact

/-!
# Closed surfaces among the surfaces of finite type

A surface of type `(g, 0, 0)` is closed: every point has a neighbourhood homeomorphic to an open
subset of the plane.  A compact surface with at least one boundary circle has points without
such a neighbourhood, so it is not closed, whatever the genus; neither is a space that is not
compact.

## Main results

* `Surface.IsOfType.isPlanarAt_of_closed`: a surface of type `(g, 0, 0)` is planar at every
  point.
* `Surface.IsOfType.not_closed_of_pos`: a surface of type `(g, n, 0)` with `n ≠ 0` has type
  `(g', 0, 0)` for no `g'`.
* `Surface.not_isOfType_annulus_closed`, `Surface.not_isOfType_complex_closed`: the closed
  annulus and the plane are not closed surfaces.
-/

namespace Surface

/-- A closed surface is planar at every point. -/
theorem IsOfType.isPlanarAt_of_closed {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : IsOfType S g 0 0) (s : S) : IsPlanarAt s := by
  obtain ⟨D, P, hD, hdisj, hDP, hP, ⟨e⟩⟩ := h
  have hP' : P = ∅ := Finset.card_eq_zero.1 hP
  subst hP'
  have h1 := forall_isPlanarAt_iff_of_homeomorph (M := standard g) D
    ((∅ : Finset (standard g)) : Set (standard g))
    (fun x => StandardModel.exists_chart g x) (fun j => (hD j).continuous)
    (fun j => (hD j).injective) hdisj (Finset.finite_toSet _) hDP e
  exact h1.2 rfl s

/-- A compact surface with a boundary circle is not a closed surface of any genus. -/
theorem IsOfType.not_closed_of_pos {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (h : IsOfType S g n 0) (hn : n ≠ 0) (g' : ℕ) : ¬ IsOfType S g' 0 0 := by
  intro h'
  obtain ⟨D, P, hD, hdisj, hDP, hP, ⟨e⟩⟩ := h
  have hP' : P = ∅ := Finset.card_eq_zero.1 hP
  subst hP'
  have h1 := forall_isPlanarAt_iff_of_homeomorph (M := standard g) D
    ((∅ : Finset (standard g)) : Set (standard g))
    (fun x => StandardModel.exists_chart g x) (fun j => (hD j).continuous)
    (fun j => (hD j).injective) hdisj (Finset.finite_toSet _) hDP e
  exact hn (h1.1 h'.isPlanarAt_of_closed)

/-- The closed annulus `Circle × [0, 1]` is not a closed surface. -/
theorem not_isOfType_annulus_closed (g : ℕ) : ¬ IsOfType (Circle × unitInterval) g 0 0 :=
  isOfType_cylinder.not_closed_of_pos two_ne_zero g

/-- The plane is not a closed surface: it is not compact. -/
theorem not_isOfType_complex_closed (g : ℕ) : ¬ IsOfType ℂ g 0 0 := fun h =>
  (not_compactSpace_iff.2 inferInstance) h.compactSpace

end Surface
