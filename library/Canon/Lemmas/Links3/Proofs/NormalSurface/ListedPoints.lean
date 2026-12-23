import Canon.Lemmas.Links3.Proofs.NormalSurface.ListedMatching
import Canon.Published3.NormalSurface.SolutionSpace

/-!
# The points of a listed normal surface on the edges

A certificate that a knot is trivial lists the tetrahedra of a complex and values at their disc
types. The points that these values leave on an edge of a tetrahedron are the official ones, and the
weight of an edge is their number in the first listed tetrahedron at it.

## Main results

* `Published3.Links.ListedPoints.crossingIn_eq_points`: the points on an edge of a tetrahedron.
* `Published3.Links.ListedPoints.weightOf_eq_points`: the weight of an edge.
-/

open Function Canon.Complexity.NormalDisc TuraevViro

namespace Published3.Links.ListedPoints

open ListedMatching

variable {V : Type} [DecidableEq V] {l : List (Tet V)} (x : Fin l.length × Fin 7 → ℕ)
  {i : Fin l.length} (hc : Injective (corner l i)) {M : Type*} [TopologicalSpace M]
  {T : GluedTetrahedra M} {y : DiscWeights T ℤ} {t : T.Tet}
  (hy : ∀ u, y t u = x (i, finSumFinEquiv u)) {a b : Fin 4} (hab : a ≠ b)

/-- Whether a part separates the ends of an edge does not depend on the names of the vertices. -/
theorem separates_map {c : Fin 4 → V} (hc : Injective c) (U e : List (Fin 4)) :
    separates (U.map c) (e.map c) = separates U e := by
  have h : ∀ x, isIn (U.map c) (c x) = isIn U x := fun x => by
    rw [Bool.eq_iff_iff]
    simp [isIn, hc.eq_iff]
  simp only [separates, List.filter_map, List.length_map, comp_def, h]

include hc hy in
/-- **Points on an edge of a tetrahedron.** Let the official disc weights `y` have at the
tetrahedron `t` the values that are listed at the `i`-th tetrahedron. Then the points on each of its
edges are the official ones. -/
theorem crossingIn_eq_points (hl : l.Nodup) :
    crossingIn (coordinateList l x) (l.get i) [corner l i a, corner l i b] =
      y.points t ⟨{a, b}, Finset.card_pair hab⟩ := by
  have hsum : crossingIn (coordinateList l x) (l.get i) [corner l i a, corner l i b] =
      ∑ j, ∑ k, if decide (l.get j = l.get i) &&
        separates ((sideList k).map (corner l j)) [corner l i a, corner l i b] then
          (x (j, k) : ℤ) else 0 := by
    simp only [crossingIn, sumWhere, coordinateList, List.flatMap, List.map_flatten,
      List.sum_flatten, List.map_map, Fin.sum_univ_def, Bool.cond_eq_ite]
    rfl
  rw [hsum, Finset.sum_eq_single i]
  · have hs (k : Fin 7) : separates ((sideList k).map (corner l i)) [corner l i a, corner l i b] =
        separates (sideList k) [a, b] := separates_map hc (sideList k) [a, b]
    have h₁ : ∀ a b : Fin 4, a ≠ b → ∀ c : Fin 4,
        separates (sideList (finSumFinEquiv (n := 3) (.inl c))) [a, b] =
          decide (c ∈ ({a, b} : Finset _)) := by
      decide
    have h₂ : ∀ (a b : Fin 4) (h : a ≠ b) (j : Fin 3),
        separates (sideList (finSumFinEquiv (.inr j))) [a, b] =
          decide (j ≠ TetEdge.parameterIndex ⟨{a, b}, Finset.card_pair h⟩) := by
      decide
    simp only [decide_true, Bool.true_and, hs, DiscWeights.points, hy]
    refine ((finSumFinEquiv (m := 4) (n := 3)).sum_comp _).symm.trans ?_
    rw [Fintype.sum_sum_type]
    simp only [h₁ a b hab, h₂ a b hab, decide_eq_true_eq, ← Finset.sum_filter,
      Finset.filter_univ_mem]
  · intro j _ hj
    have hne : l.get j ≠ l.get i := fun h => hj (List.nodup_iff_injective_get.1 hl h)
    exact Finset.sum_eq_zero fun k _ => if_neg fun h =>
      hne (of_decide_eq_true (Bool.and_eq_true_iff.1 h).1)
  · simp

include hc hy in
/-- **The weight of an edge** is the official number of points on it in the first listed tetrahedron
that contains it. -/
theorem weightOf_eq_points (hl : l.Nodup)
    (hi : ∀ j < i, ¬ (corner l i a ∈ vertices (l.get j) ∧ corner l i b ∈ vertices (l.get j))) :
    weightOf l (coordinateList l x) [corner l i a, corner l i b] =
      y.points t ⟨{a, b}, Finset.card_pair hab⟩ := by
  have h : (l.filter fun q => isPartOf [corner l i a, corner l i b] (vertices q)).head? =
      some (l.get i) := by
    rw [List.head?_filter, List.find?_eq_some_iff_getElem]
    have hp (q : Tet V) : isPartOf [corner l i a, corner l i b] (vertices q) = true ↔
        corner l i a ∈ vertices q ∧ corner l i b ∈ vertices q := by
      simp [isPartOf, isIn]
    have hm (c : Fin 4) : corner l i c ∈ vertices (l.get i) := by
      fin_cases c <;> simp [corner, vertices]
    refine ⟨(hp _).2 ⟨hm a, hm b⟩, i, i.2, rfl, fun j hj => ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    exact fun h => hi ⟨j, hj.trans i.2⟩ hj ((hp _).1 h)
  rw [← crossingIn_eq_points x hc hy hab hl, weightOf, List.head?_map, h]
  rfl

end Published3.Links.ListedPoints
