import Canon.Lemmas.QuantumTeichmuller.GraphSymmetry

/-!
# The half-turn of the square and the triangulations of the square

Every ideal triangulation of the square, whatever its indexing, has the four sides among its
edges, and the half-turn of the square carries it to a triangulation with the same edges.

## Main results

* `FareySet.Polygon.isEdge_side`: the sides of the square are edges of every triangulation.
* `FareySet.Polygon.isEdge_squareRotation_sq_smul_iff`: the half-turn preserves the set of the
  edges of every triangulation of the square.
-/

namespace FareySet

namespace Polygon

open IdealTriangulation

attribute [local instance] btwDecidable sbtwDecidable

/-- No pair of vertices of the square crosses a side of the square. -/
theorem not_crosses_side (k a b : Fin 4) : ¬ Crosses s(k, k + 1) s(a, b) := by
  rw [crosses_iff]
  revert k a b
  decide

/-- Every side of the square is an edge of every triangulation of the square. -/
theorem isEdge_side (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
    (k : Fin 4) : T.IsEdge s(k, k + 1) := by
  by_contra hn
  have hnone : T.label s(k, k + 1) = none := by
    rwa [IsEdge, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hn
  have hne : ∀ x : Fin 4, x ≠ x + 1 := by decide
  have hd : ¬ (s(k, k + 1) : Sym2 (Fin 4)).IsDiag := by
    rw [Sym2.mk_isDiag_iff]
    exact hne k
  obtain ⟨t, -, ht⟩ := T.exists_crosses s(k, k + 1) hd hnone
  induction t using Sym2.ind with
  | _ a b => exact not_crosses_side k a b ht

/-- A pair of vertices of the square and its image under the half-turn are the same diagonal, or
two sides, or two pairs of equal vertices. -/
theorem half_turn_cases (a b : Fin 4) :
    s(a + 2, b + 2) = s(a, b) ∨
      ((∃ k : Fin 4, s(a, b) = s(k, k + 1)) ∧ ∃ k : Fin 4, s(a + 2, b + 2) = s(k, k + 1)) ∨
      a = b := by
  revert a b
  decide

/-- The half-turn of the square carries every triangulation of the square to a triangulation
with the same edges. -/
theorem isEdge_squareRotation_sq_smul_iff
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
    (s : Sym2 (Fin 4)) : ((squareRotation * squareRotation) • T).IsEdge s ↔ T.IsEdge s := by
  induction s using Sym2.ind with
  | _ a b =>
    have h1 : ((squareRotation * squareRotation) • T).IsEdge s(a, b) ↔
        T.IsEdge s(a + 2, b + 2) := by
      have e : ∀ x : Fin 4, (finRotate 4 * finRotate 4).symm x = x + 2 := by decide
      change (T.label s((finRotate 4 * finRotate 4).symm a,
        (finRotate 4 * finRotate 4).symm b)).isSome ↔ _
      rw [e, e]
      rfl
    rw [h1]
    rcases half_turn_cases a b with h | ⟨⟨k, hk⟩, k', hk'⟩ | rfl
    · rw [h]
    · rw [hk, hk']
      exact ⟨fun _ => isEdge_side T k, fun _ => isEdge_side T k'⟩
    · have hd : ∀ x : Fin 4, ¬ T.IsEdge s(x, x) := fun x hx => by
        rw [IsEdge, T.label_eq_none_of_isDiag _ (Sym2.mk_isDiag_iff.2 rfl)] at hx
        exact Bool.false_ne_true hx
      exact ⟨fun h => (hd _ h).elim, fun h => (hd _ h).elim⟩

end Polygon

end FareySet
