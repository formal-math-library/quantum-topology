import Canon.Other.Proofs.Manifold.Surface.PolygonGluing
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin

/-!
# Going around a polygon of a gluing
-/

namespace Canon.PolygonGluing

variable (G : PolygonGluing)

/-- Steps around a polygon shift the number of a side. -/
theorem next_iterate_side (p : G.Face) (i : Fin (G.numSides p)) (j : ℕ) :
    (⇑G.next)^[j] (G.side ⟨p, i⟩) = G.side ⟨p, (⇑(finRotate _))^[j] i⟩ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, next_side, Function.iterate_succ_apply']

/-- Rotating the numbers `j` times adds `j`. -/
theorem val_finRotate_iterate {n : ℕ} (i : Fin n) (j : ℕ) :
    ((⇑(finRotate n))^[j] i : ℕ) = (i + j) % n := by
  induction j with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ j ih =>
    have : NeZero n := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
    rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih, Fin.val_one',
      Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

/-- A whole turn brings a side back. -/
theorem next_iterate_numSides (p : G.Face) (i : Fin (G.numSides p)) :
    (⇑G.next)^[G.numSides p] (G.side ⟨p, i⟩) = G.side ⟨p, i⟩ := by
  rw [next_iterate_side]
  congr 2
  exact Fin.ext (by rw [val_finRotate_iterate]; simp [Nat.mod_eq_of_lt i.isLt])

/-- A product around a polygon, begun at any side, is the product over its sides. -/
theorem prod_range_next_iterate {M : Type*} [CommMonoid M] (f : G.Edge × Bool → M) (p : G.Face)
    (i : Fin (G.numSides p)) :
    ((List.range (G.numSides p)).map fun j => f ((⇑G.next)^[j] (G.side ⟨p, i⟩))).prod =
      ∏ a, f (G.side ⟨p, a⟩) := by
  have : NeZero (G.numSides p) := ⟨(G.numSides_pos p).ne'⟩
  rw [show (List.range (G.numSides p)).map (fun j => f ((⇑G.next)^[j] (G.side ⟨p, i⟩))) =
      (List.finRange (G.numSides p)).map fun j => f (G.side ⟨p, i + j⟩) from ?_]
  · rw [← Fin.prod_univ_def]
    exact Fintype.prod_equiv (Equiv.addLeft i) _ _ fun _ => rfl
  · rw [← List.map_coe_finRange_eq_range, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    rw [Function.comp_apply, next_iterate_side]
    congr 3
    exact Fin.ext (by rw [val_finRotate_iterate, Fin.val_add])

/-- The product over all sides of all polygons is the product over the oriented edges. -/
theorem prod_sides {M : Type*} [CommMonoid M] (f : G.Edge × Bool → M) :
    (∏ p, ∏ a, f (G.side ⟨p, a⟩)) = ∏ d, f d := by
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_equiv G.side _ _ fun _ => rfl

end Canon.PolygonGluing
