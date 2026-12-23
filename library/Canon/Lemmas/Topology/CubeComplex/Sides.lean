/-
Squares of cube complexes.
-/
import Canon.Lemmas.Topology.CubeComplex.Subcube
import Canon.Topology.SpecialCubeComplex

/-!
# Squares of cube complexes

Opposite and parallel edges stay so when reversed, and two adjacent ends are two sides of a
square, which has two further sides leading from their far ends to one vertex.
-/

universe u

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X}

/-- Reversing twice gives the oriented edge back. -/
@[simp] theorem End.reverse_reverse (a : K.End) : a.reverse.reverse = a := by
  simp [End.reverse]

/-- Adjacency of ends is symmetric. -/
theorem Adjacent.symm {a b : K.End} (h : K.Adjacent a b) : K.Adjacent b a :=
  ⟨h.1.symm, h.2.choose, h.2.choose_spec.choose,
    h.2.choose_spec.choose_spec.trans (Set.pair_comm a b)⟩

/-- Opposite sides are opposite when both are reversed. -/
theorem IsOpposite.reverse {a b : K.End} (h : K.IsOpposite a b) :
    K.IsOpposite a.reverse b.reverse := by
  obtain ⟨e, c, i, j, hij, ha, hb⟩ := h
  obtain rfl := ha.eq_side
  obtain rfl := hb.eq_side
  rw [← K.side_update, ← K.side_update, Function.update_of_ne hij,
    Function.update_comm hij.symm]
  refine ⟨e, Function.update c i (!c i), i, j, hij, K.isEdgeAt_side _ _ _, ?_⟩
  rw [Function.update_of_ne hij.symm]
  exact K.isEdgeAt_side _ _ _

/-- Parallel oriented edges stay parallel when both are reversed. -/
theorem Parallel.reverse {a b : K.End} (h : K.Parallel a b) :
    K.Parallel a.reverse b.reverse := by
  induction h with
  | rel a b h => exact .rel _ _ h.reverse
  | refl a => exact .refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- Two adjacent ends at a vertex are sides of a square, whose two other sides lead from their
far ends to one vertex. -/
theorem Adjacent.exists_square {a b : K.End} (h : K.Adjacent a b) :
    ∃ a' b' : K.End, K.IsOpposite a a' ∧ K.IsOpposite b b' ∧
      b'.origin = a.reverse.origin ∧ a'.origin = b.reverse.origin ∧
      a'.reverse.origin = b'.reverse.origin := by
  obtain ⟨hne, e, c, hc⟩ := h
  obtain ⟨i, hi⟩ : a ∈ K.endsAt e c := hc ▸ Set.mem_insert a {b}
  obtain ⟨j, hj⟩ : b ∈ K.endsAt e c := hc ▸ Set.mem_insert_of_mem a rfl
  have hij : i ≠ j := fun e' => hne (hi.eq_side.trans ((e' ▸ hj.eq_side :)).symm)
  obtain rfl := hi.eq_side
  obtain rfl := hj.eq_side
  refine ⟨K.side e (Function.update c j (!c j)) i, K.side e (Function.update c i (!c i)) j,
    ⟨e, c, i, j, hij, hi, K.isEdgeAt_side _ _ _⟩,
    ⟨e, c, j, i, hij.symm, hj, K.isEdgeAt_side _ _ _⟩, ?_, ?_, ?_⟩
  · rw [origin_side, origin_reverse_side]
  · rw [origin_side, origin_reverse_side]
  · rw [origin_reverse_side, origin_reverse_side, Function.update_of_ne hij,
      Function.update_of_ne hij.symm, Function.update_comm hij.symm]

end CubeComplex
