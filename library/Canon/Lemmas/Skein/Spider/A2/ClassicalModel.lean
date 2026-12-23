/-
Two state models of A2 webs over the integers.
-/
import Canon.Lemmas.WebCategory.StateSum
import Canon.Skein.Spider.A2Signature
import Mathlib.Tactic.FinCases

/-!
# Two state models of A2 webs

* `Skein.A2.classicalModel`: three states on a strand, arcs join equal states and a vertex is the
  sign `ε_{abc}`, the invariant tensors of `sl₃` at `q = 1`.
* `Skein.A2.diagonalModel`: the same arcs, a source with three equal states of weight one and a
  sink with three equal states of weight `-2`.  Its loop is `3` and its bigon `-2`, as in the
  classical model, but its square is not a sum of two pairings.
* `Skein.A2.classicalModel_isotopy`, `Skein.A2.diagonalModel_isotopy`: both are invariant under
  planar isotopy.
-/

namespace Skein.A2

open CategoryTheory PresentedBicategory PlanarWebSignature

/-- The signs of the tensor `ε_{abc}`, which is invariant under cyclic turns. -/
def levi : List (Fin 3 × Fin 3 × Fin 3 × ℤ) :=
  [(0, 1, 2, 1), (1, 2, 0, 1), (2, 0, 1, 1), (0, 2, 1, -1), (2, 1, 0, -1), (1, 0, 2, -1)]

/-- The invariant tensors of `sl₃` at `q = 1`: identity pairings and `ε` at both vertices. -/
def classicalValue : signature.Piece → List (Fin 3) → List (ℤ × List (Fin 3))
  | .cup _, _ => (List.finRange 3).map fun a => (1, [a, a])
  | .cap _, [a, b] => if a = b then [(1, [])] else []
  | .cap _, _ => []
  | .vertex _, _ => levi.map fun x => (x.2.2.2, [x.1, x.2.1, x.2.2.1])

/-- The strand model of `sl₃` at `q = 1`. -/
noncomputable def classicalModel : StrandModel ℤ Piece.dom (Piece.cod (S := signature)) (Fin 3) where
  ok _ _ := True
  loc := StateSum.locOf classicalValue
  loc_mem p t _ := by
    have key : ∀ q ∈ classicalValue p t, q.2.length = p.cod.length := by
      intro q hq
      rcases p with c | c | e
      · simp only [classicalValue, List.mem_map] at hq
        obtain ⟨a, -, rfl⟩ := hq
        rfl
      · match t, hq with
        | [a, b], hq =>
          simp only [classicalValue] at hq
          split_ifs at hq with hab
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            subst hq
            rfl
          · simp at hq
        | [], hq => simp [classicalValue] at hq
        | [_], hq => simp [classicalValue] at hq
        | _ :: _ :: _ :: _, hq => simp [classicalValue] at hq
      · simp only [classicalValue, List.mem_map] at hq
        obtain ⟨x, -, rfl⟩ := hq
        rfl
    rw [StateSum.locOf, StateSum.toFinsupp]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact Finsupp.single_mem_supported ℤ _
      (List.forall₂_iff_get.2 ⟨(key q hq).symm, fun _ _ _ => trivial⟩)

/-- The weights of the diagonal model: equal states at all ends, `-2` at a sink. -/
def diagonalValue : signature.Piece → List (Fin 3) → List (ℤ × List (Fin 3))
  | .vertex e, _ => (List.finRange 3).map fun a => (if e = 1 then 1 else -2, [a, a, a])
  | p, t => classicalValue p t

/-- The diagonal model. -/
noncomputable def diagonalModel : StrandModel ℤ Piece.dom (Piece.cod (S := signature)) (Fin 3) where
  ok _ _ := True
  loc := StateSum.locOf diagonalValue
  loc_mem p t ht := by
    rcases p with c | c | e
    · exact classicalModel.loc_mem (.cup c) t ht
    · exact classicalModel.loc_mem (.cap c) t ht
    · rw [StateSum.locOf, StateSum.toFinsupp]
      refine list_sum_mem fun x hx => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
      exact Finsupp.single_mem_supported ℤ _
        (List.forall₂_iff_get.2 ⟨rfl, fun _ _ _ => trivial⟩)

/-- The classical model is invariant under planar isotopy. -/
theorem classicalModel_isotopy {x y : List signature.Colour} {ρ : signature.Diagram ℤ}
    (hρ : ρ ∈ signature.isotopyRelations ℤ x y) {s : List (Fin 3)}
    (hs : s ∈ classicalModel.states x) :
    stateOp classicalModel.loc ρ (Finsupp.single s 1) = 0 := by
  have hs' := List.Forall₂.length_eq hs
  obtain ⟨u, w, hm, rfl⟩ := hρ
  cases hm with
  | exchange a p b p' c =>
    refine classicalModel.stateOp_exch (act := fun _ _ => ()) (reg := fun _ => ()) (a := ())
      (y := a ++ p.cod ++ b ++ p'.cod ++ c)
      ⟨a, p, b, p', c, ⟨rfl, rfl, by simp [List.append_assoc], rfl, rfl,
        by simp [List.append_assoc], by simp [isDiag_nil_iff]⟩, ⟨rfl, rfl,
        by simp [List.append_assoc], rfl, rfl, by simp [List.append_assoc],
        by simp [isDiag_nil_iff]⟩, ?_⟩ hs
    simp [layerProd]
  | zigzagLeft c =>
    refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue
      [(1, [([], .cup c, [c]), ([c], .cap (signature.dual c), [])]), (-1, [])] s
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'.symm
    rcases Int.units_eq_one_or c with rfl | rfl <;> fin_cases i <;> decide
  | zigzagRight c =>
    refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue
      [(1, [([c], .cup (signature.dual c), []), ([], .cap c, [c])]), (-1, [])] s
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'.symm
    rcases Int.units_eq_one_or c with rfl | rfl <;> fin_cases i <;> decide
  | turn e c t h =>
    obtain rfl := List.length_eq_zero_iff.1 hs'.symm
    obtain ⟨rfl, rfl⟩ := List.cons.inj h.symm
    refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue
      [(1, [([], .cup (-c), []), ([-c], .vertex c, [c]), ([], .cap (-c), [c, c, c])]),
        (-1, [([], .vertex c, [])])] []
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    rcases Int.units_eq_one_or c with rfl | rfl <;> decide

/-- The diagonal model is invariant under planar isotopy. -/
theorem diagonalModel_isotopy {x y : List signature.Colour} {ρ : signature.Diagram ℤ}
    (hρ : ρ ∈ signature.isotopyRelations ℤ x y) {s : List (Fin 3)}
    (hs : s ∈ diagonalModel.states x) :
    stateOp diagonalModel.loc ρ (Finsupp.single s 1) = 0 := by
  have hs' := List.Forall₂.length_eq hs
  obtain ⟨u, w, hm, rfl⟩ := hρ
  cases hm with
  | exchange a p b p' c =>
    refine diagonalModel.stateOp_exch (act := fun _ _ => ()) (reg := fun _ => ()) (a := ())
      (y := a ++ p.cod ++ b ++ p'.cod ++ c)
      ⟨a, p, b, p', c, ⟨rfl, rfl, by simp [List.append_assoc], rfl, rfl,
        by simp [List.append_assoc], by simp [isDiag_nil_iff]⟩, ⟨rfl, rfl,
        by simp [List.append_assoc], rfl, rfl, by simp [List.append_assoc],
        by simp [isDiag_nil_iff]⟩, ?_⟩ hs
    simp [layerProd]
  | zigzagLeft c =>
    refine StateSum.stateOp_eq_zero_of_evalTerms diagonalValue
      [(1, [([], .cup c, [c]), ([c], .cap (signature.dual c), [])]), (-1, [])] s
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'.symm
    rcases Int.units_eq_one_or c with rfl | rfl <;> fin_cases i <;> decide
  | zigzagRight c =>
    refine StateSum.stateOp_eq_zero_of_evalTerms diagonalValue
      [(1, [([c], .cup (signature.dual c), []), ([], .cap c, [c])]), (-1, [])] s
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'.symm
    rcases Int.units_eq_one_or c with rfl | rfl <;> fin_cases i <;> decide
  | turn e c t h =>
    obtain rfl := List.length_eq_zero_iff.1 hs'.symm
    obtain ⟨rfl, rfl⟩ := List.cons.inj h.symm
    refine StateSum.stateOp_eq_zero_of_evalTerms diagonalValue
      [(1, [([], .cup (-c), []), ([-c], .vertex c, [c]), ([], .cap (-c), [c, c, c])]),
        (-1, [([], .vertex c, [])])] []
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    rcases Int.units_eq_one_or c with rfl | rfl <;> decide

end Skein.A2
