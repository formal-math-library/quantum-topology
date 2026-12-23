/-
The boundary of a set of faces.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cap
import Canon.Lemmas.NormalSurfaces.Knottedness.PatternGraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# The boundary of a set of faces

In lakes that meet lakes only, take a set of whole regions. Going round a vertex one enters the
set as often as one leaves it, so evenly many edges of its boundary begin there.

## Main results

* `PatternedComplex.HasSeparateCaps.even_card_face_boundary`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

/-- **Evenly many edges of the boundary of a set of regions begin at a vertex.** -/
theorem HasSeparateCaps.even_card_face_boundary (hsep : C.HasSeparateCaps)
    (F : Fin C.size → Prop) (hF : ∀ x, C.kind x = .lake → (F (C.next x) ↔ F x)) (d : Fin C.size) :
    Even (Nat.card {e // (C.kind e = .lake ∧ ¬ (F e ↔ F (C.boundaryMate e))) ∧
      C.vertexSetoid d e}) := by
  classical
  let S : Finset (Fin C.size) :=
    Finset.univ.filter fun e => C.kind e = .lake ∧ C.vertexSetoid d e
  let g : Fin C.size → ZMod 2 := fun e => if F e then 1 else 0
  have hturn : ∀ e ∈ S, C.turn e ∈ S := fun e he => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    refine ⟨(C.turn_apply e).symm ▸ (C.kind_next _).trans (hsep e he.1), Setoid.trans' _ he.2 ?_⟩
    exact (vertexSetoid_of_sameCycle_turn (by rw [he.1]; decide)
      ((Perm.SameCycle.refl _ _).apply_right)).1
  have hsum : ∑ e ∈ S, g (C.turn e) = ∑ e ∈ S, g e := by
    rw [← Finset.sum_image (f := g) (g := C.turn) (fun x _ y _ e => C.turn.injective e),
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hturn)
        (Finset.card_image_of_injective _ C.turn.injective).ge]
  refine (ZMod.natCast_eq_zero_iff_even).1 ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    show (Finset.univ.filter fun e => (C.kind e = .lake ∧ ¬ (F e ↔ F (C.boundaryMate e))) ∧
        C.vertexSetoid d e) = S.filter fun e => ¬ (F e ↔ F (C.boundaryMate e)) from
      Finset.ext fun e => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_right_comm],
    ← Finset.sum_boole]
  refine (Finset.sum_congr rfl fun e he => ?_).trans ((Finset.sum_add_distrib
    (f := g) (g := fun e => g (C.turn e))).trans ?_)
  · have hk : C.kind (C.boundaryMate e) = .lake :=
      hsep e (Finset.mem_filter.1 he).2.1
    simp only [g, C.turn_apply, hF _ hk]
    by_cases h₁ : F e <;> by_cases h₂ : F (C.boundaryMate e) <;>
      simp [h₁, h₂, CharTwo.add_self_eq_zero]
  · rw [hsum, CharTwo.add_self_eq_zero]

end NormalSurfaces.Knottedness.PatternedComplex
