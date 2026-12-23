import Canon.Other.Proofs.Lemmas.Manifold.Casson.HandlebodyMeeting
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree.Squashed
import Canon.Other.Proofs.Lemmas.Manifold.Casson.WordDifferential

/-!
# Word maps as maps of tuples of unit quaternions

The family of products of squashed letters begins at the word map, and the occurrences of a
generator in a word add up to its exponent sum.

## Main results

* `Canon.CassonHeegaard.letterFamily_zero_toQuaternion`
* `Canon.CassonHeegaard.sum_letterSign_eq_exponentSum`
-/

noncomputable section

open Quaternion
open scoped Quaternion

namespace Canon.CassonHeegaard

variable {ι : Type*} [DecidableEq ι] {m : ℕ} {δ : ℝ}

/-- The lists of letters of a family of words. -/
def letters (w : ι → FreeGroup ι) : ι → List (ι × Bool) := fun i => (w i).toWord

theorem sum_letterSign (e : ι ≃ Fin m) (k : ι) : ∀ l : List (ι × Bool),
    (∑ a : Fin l.length, if l[a].1 = k then (bif l[a].2 then (1 : ℤ) else -1) else 0) =
      exponentSum (e k) (FreeGroup.map e (FreeGroup.mk l))
  | [] => by simp [exponentSum, ← FreeGroup.one_eq_mk]
  | (j, b) :: l => by
    rw [show FreeGroup.mk ((j, b) :: l) = FreeGroup.mk [(j, b)] * FreeGroup.mk l from rfl,
      map_mul, exponentSum_mul, ← sum_letterSign e k l]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    congr 1
    cases b <;> simp [exponentSum, apply_ite Neg.neg] <;> split_ifs <;> simp_all

theorem sum_letterSign_eq_exponentSum (e : ι ≃ Fin m) (w : ι → FreeGroup ι) (i k : ι) :
    (∑ a, if letterVar (letters w) i a = k then letterSign (letters w) i a else 0) =
      exponentSum (e k) (FreeGroup.map e (w i)) := by
  conv_rhs => rw [← FreeGroup.mk_toWord (x := w i)]
  exact sum_letterSign e k (letters w i)

variable (w : ι → FreeGroup ι) (θ : ∀ i, Fin (letters w i).length → ℝ)

theorem letterFamily_zero_toQuaternion (u : SUTwoTuple ι) (i : ι) :
    letterFamily δ (letters w) θ 0 (fun j => toQuaternion (u j)) i =
      toQuaternion (wordMap w u i) := by
  rw [letterFamily_zero fun j => toQuaternion_ne_zero (u j), wordMap]
  conv_rhs => rw [← FreeGroup.mk_toWord (x := w i), FreeGroup.lift_mk, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  rw [unitize_of_norm_eq_one (norm_toQuaternion _), Function.comp_apply]
  cases p.2
  · simp only [letterPow, cond_false]
    rw [toQuaternion_apply, toQuaternion_apply, coe_inv]
    obtain ⟨-, a10⟩ := CharacterVariety.suTwo_apply (u p.1)
    ext <;> simp [matrixQuaternion, Matrix.star_apply, a10]
  · rfl

end Canon.CassonHeegaard

end
