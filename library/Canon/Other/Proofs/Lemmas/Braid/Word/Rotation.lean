import Canon.Other.Proofs.Lemmas.Braid.Closure.Switch
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Edges
import Mathlib.Data.List.Rotate

/-!
# Moving the first letters of a word to the end

Moving the first `m` letters of a word to its end renumbers the crossings of the closure, keeps
which crossing follows which, and so keeps the diagram.

## Main results

* `Canon.BraidWord.exists_rotationEquiv`
-/

namespace Canon.BraidWord

open BraidGroup

variable {n : ℕ}

/-- The first `m` letters moved to the end: the renumbering of the letters, under which the edges
and the free circles of the closure stay. -/
theorem exists_rotationEquiv (w : BraidWord n) {m : ℕ} (hm : m ≤ w.length) :
    ∃ σ : Fin w.length ≃ Fin (w.drop m ++ w.take m).length,
      (∀ c, (σ c : ℕ) = if (c : ℕ) < m then (c : ℕ) + (w.length - m) else (c : ℕ) - m) ∧
      (∀ c, (closureDiagram (w.drop m ++ w.take m)).isPositive (σ c) =
        w.closureDiagram.isPositive c) ∧
      (∀ x, Prod.map σ id (w.closureDiagram.edge x) =
        (closureDiagram (w.drop m ++ w.take m)).edge (Prod.map σ id x)) ∧
      w.closureDiagram.numFreeCircles = (closureDiagram (w.drop m ++ w.take m)).numFreeCircles := by
  set v : BraidWord n := w.drop m ++ w.take m with hv
  have hlen : v.length = w.length := by simp [hv]; omega
  let σ : Fin w.length ≃ Fin v.length :=
    { toFun := fun c => ⟨if (c : ℕ) < m then (c : ℕ) + (w.length - m) else (c : ℕ) - m, by
        have := c.isLt; split_ifs <;> omega⟩
      invFun := fun k => ⟨if (k : ℕ) < w.length - m then (k : ℕ) + m
        else (k : ℕ) - (w.length - m), by have := k.isLt; split_ifs <;> omega⟩
      left_inv := fun c => by
        have := c.isLt; ext; simp only; split_ifs <;> omega
      right_inv := fun k => by
        have := k.isLt; ext; simp only; split_ifs <;> omega }
  have hσ : ∀ c, (σ c : ℕ) = if (c : ℕ) < m then (c : ℕ) + (w.length - m) else (c : ℕ) - m :=
    fun c => rfl
  have hget : ∀ c, v.get (σ c) = w.get c := fun c => by
    have := c.isLt
    simp only [List.get_eq_getElem, hv, hσ, List.getElem_append, List.length_drop]
    split_ifs <;> simp only [List.getElem_drop, List.getElem_take] <;>
      first | omega | (congr 1; omega)
  have htouch : ∀ c p, v.Touches (σ c) p ↔ w.Touches c p := fun c p => by
    simp only [Touches, hget]
  have hrange : List.finRange v.length =
      ((List.finRange w.length).drop m ++ (List.finRange w.length).take m).map σ := by
    refine List.ext_getElem (by simp [hlen]; omega) fun i h₁ h₂ => Fin.ext ?_
    simp only [List.getElem_finRange, List.getElem_map, hσ, List.getElem_append,
      List.length_drop, List.length_finRange, Fin.val_cast]
    split_ifs <;> simp_all <;> omega
  have hnext : ∀ c p, w.Touches c p → v.nextCrossing p (σ c) = σ (w.nextCrossing p c) :=
    fun c p _ => by
    have hfilter : ((List.finRange v.length).filter fun c => v.Touches c p) =
        (((List.finRange w.length).drop m ++ (List.finRange w.length).take m).filter
          fun c => w.Touches c p).map σ := by
      rw [hrange, List.filter_map]
      refine congrArg (List.map σ) (List.filter_congr fun d _ => ?_)
      simp [htouch]
    rw [nextCrossing, hfilter, formPerm_map, nextCrossing]
    congr 2
    refine List.formPerm_eq_of_isRotated (List.Nodup.filter _ ?_) ?_
    · exact ((List.perm_append_comm.trans (.of_eq (List.take_append_drop m _))).nodup_iff).2
        (List.nodup_finRange _)
    · rw [List.filter_append]
      conv_rhs => rw [← List.take_append_drop m (List.finRange w.length), List.filter_append]
      exact List.isRotated_append
  refine ⟨σ, hσ, fun c => congrArg Prod.snd (hget c),
    edge_map_of_next Function.injective_id (fun c => congrArg (fun a => right a.1) (hget c))
      (fun c => congrArg (fun a => left a.1) (hget c)) (fun c => congrArg Prod.snd (hget c))
      hnext, ?_⟩
  show (Finset.univ.filter fun p => ∀ c, ¬ w.Touches c p).card =
    (Finset.univ.filter fun p => ∀ c, ¬ v.Touches c p).card
  refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
  rw [← σ.forall_congr_right (q := fun c => ¬ v.Touches c p)]
  simp only [htouch]

end Canon.BraidWord
