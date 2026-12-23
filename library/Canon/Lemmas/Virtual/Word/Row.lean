/-
The word of a virtual braid that realises a signed Gauss code.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Tail
import Canon.Lemmas.Virtual.Word.CodeForm

/-!
# The closed virtual braid of a signed Gauss code

A signed Gauss code is realised by a virtual braid whose first row carries its crossings and whose
further letters are virtual.  Modulo the moves of virtual letters its word is the class that the
code gives.

## Main results

* `Virtual.BraidWord.exists_mk_eq_codeForm`: the word.
-/

open Braid BraidGroup MarkedWord Reidemeister SharedLemmas.CodeRealisation

namespace Virtual.BraidWord

variable {n : ℕ}

/-- A row of classical letters on strands of their own. -/
theorem mk_row (L : List (Fin (n - 1) × Bool)) (hL : L.Pairwise fun a b => a.1.val + 2 ≤ b.1.val) :
    mk (L.map fun a => (a.1, some a.2)) =
      form (L.map fun a => (a.2, left a.1, right a.1)) (L.map fun a => adjSwap n a.1).prod := by
  induction L with
  | nil => simp [form, contactProd]
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.pairwise_cons.1 hL
    have h : (L.map fun b => (b.2, left b.1, right b.1)).map (ren (adjSwap n a.1)) =
        L.map fun b => (b.2, left b.1, right b.1) := by
      rw [List.map_map]
      refine List.map_congr_left fun b hb => ?_
      have hab := ha b hb
      refine Prod.ext rfl (Prod.ext (Equiv.swap_apply_of_ne_of_ne ?_ ?_)
        (Equiv.swap_apply_of_ne_of_ne ?_ ?_)) <;> rw [Ne, Fin.ext_iff] <;>
          simp only [left, right] <;> omega
    rw [List.map_cons, mk_cons, ih hL, mk_some, form, form, List.map_cons, List.map_cons,
      contactProd_cons, List.prod_cons, map_mul, Units.val_mul, mul_assoc, mul_assoc,
      ← mul_assoc (permHom n (adjSwap n a.1)).val, permHom_mul_contactProd, h, mul_assoc]

/-- Words of virtual letters. -/
theorem mk_virtual (v : List (Fin (n - 1) × Bool)) :
    mk (v.map fun a => (a.1, none)) = permHom n (v.map fun a => adjSwap n a.1).prod := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.map_cons, mk_cons, ih, ← permHom_adjSwap, List.map_cons, List.prod_cons, map_mul,
      Units.val_mul]

/-- The strands go down a word by the inverse of its permutation. -/
theorem bottom_prod (v : List (Fin (n - 1) × Bool)) (p : Fin n) :
    bottom v ((v.map fun a => adjSwap n a.1).prod p) = p := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change bottom v (adjSwap n a.1 _) = p
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    unfold adjSwap
    rw [Equiv.swap_apply_self]
    exact ih

/-- Every signed Gauss code is realised by a closed virtual braid whose word has the class of the
code. -/
theorem exists_mk_eq_codeForm {m : ℕ} (G : GaussCode (Fin m)) :
    ∃ (A : Fin m × Bool ≃ Fin (m * 2)) (w : BraidWord (m * 2)), mk w = codeForm G A ∧
      (closureDiagram w.toBraid).loops = 0 ∧
      G.Iso (Arrow.diagramCode
        (closedPicture w.toBraid w.isVirtual w.get_toBraid_of_isVirtual G.loops)) := by
  obtain ⟨A, hA⟩ := exists_row_equiv G.sgn
  obtain ⟨D, hD⟩ := exists_row_equiv fun c => !G.sgn c
  obtain ⟨v, hv, hπ⟩ := exists_bottom_eq (D.symm.trans (G.nxt.trans A))
  let i : Fin m → Fin (m * 2 - 1) := fun c => ⟨2 * c.val, by omega⟩
  set L : List (Fin (m * 2 - 1) × Bool) := List.ofFn fun c => (i c, G.sgn c) with hL
  have hpair : L.Pairwise fun a b => a.1.val + 2 ≤ b.1.val := by
    rw [hL, List.pairwise_ofFn]
    intro c d hcd
    have hcd' : c.val < d.val := hcd
    simp only [i]
    omega
  have hA0 : ∀ c, A (c, !G.sgn c) = left (i c) := fun c => Fin.ext (by
    rw [hA]
    simp [left, i])
  have hA1 : ∀ c, A (c, G.sgn c) = right (i c) := fun c => Fin.ext (by
    rw [hA]
    simp [right, i])
  have hD0 : ∀ c, D (c, G.sgn c) = left (i c) := fun c => Fin.ext (by
    rw [hD]
    simp [left, i])
  have hD1 : ∀ c, D (c, !G.sgn c) = right (i c) := fun c => Fin.ext (by
    rw [hD]
    simp [right, i])
  set w : BraidWord (m * 2) :=
    L.map (fun a => (a.1, some a.2)) ++ v.map fun a => (a.1, none) with hw
  have hv' : v.map (fun a => (a.1, false)) = v := by
    conv_rhs => rw [← List.map_id v]
    exact List.map_congr_left fun a ha => Prod.ext rfl (hv a ha).symm
  have htb : w.toBraid = L ++ v := by
    rw [hw, toBraid, List.map_append, List.map_map, List.map_map]
    exact congrArg₂ (· ++ ·) (List.map_id L) hv'
  have hlen : w.toBraid.length = m + v.length := by simp [htb, hL]
  have hget : ∀ (j : Fin w.toBraid.length) (hj : j.val < m),
      w.toBraid.get j = (i ⟨j.val, hj⟩, G.sgn ⟨j.val, hj⟩) := fun j hj => by
    refine (List.getElem_of_eq htb _).trans ?_
    simp [hL, hj]
  refine ⟨A, w, ?_, ?_, ?_⟩
  · have h1 : L.map (fun a => (a.2, left a.1, right a.1)) = List.ofFn (codeContact G A) := by
      rw [hL, List.map_ofFn]
      exact congrArg List.ofFn (funext fun c => Prod.ext rfl (Prod.ext (hA0 c).symm (hA1 c).symm))
    have h2 : ∀ r, (L.map fun a => adjSwap (m * 2) a.1).prod (D r) = A r := by
      intro ⟨c, b⟩
      have h5 : (L.map fun a => adjSwap (m * 2) a.1).Pairwise Equiv.Perm.Disjoint := by
        refine List.pairwise_map.2 (hpair.imp fun {a b} hab => Equiv.Perm.disjoint_swap_swap ?_)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Fin.ext_iff,
          List.nodup_nil, not_false_eq_true, and_true]
        omega
      have h6 : adjSwap (m * 2) (i c) ∈ L.map fun a => adjSwap (m * 2) a.1 :=
        List.mem_map.2 ⟨(i c, G.sgn c), List.mem_ofFn.2 ⟨c, rfl⟩, rfl⟩
      have h7 := Equiv.Perm.eq_on_support_mem_disjoint h6 h5
      have h8 : left (i c) ≠ right (i c) := by
        rw [Ne, Fin.ext_iff]
        simp [left, right]
      rcases Bool.eq_or_eq_not b (G.sgn c) with rfl | rfl
      · rw [hD0, hA1, ← h7 _ (Equiv.Perm.mem_support.2 ?_)]
        · exact Equiv.swap_apply_left _ _
        · exact fun h => h8 (h.symm.trans (Equiv.swap_apply_left _ _))
      · rw [hD1, hA0, ← h7 _ (Equiv.Perm.mem_support.2 ?_)]
        · exact Equiv.swap_apply_right _ _
        · exact fun h => h8 ((Equiv.swap_apply_right _ _).symm.trans h)
    have h3 : (L.map fun a => adjSwap (m * 2) a.1).prod *
        (v.map fun a => adjSwap (m * 2) a.1).prod = (A.permCongr G.nxt)⁻¹ := by
      refine Equiv.ext fun p => ?_
      obtain ⟨r, hr⟩ := D.surjective ((v.map fun a => adjSwap (m * 2) a.1).prod p)
      have h4 := bottom_prod v p
      rw [← hr, hπ] at h4
      rw [Equiv.Perm.mul_apply, ← hr, h2, ← h4]
      change _ = A (G.nxt.symm (A.symm (A (G.nxt (D.symm (D r))))))
      simp
    rw [mk_append, mk_row L hpair, mk_virtual, codeForm, form, form, h1, mul_assoc, ← Units.val_mul,
      ← map_mul, h3]
  · rw [loops_closureDiagram_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ hq
    have hq2 : q.val / 2 < m := by omega
    refine hq ⟨q.val / 2, by omega⟩ ?_
    unfold Touches
    rw [hget _ hq2]
    simp only [i]
    omega
  · refine iso_diagramCode_closedPicture G hA hD (by omega) hget (fun r => ?_) _ fun j => ?_
    · rw [htb, List.drop_left' (by simp [hL]), hπ]
      simp
    · change (w[j.val]'(w.length_toBraid ▸ j.isLt)).2.isNone = true ↔ m ≤ j.val
      simp only [hw]
      rw [List.getElem_append]
      split_ifs with h
      · simpa [hL] using h
      · simpa [hL] using h

end Virtual.BraidWord
