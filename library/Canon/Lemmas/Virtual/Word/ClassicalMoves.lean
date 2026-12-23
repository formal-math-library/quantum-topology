/-
Classical moves of the words of virtual braids.
-/
import Canon.Lemmas.Virtual.Word.Moves

/-!
# Classical moves of closed virtual braids

A generator cancels its inverse, the generators satisfy the braid relation, and a classical letter
on one further strand may be added: the closures represent the same virtual link.

## Main results

* `Virtual.OrientedDiagram.DetourEquivalent.equivalent`: virtual moves keep the virtual link.
* `Virtual.BraidWord.equivalent_cancel`: a generator and its inverse cancel.
* `Virtual.BraidWord.equivalent_braid`: the braid relation.
* `Virtual.BraidWord.equivalent_stabilise`: classical stabilisation.
-/

open Diagram Braid

namespace Virtual

/-- Diagrams joined by isotopies and virtual moves represent the same virtual link. -/
theorem OrientedDiagram.DetourEquivalent.equivalent {X Y : OrientedDiagram}
    (h : X.DetourEquivalent Y) : X.Equivalent Y :=
  h.mono fun _ _ h => h.elim .inl fun h => .inr (.inr (.inr (.inr h)))

namespace BraidWord

variable {n : ℕ}

/-- A generator and its inverse cancel. -/
theorem equivalent_cancel (u : BraidWord n) (i : Fin (n - 1)) (b : Bool) :
    OrientedDiagram.Equivalent (closure (u ++ [(i, some b), (i, some !b)])) (closure u) := by
  have h := u.length_toBraid
  have hlen : (u.toBraid ++ [(i, true), (i, !true)]).length =
      (u ++ [(i, some b), (i, some !b)]).length := by simp [h]
  have hupper : kind _ hlen (Cancel.upper u.toBraid i true) = some b := by
    simp [kind, Cancel.upper, h]
  have hlower : kind _ hlen (Cancel.lower u.toBraid i true) = some !b := by
    simp [kind, Cancel.lower, h]
  refine .trans _ _ _ (.symm _ _ (.rel _ _ (.inl (isPlanarIsotopic_closure
    (by simp [map_fst_toBraid]) hlen)))) (.trans _ (picture u.toBraid (kind u u.length_toBraid)) _
      (.symm _ _ (.rel _ _ (.inr (.inr (.inl (.inl
        ⟨(Cancel.upper u.toBraid i true, 3), (Cancel.lower u.toBraid i true, 1),
          ⟨Cancel.upper_ne_lower _ _ _, Cancel.edge_upper_zero u.toBraid i true,
            Cancel.edge_lower_two u.toBraid i true⟩, congrArg Option.isNone hupper,
          congrArg Option.isNone hlower, ?_, erases_picture
            (Cancel.erasesVia_upper_lower u.toBraid i true) fun j => kind_append _ _ j _ rfl⟩))))))
      (.rel _ _ (.inl (isPlanarIsotopic_closure (map_fst_toBraid u) _))))
  change (decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) == (kind _ hlen _).getD false) ≠
    (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (kind _ hlen _).getD false)
  rw [hupper, hlower]
  cases b <;> decide

/-- **The braid relation.**  Three generators `i`, `i + 1`, `i` may be replaced by `i + 1`, `i`,
`i + 1`. -/
theorem equivalent_braid (u : BraidWord n) {i j : Fin (n - 1)} (hij : i.val + 1 = j.val) :
    OrientedDiagram.Equivalent (closure (u ++ [(i, some true), (j, some true), (i, some true)]))
      (closure (u ++ [(j, some true), (i, some true), (j, some true)])) := by
  have h := u.length_toBraid
  have hlen : (u.toBraid ++ [(i, true), (j, true), (i, true)]).length =
      (u ++ [(i, some true), (j, some true), (i, some true)]).length := by simp [h]
  have hlen' : (u.toBraid ++ [(j, true), (i, true), (j, true)]).length =
      (u ++ [(j, some true), (i, some true), (j, some true)]).length := by simp [h]
  have hfirst : kind _ hlen (Triple.first u.toBraid i j i) = some true := by
    simp [kind, Triple.first, h]
  have hsecond : kind _ hlen (Triple.second u.toBraid i j i) = some true := by
    simp [kind, Triple.second, h]
  have hthird : kind _ hlen (Triple.third u.toBraid i j i) = some true := by
    simp [kind, Triple.third, h]
  refine .trans _ _ _ (.symm _ _ (.rel _ _ (.inl (isPlanarIsotopic_closure
    (by simp [map_fst_toBraid]) hlen)))) (.trans _
      (picture _ (kind (u ++ [(j, some true), (i, some true), (j, some true)]) hlen')) _
      (.rel _ _ (.inr (.inr (.inr (.inl (.inl
        ⟨(Triple.third u.toBraid i j i, 1), (Triple.first u.toBraid i j i, 3),
          (Triple.second u.toBraid i j i, 2), ⟨(Triple.first_ne_third _ i j i).symm,
            Triple.first_ne_second _ i j i, (Triple.second_ne_third _ i j i).symm,
            closureEdge_symm (Triangle.iji_edge_first_three _ i j hij),
            Triangle.iji_edge_first_zero _ i j hij, Triangle.iji_edge_second_three _ i j hij⟩,
          congrArg Option.isNone hthird, congrArg Option.isNone hfirst,
          congrArg Option.isNone hsecond, ?_, flipsAt_picture u.toBraid hij
            (kind_flipCrossing u i j (some true) (some true) (some true) hlen hlen')⟩))))))
      (.rel _ _ (.inl (isPlanarIsotopic_closure (by simp [map_fst_toBraid]) hlen'))))
  change ¬ (_ ∧ (decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) == (kind _ hlen _).getD false) =
    (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) == (kind _ hlen _).getD false))
  rw [hfirst, hsecond]
  exact fun h => absurd h.2 (by decide)

/-- **Classical stabilisation.**  A classical crossing with one further strand at the end of the
word is a curl. -/
theorem equivalent_stabilise (u : BraidWord n) (i : Fin (n + 1 - 1)) (hi : i.val + 1 = n)
    (b : Bool) : OrientedDiagram.Equivalent (closure (u.lift ++ [(i, some b)])) (closure u) := by
  have h := u.length_toBraid
  have hlen : (succWord u.toBraid ++ [(i, true)]).length = (u.lift ++ [(i, some b)]).length := by
    rw [List.length_append, length_succWord, h]
    simp [lift]
  refine .trans _ _ _ (.symm _ _ (.rel _ _ (.inl (isPlanarIsotopic_closure
    (by simp [succWord, toBraid, lift]) hlen)))) (.trans _
      (picture u.toBraid (kind u u.length_toBraid)) _ (.symm _ _ (.rel _ _ (.inr (.inl (.inl
        ⟨(Stabilise.last u.toBraid i true, 0), Stabilise.edge_last_zero hi, ?_,
          erases_picture (Stabilise.erasesVia u.toBraid i true hi) fun j => ?_⟩)))))
      (.rel _ _ (.inl (isPlanarIsotopic_closure (map_fst_toBraid u) _))))
  · show (kind _ hlen (Stabilise.last u.toBraid i true)).isNone = false
    unfold kind
    simp only [List.get_eq_getElem, Fin.val_cast, Stabilise.last_val, h]
    simp [lift]
  · have hj : j.val < u.length := h ▸ j.isLt
    have h1 : ((Stabilise.isWordPrefix u.toBraid i true).head j).val = j.val := rfl
    unfold kind
    simp only [List.get_eq_getElem, Fin.val_cast, h1]
    simp [lift, hj, List.getElem_append_left]

end BraidWord

end Virtual
