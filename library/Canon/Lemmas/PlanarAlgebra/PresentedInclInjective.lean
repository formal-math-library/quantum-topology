/-
The algebras of a presented planar algebra form an increasing union.
-/
import Canon.Lemmas.PlanarAlgebra.PresentedAct

/-!
# Adding a string is injective on a presented planar algebra

An annular tangle takes the last string of a `(k + 1)`-tangle away again: it leads the lower end
of that string round the right to the top edge of the outer rectangle, and joins its upper end to
the upper end on its left.  On a tangle with an added straight string this leaves a zigzag, so the
tangle comes back.  Annular tangles act on the algebras of a planar algebra given by labels and
relations, so adding a string has a left inverse there.  The annular tangle needs a string beside
the added one, so this starts at `k = 1`.

## Main statements

* `PlanarAlgebraB.AnnularTangle.exists_act_addStrand`: an annular tangle that takes an added
  string away.
* `PlanarAlgebraB.Presented.incl_injective`: the maps between the algebras of a planar algebra
  given by labels and relations are injective from the first one on.
-/

universe u w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

/-- An annular tangle that takes away a string added on the right of a tangle with at least one
string. -/
theorem AnnularTangle.exists_act_addStrand (k : ℕ) :
    ∃ A : AnnularTangle L (k + 2) (k + 1), ∀ T : TangleB L false (k + 1) (k + 1),
      A.act T.addStrand = T := by
  have hv : Valid (L := Holed L) false (k + 1)
      [Slice.cap k, (0, Sum.inr ⟨k + 2, none⟩), Slice.cup (k + 1)] (k + 1) ∧
      holes (L := L) [Slice.cap k, (0, Sum.inr ⟨k + 2, none⟩), Slice.cup (k + 1)] = [k + 2] := by
    refine ⟨⟨Nat.le_succ k, ⟨?_, rfl⟩, ?_, ?_⟩, rfl⟩
    · show 0 + (k + 2) ≤ k + 1 - 0 + 2
      omega
    · show k + 1 + 2 ≤ k + 1 - 0 + 2 - (k + 2) + (k + 2)
      omega
    · show k + 1 - 0 + 2 - (k + 2) + (k + 2) - 2 + 0 = k + 1
      omega
  refine ⟨ofWord _ hv, ?_⟩
  rintro ⟨t, ht⟩
  have hf : Valid false (k + 1) (fill t
      [Slice.cap k, (0, Sum.inr ⟨k + 2, none⟩), Slice.cup (k + 1)]) (k + 1) :=
    Valid.fill (ht.add_right 1) hv.1 fun n hn => List.mem_singleton.1 (hv.2 ▸ hn)
  have e : fill t [Slice.cap k, (0, Sum.inr ⟨k + 2, none⟩), Slice.cup (k + 1)] =
      [Slice.cap k] ++ (t.map (Slice.shift 0) ++ [(0 + (k + 1) + 0, Sum.inl false)]) ++ [] := by
    simp [fill, Slice.fill, Slice.cap, Slice.cup]
  have e0 : t.map (Slice.shift 0) = t := by
    rw [List.map_congr_left (g := id) fun g _ => ?_, List.map_id]
    rcases g with ⟨i, t⟩
    show (0 + i, t) = (i, t)
    rw [Nat.zero_add]
  rw [e] at hf
  have h := IsotopicB.block_up t 0 0 (Sum.inl false) ht [Slice.cap k] [] hf
  have hf' := (IsotopicB.valid_iff h).1 hf
  refine Eq.trans (congrArg (Quot.mk _) (Subtype.ext e) : _ = TangleB.ofWord _ hf) ?_
  refine (h.ofWord_eq hf hf').trans (TangleB.ofWord_eq_of_step hf' ht ?_)
  refine ⟨[], t, [Slice.cap k, Slice.cup (k + 1)], [], ?_, rfl, Or.inl ⟨⟨k, Or.inl rfl⟩, rfl⟩⟩
  simp [e0, Slice.cup]

namespace Presented

variable (K : Type w) [CommRing K]
  (R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j)))

/-- Adding a string on the right is injective on the planar algebra with labels `L` and relations
`R`, from the algebra of the tangles with one string on. -/
theorem incl_injective (k : ℕ) : Function.Injective (incl K R (k + 1)) := by
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_addStrand (L := L) k
  obtain ⟨F, hF⟩ := exists_act K R A
  refine Function.LeftInverse.injective (g := F) fun x => ?_
  obtain ⟨x, rfl⟩ := mk_surjective K R (k + 1) x
  induction x using MonoidAlgebra.induction_on with
  | of T => rw [incl_mk_of_tangle, hF, hA]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul c x hx => rw [map_smul, map_smul, map_smul, hx]

end Presented

end PlanarAlgebraB
