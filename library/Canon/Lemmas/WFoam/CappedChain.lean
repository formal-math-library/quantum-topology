import Canon.Lemmas.WFoam.CappedWen
import Canon.Lemmas.WKnot.ChainWeight

/-!
# The wheels on the capped strand are no combinations of relations

Let the capped strand carry, from its tangle end to the cap, the tails of the arrows
`0, …, n - 1`, the head of the arrow `n`, the heads of the arrows `0, …, n - 1` and the tail of the
arrow `n`.  For `n ≥ 1` this diagram is, up to a sign and up to the relations, the wheel with
`n + 1` spokes, and it is no linear combination of the relations of arrow diagrams on foam
skeleta: its weight is not zero.  If neighbouring heads could be exchanged, the head of the arrow
`n` would move next to the cap, and the diagram would vanish.
-/

namespace WFoamB

open Diagram

namespace CappedStrand

/-- For `n ≥ 1` the diagram on the capped strand with the tails of `n` arrows, the head of one
more, the heads of the `n` arrows and the tail of the last is no linear combination of the
relations of arrow diagrams, with or without wens and with or without RI. -/
theorem single_chain_notMem_span {n : ℕ} (hn : n ≠ 0) (o ri : Bool) :
    Finsupp.single (Diagram.mk 1 [] 1 [(End.tangle 0, (List.range n).map Mark.over ++
        Mark.under n :: ((List.range n).map Mark.under ++ [Mark.over n]), End.cap 0)] []
          (List.replicate (n + 1) ())) (1 : ℚ) ∉ Submodule.span ℚ (ArrowRel ℚ o ri) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hd : Diagram.mk 1 [] 1 [(End.tangle 0, (List.range (k + 1)).map Mark.over ++
      Mark.under (k + 1) :: ((List.range (k + 1)).map Mark.under ++ [Mark.over (k + 1)]),
        End.cap 0)] [] (List.replicate (k + 1 + 1) ()) =
      ArrowSpace.cappedWord (WKnot.chainWord (k + 1)) := by
    have hl : (WKnot.chainWord (k + 1)).length / 2 = k + 1 + 1 := by
      rw [length_chainWord]; omega
    have hm := map_ofEnd_chainWord k
    rw [List.append_assoc] at hm
    unfold ArrowSpace.cappedWord
    rw [hl]
    exact congrArg (fun w => Diagram.mk 1 [] 1 [(End.tangle 0, w, End.cap 0)] []
      (List.replicate (k + 1 + 1) ())) hm.symm
  have hw : ArrowSpace.cappedWeight
      (ArrowSpace.of ℚ true (ArrowSpace.cappedWord (WKnot.chainWord (k + 1)))) ≠ 0 := by
    have h : ArrowSpace.cappedWeight (ArrowSpace.of ℚ true (ArrowSpace.cappedWord
        (wheelChains [k]))) = WKnot.ArrowSpace.killArrow (WKnot.wordWeight (wheelChains [k])) :=
      ArrowSpace.cappedWeight_of_cappedWord ⟨_, ArrowSpace.isValid_wheelChains [k]⟩
    have e : wheelChains [k] = WKnot.chainWord (k + 1) := List.append_nil _
    rw [e, WKnot.killArrow_wordWeight_chainWord] at h
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (MvPolynomial.X_ne_zero _)
  have hsub : ArrowRel ℚ o ri ⊆ ArrowRel ℚ o := by
    rintro r ((((((h | h) | h) | h) | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, h.2⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [hd]
  intro h
  have h0 : ArrowSpace.of ℚ o (ArrowSpace.cappedWord (WKnot.chainWord (k + 1))) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.span_le.2
      (hsub.trans (ArrowSpace.subset_ideal ℚ o)) h)
  cases o
  · rw [← ArrowSpace.cappedWeightWen_of_cappedWord, h0, map_zero] at hw
    exact hw rfl
  · rw [h0, map_zero] at hw
    exact hw rfl

end CappedStrand

end WFoamB
