import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Words
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Classes

/-!
# Long words

Closing up respects isotopy of long words, and the short-circuit word of straight strands is the
straight line.
-/

namespace Canon.SlicedTangle

/-- Long words that are isotopic close to isotopic words. -/
theorem plainIsotopic_closeLong {l l' : CodeValue.Word}
    (e : PlainIsotopic [downEnd] [downEnd] l l') :
    PlainIsotopic [] [] (closeLong l) (closeLong l') := by
  have h₁ : IsPath (Coupon := NoCoupon Unit) [] [⟨[], .cup upEnd, []⟩] [upEnd, downEnd] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  have h₂ : IsPath (Coupon := NoCoupon Unit) [upEnd, downEnd] [⟨[], .cap upEnd, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  exact ((PlainIsotopic.refl h₁).append (((e.whisker [upEnd] []).cast rfl rfl).append (.refl h₂)))

/-- The empty short-circuit braid closes to the long straight line. -/
theorem plainIsotopic_shortCircuitWord_nil : ∀ k : ℕ,
    PlainIsotopic [downEnd] [downEnd] (shortCircuitWord ([] : BraidWord (2 * k + 1))) []
  | 0 => .refl rfl
  | k + 1 => by
    have p₁ : IsPath (Coupon := NoCoupon Unit) [downEnd] [⟨[], .cup downEnd, [downEnd]⟩]
        [downEnd, upEnd, downEnd] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
    have p₂ : IsPath (Coupon := NoCoupon Unit) [downEnd, upEnd, downEnd]
        [⟨[downEnd], .cap upEnd, []⟩] [downEnd] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
    have h := ((PlainIsotopic.refl p₁).append ((plainIsotopic_shortCircuitWord_nil k).whisker
      [downEnd, upEnd] [])).append (.refl p₂)
    have z := (WordIsotopic.of_move (s := [downEnd]) (t := [downEnd])
      (Or.inl (Move.zigzagRight (Coupon := NoCoupon Unit) downEnd))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip])
      rfl).plain
    simp only [shortCircuitWord, shortCircuitBottom, shortCircuitTop, braidSlices, TangleEnd.flip,
      Bool.not_false, List.map_append, List.map_nil, List.nil_append, List.cons_append,
      List.append_assoc] at h z ⊢
    exact h.trans z

end Canon.SlicedTangle
