import Canon.Other.Proofs.Lemmas.Braid.Traced.Invariance
import Canon.Other.Proofs.Lemmas.Braid.Traced.ClosureSlices

/-!
# The braid of the closure diagram of a word

The nested minima make a half twist of the open strands, each letter puts its generator on top of
it and the nested maxima take the half twist away again, so the braid of the closure diagram of a
word is the word.
-/

namespace Canon.TracedBraid

open BraidGroup SlicedTangle

variable {n : ℕ}

/-- The braid below the nested minima of `n` downward ends. -/
def halfTwist : ∀ n, BraidGroup n
  | 0 => 1
  | n + 1 => widen (halfTwist n) * path (n + 1) 0 n

theorem downs_replicate (k : ℕ) (a : TangleEnd Unit) :
    downs (List.replicate k a) = k * downCount a.2 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]; ring

theorem ups_replicate (k : ℕ) (a : TangleEnd Unit) :
    ups (List.replicate k a) = k * upCount a.2 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]; ring

theorem eval_cupsWord (k : ℕ) :
    eval (cupsWord (List.replicate k ((), false))) ⟨0, 1⟩ = ⟨k, halfTwist k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', cupsWord_append, eval_append, ih, BraidWord.dualEnds_replicate]
    simp only [cupsWord, List.map_cons, List.map_nil, Slice.whisker, List.append_nil, eval,
      evalSlice, downs_replicate, ups_replicate, downCount, upCount, cond_false, mul_one, mul_zero]
    simp only [cup, path_self, inv_one, mul_one, halfTwist, shift_eq_conj, mul_assoc,
      mul_inv_cancel_left]

theorem eval_capsWord (k : ℕ) (h : k ≤ n) (β : BraidGroup n) :
    eval (capsWord (List.replicate k ((), false))) ⟨n, β * inclusion h (halfTwist k)⟩ =
      ⟨n, β⟩ := by
  induction k with
  | zero => simp [capsWord, eval, halfTwist]
  | succ k ih =>
    rw [List.replicate_succ', capsWord_append, eval_append, BraidWord.dualEnds_replicate]
    simp only [capsWord, List.map_nil, List.nil_append, List.map_cons, Slice.whisker,
      List.append_nil, eval, evalSlice, Slice.src, Generator.src, TangleEnd.flip, downs_append,
      downs_cons, downs_nil, downs_replicate, ups_replicate, downCount, upCount, cond_false,
      cond_true, Bool.not_false, mul_one, mul_zero, add_zero]
    refine (congrArg (eval _) ?_).trans (ih (by omega))
    refine congrArg (Sigma.mk n)
        (?_ : path n k (k + 1 - 1) * (β * inclusion h (halfTwist (k + 1))) *
      (path n 0 (k + 1 - 1))⁻¹ = _)
    rw [Nat.add_sub_cancel, path_self, one_mul, halfTwist, map_mul,
      inclusion_widen h (by omega), inclusion_path h (Or.inl (Nat.lt_succ_self k))]
    group

theorem eval_letterSlices (l : List (Fin (n - 1) × Bool)) (β : BraidGroup n) :
    eval (l.map (BraidWord.closureLetterSlice n)) ⟨n, β⟩ = ⟨n, ofWord l.reverse * β⟩ := by
  induction l generalizing β with
  | nil => simp [eval]
  | cons a l ih =>
    have e : evalSlice (BraidWord.closureLetterSlice n a) ⟨n, β⟩ = ⟨n, letter n a.1 a.2 * β⟩ := by
      simp [BraidWord.closureLetterSlice, evalSlice, crossing, above, downs_replicate, downCount]
    rw [List.map_cons, eval, e, ih, List.reverse_cons, ofWord_append, ofWord_cons, ofWord_nil,
      mul_one, mul_assoc, letter, gen_of_lt (show (a.1 : ℕ) + 1 < n by omega)]

/-- The braid of the closure diagram of a word is the word. -/
theorem value_closureSlices_eq (w : BraidWord n) :
    value w.closureSlices = ⟨n, ofWord w⟩ := by
  rw [value, BraidWord.closureSlices, eval_append, eval_append, eval_cupsWord, eval_letterSlices,
    List.reverse_reverse]
  simpa [inclusion_le_refl] using eval_capsWord n le_rfl (ofWord w)

end Canon.TracedBraid
