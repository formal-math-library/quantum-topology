import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.Compose
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.ConnectedSumWord
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.KnotWords
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.CommutatorLevels
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureSide

/-!
# The connected sum of closed braids

Two braids spliced along one strand close to the connected sum of the closures. A closed word is
the closed long word that it becomes when its first strand is cut open, and the long word of one
braid after that of the other has as traced braid the splice of the two.

## Main results

* `Canon.BraidGroup.IsClosure.of_markovEquivalent`
* `Canon.BraidGroup.isClosure_splice`
-/

namespace Canon

open SlicedTangle TracedBraid BraidGroup

namespace BraidGroup

/-- A knot that closes a braid closes every Markov equivalent braid. -/
theorem IsClosure.of_markovEquivalent {n m : ℕ} {β : BraidGroup n} {β' : BraidGroup m} {L : Link}
    (h : IsClosure β L) (hM : MarkovEquivalent β β') : IsClosure β' L := by
  obtain ⟨L', hL'⟩ := exists_link_isClosure β'
  obtain ⟨w, hw, hr⟩ := id hL'
  exact ⟨w, hw, hr.of_isIsotopic (hM.isIsotopic h hL').symm⟩

/-- A knot that closes a braid closes its conjugates. -/
theorem IsClosure.conj {n : ℕ} {β : BraidGroup n} {L : Link} (h : IsClosure β L)
    (a : BraidGroup n) : IsClosure (a⁻¹ * β * a) L :=
  h.of_markovEquivalent (.rel _ _ (.conjugation a β))

end BraidGroup

namespace SlicedTangle

/-- The downward ends of `k` strands. -/
abbrev downLine (k : ℕ) : List (TangleEnd Unit) := List.replicate k downEnd

/-- The slice of a letter between downward strands, beside the return strands of all strands but
the first. -/
def openLetter (m : ℕ) (a : Fin (m + 1 - 1) × Bool) : Slice Unit (NoCoupon Unit) :=
  ⟨downLine a.1, .crossing downEnd downEnd a.2,
    downLine (m + 1 - 2 - a.1) ++ List.replicate m upEnd⟩

/-- The closed word of a braid with its first strand cut open. -/
def openWord {m : ℕ} (w : BraidWord (m + 1)) : CodeValue.Word :=
  (cupsWord (downLine m)).map (Slice.whisker · [downEnd] []) ++
    (w.reverse.map (openLetter m) ++ (capsWord (downLine m)).map (Slice.whisker · [downEnd] []))

/-- The closed word is the cut word closed up round the right. -/
theorem closureSlices_eq {m : ℕ} (w : BraidWord (m + 1)) :
    w.closureSlices = rightClosure [downEnd] (openWord w) := by
  simp [BraidWord.closureSlices, rightClosure, openWord, cupsWord, capsWord, List.replicate_succ,
    List.map_append, Slice.whisker, Function.comp_def, openLetter, BraidWord.closureLetterSlice,
    TangleEnd.flip, dualEnds, List.append_assoc, ← List.replicate_succ']

theorem isPath_openWord {m : ℕ} (w : BraidWord (m + 1)) :
    IsPath [downEnd] (openWord w) [downEnd] := by
  have hd : dualEnds (downLine m) = List.replicate m upEnd := BraidWord.dualEnds_replicate m
  refine IsPath.append (t := downEnd :: (downLine m ++ List.replicate m upEnd)) ?_
    (IsPath.append (t := downEnd :: (downLine m ++ List.replicate m upEnd)) ?_ ?_)
  · simpa [hd] using (isPath_cupsWord (Coupon := NoCoupon Unit) (downLine m)).whisker [downEnd] []
  · generalize w.reverse = u
    induction u with
    | nil => rfl
    | cons a u ih =>
      have e : downEnd :: (downLine m ++ List.replicate m upEnd) =
          downLine a.1 ++ [downEnd, downEnd] ++
            (downLine (m + 1 - 2 - a.1) ++ List.replicate m upEnd) := by
        rw [show [downEnd, downEnd] = downLine 2 from rfl, ← List.append_assoc, downLine,
          downLine, downLine, ← List.replicate_add, ← List.replicate_add, ← List.cons_append,
          ← List.replicate_succ]
        congr 2
        have := a.1.isLt
        omega
      refine ⟨?_, ?_⟩
      · simp [openLetter, Slice.src, Generator.src, e]
      · rw [show (openLetter m a).tgt = downEnd :: (downLine m ++ List.replicate m upEnd) by
          simp [openLetter, Slice.tgt, Generator.tgt, e]]
        exact ih
  · simpa [hd] using (isPath_capsWord (Coupon := NoCoupon Unit) (downLine m)).whisker [downEnd] []

end SlicedTangle

namespace TracedBraid

/-- Nested minima beside one open strand put the braid on the strands behind the new ones. -/
theorem exists_eval_openCups : ∀ k : ℕ, ∃ A B : BraidGroup (k + 1), ∀ (n : ℕ)
    (γ : BraidGroup (n + 1)),
    eval ((cupsWord (downLine k)).map (Slice.whisker · [downEnd] [upEnd])) ⟨n + 1, γ⟩ =
      ⟨n + 1 + k, inclusion (by omega) A * shift k (by omega) γ * inclusion (by omega) B⟩
  | 0 => ⟨1, 1, fun n γ => by
      simp only [downLine, List.replicate_zero, cupsWord, List.map_nil, eval, map_one, one_mul,
        mul_one]
      refine congrArg (Sigma.mk _) ?_
      induction γ using BraidGroup.induction_on with
      | one => simp
      | σ_mul i b ih => simp [← ih]
      | inv_σ_mul i b ih => simp [← ih]⟩
  | k + 1 => by
    obtain ⟨A, B, h⟩ := exists_eval_openCups k
    refine ⟨path _ 0 (k + 1) * shift 1 (by omega) A, shift 1 (by omega) B, fun n γ => ?_⟩
    rw [downLine, List.replicate_succ', cupsWord_append, List.map_append, eval_append]
    rw [h n γ, BraidWord.dualEnds_replicate]
    simp only [cupsWord, List.map_cons, List.map_nil, Slice.whisker, List.append_nil, eval,
      evalSlice, cup, downs_replicate, ups_replicate, downs_cons,
      ups_cons, downCount, upCount, cond_false, mul_one, mul_zero,
      add_zero, TangleEnd.flip, List.cons_append, List.nil_append]
    refine congrArg (Sigma.mk _) ?_
    simp only [map_mul, shift_one_inclusion, shift_one_shift, Nat.add_comm 1 k,
      inclusion_path (show k + 1 + 1 ≤ n + 1 + (k + 1) by omega)
        (show k + 1 < k + 1 + 1 ∨ k + 1 ≤ 0 by omega),
      path_self, inv_one, mul_one, mul_assoc]
    rfl

/-- Nested maxima beside one open strand multiply by braids on the strands that they close. -/
theorem exists_eval_openCaps (m : ℕ) : ∀ k : ℕ, k ≤ m → ∃ L R : BraidGroup (m + 1),
    ∀ (N : ℕ) (h : m + 1 ≤ N) (X : BraidGroup N),
      eval ((capsWord (downLine k)).map (Slice.whisker · [downEnd] [upEnd])) ⟨N, X⟩ =
        ⟨N, inclusion h L * X * inclusion h R⟩
  | 0, _ => ⟨1, 1, fun N h X => by simp [capsWord, eval]⟩
  | k + 1, hk => by
    obtain ⟨L, R, he⟩ := exists_eval_openCaps m k (by omega)
    refine ⟨L * path _ (k + 1) (k + 1), (path _ 0 (k + 1))⁻¹ * R, fun N h X => ?_⟩
    rw [downLine, List.replicate_succ', capsWord_append, List.map_append, eval_append,
      BraidWord.dualEnds_replicate]
    simp only [capsWord, List.map_nil, List.map_cons, List.nil_append, Slice.whisker,
      List.append_nil, eval, evalSlice, cap, Slice.src, Generator.src, TangleEnd.flip,
      downs_append, downs_replicate, ups_replicate, downs_cons, ups_cons, downs_nil,
      downCount, upCount, cond_false, cond_true, Bool.not_false, mul_one, mul_zero,
      add_zero, List.cons_append, Nat.add_comm 1 k]
    simp only [Slice.whisker, downLine, List.cons_append, List.nil_append] at he
    rw [show 1 + (k + 1) - 1 = k + 1 by omega, path_self, one_mul, he N h]
    simp only [map_mul, map_inv, path_self, mul_one, inclusion_path h
      (show k + 1 < m + 1 ∨ k + 1 ≤ 0 by omega), mul_assoc]

theorem eval_openLetters {m N : ℕ} (h : m + 1 ≤ N) : ∀ (u : BraidWord (m + 1))
    (X : BraidGroup N),
    eval ((u.map (openLetter m)).map (Slice.whisker · [] [upEnd])) ⟨N, X⟩ =
      ⟨N, inclusion h (ofWord u.reverse) * X⟩
  | [], X => by simp [eval, ofWord]
  | a :: u, X => by
    have hi : (a.1 : ℕ) + 1 < m + 1 := by omega
    have e : evalSlice ((openLetter m a).whisker [] [upEnd]) ⟨N, X⟩ =
        ⟨N, inclusion h (ofWord [a]) * X⟩ := by
      obtain ⟨i, o⟩ := a
      simp only [openLetter, Slice.whisker, evalSlice, crossing, above, downLine,
        downs_replicate, downCount, cond_false, mul_one, List.nil_append]
      refine congrArg (Sigma.mk N) (congrArg (· * X) ?_)
      cases o <;> simp [letter, ofWord, gen_of_lt (show (i : ℕ) + 1 < N by omega)]
    rw [List.map_cons, List.map_cons, eval, e, eval_openLetters h u, List.reverse_cons,
      BraidGroup.ofWord_append, map_mul, mul_assoc]

theorem value_rightClosure {l : CodeValue.Word} {n : ℕ} {γ : BraidGroup n}
    (e : eval (l.map (Slice.whisker · [] [upEnd])) ⟨1, 1⟩ = ⟨n, γ⟩) :
    value (rightClosure [downEnd] l) = ⟨n, γ⟩ := by
  rw [value, rightClosure, eval_append, eval_append]
  have h₀ : eval (cupsWord [downEnd]) ⟨0, 1⟩ = ⟨1, 1⟩ := eval_cupsWord 1 |>.trans (by
    simp [TracedBraid.halfTwist, path_self])
  rw [h₀]
  simp only [dualEnds_cons, dualEnds_nil, List.nil_append, TangleEnd.flip, Bool.not_false]
  rw [e]
  simp [capsWord, eval, evalSlice, cap, Slice.src, Generator.src, TangleEnd.flip, downCount,
    path_self, Slice.whisker]

theorem eval_openWord_start {m : ℕ} (w : BraidWord (m + 1)) :
    eval ((openWord w).map (Slice.whisker · [] [upEnd])) ⟨1, 1⟩ = ⟨m + 1, ofWord w⟩ := by
  have h := value_closureSlices_eq w
  rw [closureSlices_eq] at h
  rcases he : eval ((openWord w).map (Slice.whisker · [] [upEnd])) ⟨1, 1⟩ with ⟨N, X⟩
  rw [value_rightClosure he] at h
  exact h

theorem eq_of_sigma_inclusion {N m : ℕ} (h : m ≤ N) (hN : N = m) {a b : BraidGroup m}
    (e : (⟨N, inclusion h a⟩ : Σ k, BraidGroup k) = ⟨m, b⟩) : a = b := by
  subst hN
  simpa [inclusion_le_refl] using e

/-- A cut closed word after a traced braid gives the splice, up to the conjugation that the
extrema make. -/
theorem exists_eval_openWord (m : ℕ) : ∃ B : BraidGroup (m + 1), ∀ (w : BraidWord (m + 1))
    (n : ℕ) (γ : BraidGroup (n + 1)),
    eval ((openWord w).map (Slice.whisker · [] [upEnd])) ⟨n + 1, γ⟩ =
      ⟨n + 1 + m, inclusion (by omega) (ofWord w * B⁻¹) * shift m (by omega) γ *
        inclusion (by omega) B⟩ := by
  obtain ⟨A, B, hA⟩ := exists_eval_openCups m
  obtain ⟨L, R, hL⟩ := exists_eval_openCaps m m le_rfl
  have key : ∀ (w : BraidWord (m + 1)) (n : ℕ) (γ : BraidGroup (n + 1)),
      eval ((openWord w).map (Slice.whisker · [] [upEnd])) ⟨n + 1, γ⟩ =
        ⟨n + 1 + m, inclusion (by omega) (L * (ofWord w * A)) * shift m (by omega) γ *
          inclusion (by omega) (B * R)⟩ := fun w n γ => by
    have ew : ∀ v : CodeValue.Word,
        (v.map (Slice.whisker · [downEnd] [])).map (Slice.whisker · [] [upEnd]) =
          v.map (Slice.whisker · [downEnd] [upEnd]) := fun v => by
      simp [Slice.whisker, Function.comp_def]
    rw [openWord, List.map_append, List.map_append, eval_append, eval_append, ew, ew, hA,
      eval_openLetters (show m + 1 ≤ n + 1 + m by omega), List.reverse_reverse,
      hL _ (show m + 1 ≤ n + 1 + m by omega)]
    simp only [map_mul, mul_assoc]
  have fact : ∀ w : BraidWord (m + 1), L * (ofWord w * A) * (B * R) = ofWord w := fun w => by
    have e := (key w 0 1).symm.trans (eval_openWord_start w)
    rw [map_one, mul_one, ← map_mul] at e
    exact eq_of_sigma_inclusion _ (by omega) e
  refine ⟨B * R, fun w n γ => ?_⟩
  rw [key w n γ, show L * (ofWord w * A) = ofWord w * (B * R)⁻¹ from
    eq_mul_inv_of_mul_eq (fact w)]

end TracedBraid

namespace BraidGroup

/-- Braids spliced along one strand close to the connected sum of their closures. -/
theorem isClosure_splice {m n : ℕ} {a : BraidGroup (m + 1)} {γ : BraidGroup (n + 1)}
    {K₁ K₂ K : Knot} (h₁ : IsClosure γ K₁.1) (h₂ : IsClosure a K₂.1)
    (h : K₁.IsConnectedSum K₂ K) :
    IsClosure (inclusion (show m + 1 ≤ n + 1 + m by omega) a *
      shift m (show m + (n + 1) ≤ n + 1 + m by omega) γ) K.1 := by
  obtain ⟨B, hB⟩ := exists_eval_openWord m
  obtain ⟨u, hu, hu₁⟩ := id h₁
  obtain ⟨w, hw, hw₂⟩ := h₂.conj B
  have hasWord : ∀ {k : ℕ} {v : BraidWord (k + 1)} {J : Knot},
      v.closureDiagram.Represents J.1 → J.HasWord (closeLong (openWord v)) := fun {k v J} hv =>
    (Knot.hasWord_of_closure hv).congr (by
      have e := plainIsotopic_leftClosure [downEnd] (isPath_openWord v)
      rw [← closureSlices_eq] at e
      simpa [leftClosure, closeLong, cupsWord, capsWord, TangleEnd.flip, Slice.whisker]
        using e.symm)
  have hK := Knot.hasWord_connectedSum (hasWord hu₁) (hasWord hw₂) (isPath_openWord u)
    (isPath_openWord w) h
  have e := plainIsotopic_leftClosure [downEnd] ((isPath_openWord u).append (isPath_openWord w))
  have hR : K.HasWord (rightClosure [downEnd] (openWord u ++ openWord w)) :=
    hK.congr (by simpa [leftClosure, closeLong, cupsWord, capsWord, TangleEnd.flip, Slice.whisker]
      using e)
  obtain ⟨k, β', hβ'⟩ := K.1.exists_closure
  obtain ⟨v, rfl, hv⟩ := id hβ'
  have hM := TracedBraid.value_markov
    ((Knot.hasWord_of_closure hv).plainIsotopic hR K.1.isIsotopic_refl)
  have hval : value (rightClosure [downEnd] (openWord u ++ openWord w)) =
      ⟨n + 1 + m, inclusion (by omega) (ofWord w * B⁻¹) * shift m (by omega) γ *
        inclusion (by omega) B⟩ :=
    value_rightClosure (by rw [List.map_append, eval_append, eval_openWord_start, hB, hu])
  rw [value_closureSlices_eq, hval] at hM
  have := (hβ'.of_markovEquivalent hM).conj (inclusion (by omega) B⁻¹)
  rwa [map_inv, inv_inv, ← mul_assoc, mul_inv_cancel_right, hw, mul_inv_cancel_right,
    ← mul_assoc, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul] at this

end BraidGroup

end Canon
