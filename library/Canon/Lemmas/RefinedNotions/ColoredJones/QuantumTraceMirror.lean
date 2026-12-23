import Canon.ColoredJones.StateSum
import Canon.Lemmas.ColoredJones.BraidingInverse
import Canon.Lemmas.ColoredJones.Mirror

/-!
# The quantum trace of the mirror image of a braid word

Exchanging every generator of a braid word with its inverse replaces the closure of the word by its
mirror image.  For colours of the strands that come back to their places the quantum trace of the
word then changes by the substitution `T ↦ T⁻¹`.  When all strands carry one colour this is
`ColoredJones.unnormalized_mirror`; here the strands carry any colours.

A label `a` of a strand of colour `n` is replaced by `n - 1 - a`.  The entries of the two braiding
operators at the new labels are the images under `T ↦ T⁻¹` of the entries of each other at the old
ones, times a power of `T`, the quotient of a function of the labels before the crossing by the same
function of those after it.  In the operator of a word these powers telescope, and on its diagonal
they cancel.

## Main results

* `RefinedNotions.ColoredJones.tau_mirror`: the entries of the operator of the mirror word.
* `RefinedNotions.ColoredJones.quantumTrace_mirror`: the quantum trace of the mirror word.
-/

open LaurentPolynomial QuantumGroup ColoredJones

namespace RefinedNotions.ColoredJones

/-- The power of `T` that belongs to the label `a` of a strand of colour `n`. -/
def labelExponent (n a : ℕ) : ℤ := 2 * (a : ℤ) ^ 2 - 2 * n * a

/-! ### The braiding operators -/

/-- The building block of `B₋` at the labels counted from the top. -/
theorem fMinus_top {n₁ n₂ a b : ℕ} (k : ℕ) (ha : a < n₁) (hb : b < n₂) :
    fMinus n₁ n₂ (n₁ - 1 - a) (n₂ - 1 - b) k =
      T (2 * k * ((n₂ : ℤ) - n₁ + 2 * a - 2 * b - 2 * k)) * invert (fPlus n₁ n₂ a b k) := by
  have hA : ((n₁ - 1 - a : ℕ) : ℤ) = (n₁ : ℤ) - 1 - a := by omega
  have hB : ((n₂ - 1 - b : ℕ) : ℤ) = (n₂ : ℤ) - 1 - b := by omega
  have e1 : (n₂ : ℤ) - 1 + (k : ℤ) - ((n₂ - 1 - b : ℕ) : ℤ) = ((b + k : ℕ) : ℤ) := by
    rw [hB]; push_cast; ring
  have e2 : (n₁ : ℤ) - 1 + (k : ℤ) - (a : ℤ) = ((n₁ - 1 - a + k : ℕ) : ℤ) := by
    push_cast; rw [hA]; ring
  have hT : (T (((n₁ : ℤ) - 1 - 2 * ((n₁ - 1 - a : ℕ) : ℤ) - 2 * k) *
        ((n₂ : ℤ) - 1 - 2 * ((n₂ - 1 - b : ℕ) : ℤ) + 2 * k) + k * ((k : ℤ) - 1)) :
        LaurentPolynomial ℤ) =
      T (2 * k * ((n₂ : ℤ) - n₁ + 2 * a - 2 * b - 2 * k)) *
        T (((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) + k * ((k : ℤ) - 1)) := by
    rw [← T_add, hA, hB]
    congr 1
    ring
  have hsign : ((-1 : LaurentPolynomial ℤ) ^ k) * (-1) ^ k = 1 := by simp [← mul_pow]
  rw [fMinus, fPlus, e1, e2, hT, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, invert_T,
    neg_neg, invert_qBinomial, invert_braceFactorial_natCast, braceFactorial_natCast,
    braceFactorial_natCast]
  linear_combination
    (-(T (2 * k * ((n₂ : ℤ) - n₁ + 2 * a - 2 * b - 2 * k)) *
      T (((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) + k * ((k : ℤ) - 1)) *
      qBinomial v (n₁ - 1 - a + k) k * (T 2 - T (-2)) ^ k * qFactorial v k *
      qBinomial v (b + k) k)) * hsign

/-- The building block of `B₊` at the labels counted from the top. -/
theorem fPlus_top {n₁ n₂ a b : ℕ} (k : ℕ) (ha : a < n₁) (hb : b < n₂) :
    fPlus n₁ n₂ (n₁ - 1 - a) (n₂ - 1 - b) k =
      T (2 * k * ((n₁ : ℤ) - n₂ - 2 * a + 2 * b - 2 * k)) * invert (fMinus n₁ n₂ a b k) := by
  have hA : ((n₁ - 1 - a : ℕ) : ℤ) = (n₁ : ℤ) - 1 - a := by omega
  have hB : ((n₂ - 1 - b : ℕ) : ℤ) = (n₂ : ℤ) - 1 - b := by omega
  have e1 : (n₁ : ℤ) - 1 + (k : ℤ) - ((n₁ - 1 - a : ℕ) : ℤ) = ((a + k : ℕ) : ℤ) := by
    rw [hA]; push_cast; ring
  have e2 : (n₂ : ℤ) - 1 + (k : ℤ) - (b : ℤ) = ((n₂ - 1 - b + k : ℕ) : ℤ) := by
    push_cast; rw [hB]; ring
  have hT : (T (-(((n₁ : ℤ) - 1 - 2 * ((n₁ - 1 - a : ℕ) : ℤ)) *
        ((n₂ : ℤ) - 1 - 2 * ((n₂ - 1 - b : ℕ) : ℤ)) + k * ((k : ℤ) - 1))) :
        LaurentPolynomial ℤ) =
      T (2 * k * ((n₁ : ℤ) - n₂ - 2 * a + 2 * b - 2 * k)) *
        T (-(((n₁ : ℤ) - 1 - 2 * a - 2 * k) * ((n₂ : ℤ) - 1 - 2 * b + 2 * k) +
          k * ((k : ℤ) - 1))) := by
    rw [← T_add, hA, hB]
    congr 1
    ring
  rw [fMinus, fPlus, e1, e2, hT, map_mul, map_mul, invert_T, invert_qBinomial,
    invert_braceFactorial_natCast, braceFactorial_natCast, braceFactorial_natCast]
  ring

/-- The entry of `B₋` at the labels counted from the top. -/
theorem crossingMinus_top {n₁ n₂ a b c d : ℕ} (ha : a < n₁) (hb : b < n₂) (hc : c < n₂)
    (hd : d < n₁) :
    crossingMinus n₁ n₂ (n₁ - 1 - a) (n₂ - 1 - b) (n₂ - 1 - c) (n₁ - 1 - d) =
      T (labelExponent n₁ a + labelExponent n₂ b - (labelExponent n₂ c + labelExponent n₁ d)) *
        invert (crossingPlus n₁ n₂ a b c d) := by
  change bMinus n₁ n₂ (n₁ - 1 - a) (n₂ - 1 - b) (n₂ - 1 - c) (n₁ - 1 - d) =
    _ * invert (bPlus n₁ n₂ a b c d)
  unfold bMinus bPlus
  by_cases h : b ≤ c ∧ c + d = a + b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.1
    obtain rfl : a = k + d := by omega
    rw [if_pos h, if_pos (by omega), show n₂ - 1 - b - (n₂ - 1 - (b + k)) = k by omega,
      Nat.add_sub_cancel_left, fMinus_top k ha hb]
    congr 2
    simp only [labelExponent]
    push_cast
    ring
  · rw [if_neg h, if_neg (by omega), map_zero, mul_zero]

/-- The entry of `B₊` at the labels counted from the top. -/
theorem crossingPlus_top {n₁ n₂ a b c d : ℕ} (ha : a < n₁) (hb : b < n₂) (hc : c < n₂)
    (hd : d < n₁) :
    crossingPlus n₁ n₂ (n₁ - 1 - a) (n₂ - 1 - b) (n₂ - 1 - c) (n₁ - 1 - d) =
      T (labelExponent n₁ a + labelExponent n₂ b - (labelExponent n₂ c + labelExponent n₁ d)) *
        invert (crossingMinus n₁ n₂ a b c d) := by
  change bPlus n₁ n₂ (n₁ - 1 - a) (n₂ - 1 - b) (n₂ - 1 - c) (n₁ - 1 - d) =
    _ * invert (bMinus n₁ n₂ a b c d)
  unfold bMinus bPlus
  by_cases h : c ≤ b ∧ c + d = a + b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.1
    obtain rfl : d = k + a := by omega
    rw [if_pos h, if_pos (by omega), show n₂ - 1 - c - (n₂ - 1 - (c + k)) = k by omega,
      Nat.add_sub_cancel_left, fPlus_top k ha hb]
    congr 2
    simp only [labelExponent]
    push_cast
    ring
  · rw [if_neg h, if_neg (by omega), map_zero, mul_zero]

/-! ### The operator of a word -/

variable {m : ℕ}

/-- The labels counted from the top. -/
def topLabels (n a : Fin m → ℕ) : Fin m → ℕ := fun i => n i - 1 - a i

/-- Labels of basis vectors stay so when they are counted from the top. -/
theorem topLabels_mem_states {n a : Fin m → ℕ} (h : a ∈ states n) : topLabels n a ∈ states n :=
  mem_states_iff.2 fun i => by have := mem_states_iff.1 h i; simp only [topLabels]; omega

/-- Counting twice from the top gives the labels back. -/
theorem topLabels_topLabels {n a : Fin m → ℕ} (h : a ∈ states n) :
    topLabels n (topLabels n a) = a :=
  funext fun i => by have := mem_states_iff.1 h i; simp only [topLabels]; omega

/-- The operator of the inverse of a letter at the labels counted from the top. -/
theorem letterEntry_mirror (x : Fin (m - 1) × Bool) {n n' a b : Fin m → ℕ}
    (hn : n' = n ∘ Equiv.swap (leftStrand x.1) (rightStrand x.1)) (ha : a ∈ states n)
    (hb : b ∈ states n') :
    letterEntry (x.1, !x.2) n (topLabels n a) (topLabels n' b) =
      T (∑ i, labelExponent (n i) (a i) - ∑ i, labelExponent (n' i) (b i)) *
        invert (letterEntry x n a b) := by
  obtain ⟨i, s⟩ := x
  have ha' := mem_states_iff.1 ha
  have hb' := mem_states_iff.1 hb
  have hl : n' (leftStrand i) = n (rightStrand i) := by simp [hn]
  have hr : n' (rightStrand i) = n (leftStrand i) := by simp [hn]
  have ho : ∀ j, j ≠ leftStrand i → j ≠ rightStrand i → n' j = n j := fun j h h' => by
    simp [hn, Equiv.swap_apply_of_ne_of_ne h h']
  unfold letterEntry
  by_cases h : ∀ j : Fin m, j ≠ leftStrand i → j ≠ rightStrand i → b j = a j
  · have hsum : ∑ j, labelExponent (n j) (a j) - ∑ j, labelExponent (n' j) (b j) =
        labelExponent (n (leftStrand i)) (a (leftStrand i)) +
            labelExponent (n (rightStrand i)) (a (rightStrand i)) -
          (labelExponent (n (rightStrand i)) (b (leftStrand i)) +
            labelExponent (n (leftStrand i)) (b (rightStrand i))) := by
      rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add _ _ (leftStrand_ne_rightStrand i)
        fun j hj => by rw [ho j hj.1 hj.2, h j hj.1 hj.2, sub_self], hl, hr]
      ring
    rw [if_pos h, if_pos fun j h1 h2 => by simp only [topLabels, h j h1 h2, ho j h1 h2], hsum]
    have h1 := ha' (leftStrand i)
    have h2 := ha' (rightStrand i)
    have h3 := hl ▸ hb' (leftStrand i)
    have h4 := hr ▸ hb' (rightStrand i)
    simp only [topLabels, hl, hr]
    cases s
    · exact crossingPlus_top h1 h2 h3 h4
    · exact crossingMinus_top h1 h2 h3 h4
  · rw [if_neg h, if_neg, map_zero, mul_zero]
    refine fun h' => h fun j h1 h2 => ?_
    have h3 := h' j h1 h2
    have h4 := hb' j
    have h5 := ha' j
    simp only [topLabels] at h3
    rw [ho j h1 h2] at h3 h4
    omega

/-- The mirror image of a word moves the colours as the word does. -/
theorem colourAfter_mirror {α : Type*} (w : List (Fin (m - 1) × Bool)) (n : Fin m → α) :
    colourAfter (w.map fun x => (x.1, !x.2)) n = colourAfter w n := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [List.map_cons, colourAfter, ih, colourAfter]

/-- **The operator of the mirror image of a braid word** at the labels counted from the top. -/
theorem tau_mirror (w : List (Fin (m - 1) × Bool)) {n a b : Fin m → ℕ} (ha : a ∈ states n)
    (hb : b ∈ states (colourAfter w n)) :
    tau (w.map fun x => (x.1, !x.2)) n (topLabels n a) (topLabels (colourAfter w n) b) =
      T (∑ i, labelExponent (n i) (a i) - ∑ i, labelExponent (colourAfter w n i) (b i)) *
        invert (tau w n a b) := by
  induction w generalizing b with
  | nil =>
    rw [List.map_nil, tau, tau, colourAfter] at *
    by_cases h : a = b
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h ?_, map_zero, mul_zero]
      rw [← topLabels_topLabels ha, h', topLabels_topLabels hb]
  | cons x w ih =>
    rw [List.map_cons, tau, tau, map_sum, Finset.mul_sum, colourAfter_mirror]
    refine Finset.sum_nbij' (topLabels (colourAfter w n)) (topLabels (colourAfter w n))
      (fun c hc => topLabels_mem_states hc) (fun c hc => topLabels_mem_states hc)
      (fun c hc => topLabels_topLabels hc) (fun c hc => topLabels_topLabels hc) fun c hc => ?_
    have h1 := ih (topLabels_mem_states hc)
    have h2 := letterEntry_mirror x (rfl : colourAfter (x :: w) n = _) (topLabels_mem_states hc) hb
    rw [topLabels_topLabels hc] at h1 h2
    rw [h1, h2, map_mul, mul_mul_mul_comm, ← T_add, sub_add_sub_cancel]

/-- **The quantum trace of the mirror image of a braid word.**  Exchanging every generator of the
word with its inverse replaces its closure by the mirror image and, for colours that come back to
their places, the quantum trace by its image under `T ↦ T⁻¹`. -/
theorem quantumTrace_mirror (w : List (Fin (m - 1) × Bool)) (n : Fin m → ℕ)
    (h : colourAfter w n = n) :
    quantumTraceB (w.map fun x => (x.1, !x.2)) n = invert (quantumTraceB w n) := by
  rw [quantumTraceB_eq_sum_tau _ _ ((colourAfter_mirror w n).trans h),
    quantumTraceB_eq_sum_tau _ _ h, map_sum]
  refine Finset.sum_nbij' (topLabels n) (topLabels n) (fun c hc => topLabels_mem_states hc)
    (fun c hc => topLabels_mem_states hc) (fun c hc => topLabels_topLabels hc)
    (fun c hc => topLabels_topLabels hc) fun a ha => ?_
  have h1 := tau_mirror w (topLabels_mem_states ha) (b := topLabels n a)
    (h.symm ▸ topLabels_mem_states ha)
  rw [h, topLabels_topLabels ha, sub_self, T_zero, one_mul] at h1
  rw [h1, map_mul, invert_T]
  congr 2
  rw [neg_neg, ← mul_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have := mem_states_iff.1 ha i
  simp only [topLabels]
  omega

end RefinedNotions.ColoredJones
