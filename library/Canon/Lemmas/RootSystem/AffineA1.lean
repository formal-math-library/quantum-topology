/-
The affine Cartan datum of type `A₁⁽¹⁾` has no longest reduced word.
-/
import Canon.Lemmas.RootSystem.ReducedWord
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.Tactic.NormNum

/-!
# Reduced words of the affine type `A₁⁽¹⁾`

The Weyl group of the affine Cartan datum `CartanDatum.affineA1` is infinite: the alternating
words in the two letters are reduced, of every length.  So there is no longest reduced word
(`CartanDatum.not_exists_isLongestWord_affineA1`).
-/

namespace QuantumGroup

namespace CartanDatum

open Finsupp RankTwo

/-- The alternating word sends `α_0` to `(n + 1) α_0 + n α_1` or `n α_0 + (n + 1) α_1`. -/
theorem affineA1_evalWord_alternating (n : ℕ) :
    evalWord affineA1 (alternating n) (1, 0) =
      if n % 2 = 0 then ((n : ℤ) + 1, (n : ℤ)) else ((n : ℤ), (n : ℤ) + 1) := by
  have e01 : affineA1.cartan 0 1 = -2 := by decide
  have e10 : affineA1.cartan 1 0 = -2 := by decide
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : evalWord affineA1 (alternating (n + 1)) (1, 0) =
        (if (if n % 2 = 0 then (1 : Fin 2) else 0) = 0 then
          (-(evalWord affineA1 (alternating n) (1, 0)).1 -
            (evalWord affineA1 (alternating n) (1, 0)).2 * affineA1.cartan 0 1,
            (evalWord affineA1 (alternating n) (1, 0)).2)
        else ((evalWord affineA1 (alternating n) (1, 0)).1,
          -(evalWord affineA1 (alternating n) (1, 0)).2 -
            (evalWord affineA1 (alternating n) (1, 0)).1 * affineA1.cartan 1 0)) := rfl
    rw [hstep, ih, e01, e10]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      simp only [h, h', if_true]
      norm_num
      ring
    · have h' : (n + 1) % 2 = 0 := by omega
      simp only [h, h']
      norm_num
      ring

/-- In affine type `A₁⁽¹⁾` a word of length `m` moves `α_0` to a combination of height at most
`2 m + 1` in absolute value, the difference of whose coefficients is `±1`. -/
theorem affineA1_evalWord_bound (w : List (Fin 2)) :
    |(evalWord affineA1 w (1, 0)).1 - (evalWord affineA1 w (1, 0)).2| = 1 ∧
      |(evalWord affineA1 w (1, 0)).1 + (evalWord affineA1 w (1, 0)).2| ≤ 2 * w.length + 1 := by
  have e01 : affineA1.cartan 0 1 = -2 := by decide
  have e10 : affineA1.cartan 1 0 = -2 := by decide
  induction w with
  | nil => simp [evalWord]
  | cons i w ih =>
    obtain ⟨hd, hh⟩ := ih
    set a := (evalWord affineA1 w (1, 0)).1 with ha
    set b := (evalWord affineA1 w (1, 0)).2 with hb
    have hstep : evalWord affineA1 (i :: w) (1, 0) =
        (if i = 0 then (-a - b * affineA1.cartan 0 1, b)
        else (a, -b - a * affineA1.cartan 1 0)) := rfl
    rw [hstep, e01, e10]
    have hd' : a - b = 1 ∨ a - b = -1 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hd with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hh' := abs_le.mp hh
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    fin_cases i
    · simp only [Fin.zero_eta, if_true]
      refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩⟩
      · rw [abs_eq (by norm_num)]
        rcases hd' with h | h
        · right; linarith
        · left; linarith
      · rcases hd' with h | h <;> linarith [hh'.1, hh'.2]
      · rcases hd' with h | h <;> linarith [hh'.1, hh'.2]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false]
      refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩⟩
      · rw [abs_eq (by norm_num)]
        rcases hd' with h | h
        · right; linarith
        · left; linarith
      · rcases hd' with h | h <;> linarith [hh'.1, hh'.2]
      · rcases hd' with h | h <;> linarith [hh'.1, hh'.2]

/-- In affine type `A₁⁽¹⁾` the alternating words are reduced. -/
theorem affineA1_isReducedWord_alternating (n : ℕ) :
    affineA1.IsReducedWord (alternating n) := by
  intro w' hw'
  have h := evalWord_eq_of_wordProd_eq affineA1 hw' (1, 0)
  have hb := (affineA1_evalWord_bound w').2
  rw [h, affineA1_evalWord_alternating] at hb
  rw [length_alternating]
  have hn : |((n : ℤ) + 1) + (n : ℤ)| = 2 * n + 1 := by
    rw [abs_of_nonneg (by positivity)]
    ring
  have hn' : |(n : ℤ) + ((n : ℤ) + 1)| = 2 * n + 1 := by
    rw [abs_of_nonneg (by positivity)]
    ring
  split_ifs at hb
  · simp only at hb
    rw [hn] at hb
    omega
  · simp only at hb
    rw [hn'] at hb
    omega

/-- Affine type `A₁⁽¹⁾` has no longest reduced word: its Weyl group is infinite. -/
theorem not_exists_isLongestWord_affineA1 :
    ¬ ∃ w : List (Fin 2), affineA1.IsLongestWord w := by
  rintro ⟨w, hw⟩
  have := hw.2 (alternating (w.length + 1)) (affineA1_isReducedWord_alternating _)
  rw [length_alternating] at this
  omega

end CartanDatum

end QuantumGroup
