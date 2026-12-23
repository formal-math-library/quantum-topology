import Canon.Lemmas.UnitaryApprox.CommutatorBase
import Canon.Lemmas.Quantum.Wire.Perturb

/-!
# Words without inverse letters

A signed word is a word in the letters `(a, true)`, with the unitary matrix `M a`, and
`(a, false)`, with the inverse `star (M a)` (`UnitaryApprox.signed`). If some power `M a ^ m a`,
`m a ≥ 1`, is close to the identity, the inverse of `M a` is close to `M a ^ (m a - 1)`. So a
signed word can be replaced by a word in the letters alone
(`UnitaryApprox.inverseFree m w`: every `(a, false)` becomes `m a - 1` copies of `a`), and the
matrix moves by at most the Frobenius distance of `M a ^ m a` from the identity for every letter
of the word (`UnitaryApprox.sqrt_sum_normSq_prod_map_inverseFree_sub_le`).

Frobenius distances are written as the square roots of the explicit sums
`∑ i, ∑ j, Complex.normSq ((A - B) i j)`.
-/

namespace UnitaryApprox

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}

/-- The word in the letters alone that replaces every inverse letter `(a, false)` of a signed
word by `m a - 1` copies of the letter `a`, and every letter `(a, true)` by `a`. -/
def inverseFree (m : α → ℕ) (w : List (α × Bool)) : List α :=
  w.flatMap fun x => if x.2 then [x.1] else List.replicate (m x.1 - 1) x.1

/-- The inverse-free word of a word with a first letter. -/
theorem inverseFree_cons (m : α → ℕ) (x : α × Bool) (w : List (α × Bool)) :
    inverseFree m (x :: w) =
      (if x.2 then [x.1] else List.replicate (m x.1 - 1) x.1) ++ inverseFree m w :=
  List.flatMap_cons

/-- The matrix of the inverse-free word of a signed word is the product along the word of the
matrices `M a`, for the letters `(a, true)`, and of the powers `M a ^ (m a - 1)`, for the letters
`(a, false)`. -/
theorem prod_map_inverseFree (M : α → Matrix ι ι ℂ) (m : α → ℕ) (w : List (α × Bool)) :
    ((inverseFree m w).map M).prod =
      (w.map fun x => if x.2 then M x.1 else M x.1 ^ (m x.1 - 1)).prod := by
  induction w with
  | nil => simp [inverseFree]
  | cons x w ih =>
    rw [inverseFree_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons]
    congr 1
    by_cases hx : x.2 = true
    · simp [hx]
    · simp [hx]

/-- For a unitary matrix `g` and `1 ≤ m`, the Frobenius distance of `g ^ (m - 1)` from the
inverse of `g` is the Frobenius distance of `g ^ m` from the identity. -/
theorem sum_normSq_pow_pred_sub_star {g : Matrix ι ι ℂ} (hg : g ∈ Matrix.unitaryGroup ι ℂ)
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ i, ∑ j, Complex.normSq ((g ^ (m - 1) - star g) i j) =
      ∑ i, ∑ j, Complex.normSq ((g ^ m - 1) i j) := by
  have h : g ^ m - 1 = (g ^ (m - 1) - star g) * g := by
    rw [Matrix.sub_mul, ← pow_succ, Nat.sub_add_cancel hm, Matrix.mem_unitaryGroup_iff'.1 hg]
  open scoped Matrix.Norms.Frobenius in
  rw [← frobenius_norm_sq, ← frobenius_norm_sq, h, frobenius_norm_mul_unitary _ hg]

/-- **Words without inverse letters.** Let the `M a` be unitary and let `1 ≤ m a` be exponents
such that `M a ^ m a` lies within Frobenius distance `τ` of the identity, for every letter `a`.
Then the matrix of the inverse-free word of a signed word `w` lies within `w.length * τ` of the
matrix of `w`. -/
theorem sqrt_sum_normSq_prod_map_inverseFree_sub_le {M : α → Matrix ι ι ℂ}
    (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ) {m : α → ℕ} (hm : ∀ a, 1 ≤ m a) {τ : ℝ}
    (hτ : ∀ a, Real.sqrt (∑ i, ∑ j, Complex.normSq ((M a ^ m a - 1) i j)) ≤ τ)
    (w : List (α × Bool)) :
    Real.sqrt (∑ i, ∑ j, Complex.normSq
      ((((inverseFree m w).map M).prod - (w.map (signed M)).prod) i j)) ≤ w.length * τ := by
  rw [prod_map_inverseFree]
  refine sqrt_sum_normSq_prod_map_sub_prod_map_le_length_mul (M := signed M)
    (N := fun x => if x.2 then M x.1 else M x.1 ^ (m x.1 - 1)) ?_ ?_ w fun x _ => ?_
  · intro x
    unfold signed
    split_ifs
    · exact hM x.1
    · exact Unitary.star_mem (hM x.1)
  · intro x
    split_ifs
    · exact hM x.1
    · exact pow_mem (hM x.1) _
  · by_cases hx : x.2 = true
    · have h0 : (if x.2 = true then M x.1 else M x.1 ^ (m x.1 - 1)) - signed M x = 0 := by
        simp [signed, hx]
      rw [h0]
      simpa using (Real.sqrt_nonneg _).trans (hτ x.1)
    · have h1 : (if x.2 = true then M x.1 else M x.1 ^ (m x.1 - 1)) - signed M x =
          M x.1 ^ (m x.1 - 1) - star (M x.1) := by
        simp [signed, hx]
      rw [h1, sum_normSq_pow_pred_sub_star (hM x.1) (hm x.1)]
      exact hτ x.1

/-- **Approximation without inverse letters.** Under the hypotheses of
`sqrt_sum_normSq_prod_map_inverseFree_sub_le`, if the matrix of a signed word `w` lies within
Frobenius distance `ε` of a matrix `U`, the matrix of its inverse-free word lies within
`ε + w.length * τ` of `U`. -/
theorem sqrt_sum_normSq_prod_map_inverseFree_sub_le_add {M : α → Matrix ι ι ℂ}
    (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ) {m : α → ℕ} (hm : ∀ a, 1 ≤ m a) {τ : ℝ}
    (hτ : ∀ a, Real.sqrt (∑ i, ∑ j, Complex.normSq ((M a ^ m a - 1) i j)) ≤ τ)
    (w : List (α × Bool)) {U : Matrix ι ι ℂ} {ε : ℝ}
    (hw : Real.sqrt (∑ i, ∑ j, Complex.normSq (((w.map (signed M)).prod - U) i j)) ≤ ε) :
    Real.sqrt (∑ i, ∑ j, Complex.normSq ((((inverseFree m w).map M).prod - U) i j)) ≤
      ε + w.length * τ := by
  have h := sqrt_sum_normSq_sub_le_add ((inverseFree m w).map M).prod (w.map (signed M)).prod U
  have h' := sqrt_sum_normSq_prod_map_inverseFree_sub_le hM hm hτ w
  linarith

end UnitaryApprox
