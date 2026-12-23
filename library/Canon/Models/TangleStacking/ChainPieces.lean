import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set

noncomputable section

namespace TangleStacking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The composite of the first `k` pieces `G 0, …, G (k-1)`, piece `j` run by the smooth step
`smoothTransition (N t - j)`. -/
def pieceChain (G : ℕ → ℝ × E → E) (N : ℕ) : ℕ → ℝ × E → E
  | 0 => fun q => q.2
  | k + 1 => fun q => G k (Real.smoothTransition (N * q.1 - k), pieceChain G N k q)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The defining step of the composite. -/
theorem pieceChain_succ (G : ℕ → ℝ × E → E) (N k : ℕ) (q : ℝ × E) :
    pieceChain G N (k + 1) q = G k (Real.smoothTransition (N * q.1 - k), pieceChain G N k q) :=
  rfl

/-- The composite of smooth pieces is smooth in time and space together. -/
theorem contDiff_pieceChain {G : ℕ → ℝ × E → E} {N : ℕ}
    (hG : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G k)) (k : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pieceChain G N k) := by
  induction k with
  | zero => exact contDiff_snd
  | succ k ih =>
    exact (hG k).comp ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk ih)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- At times `t ≤ 0` the composite is the identity, when each piece is the identity at
parameter `0`. -/
theorem pieceChain_of_nonpos {G : ℕ → ℝ × E → E} {N : ℕ} (hG0 : ∀ k x, G k (0, x) = x)
    (k : ℕ) {t : ℝ} (ht : t ≤ 0) (x : E) : pieceChain G N k (t, x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pieceChain_succ, ih]
    have h : (N : ℝ) * t - k ≤ 0 := by
      have : (N : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) ht
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    simp only [Real.smoothTransition.zero_of_nonpos h]
    exact hG0 k x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The composite fixes every point that each of its pieces fixes at every parameter in
`[0, 1]`. -/
theorem pieceChain_of_fixed {G : ℕ → ℝ × E → E} {N : ℕ} {P : Set E}
    (hP : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ P, G k (s, x) = x) (k : ℕ) (t : ℝ) {x : E}
    (hx : x ∈ P) : pieceChain G N k (t, x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pieceChain_succ, ih]
    exact hP k _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ x hx

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- At time `1` the first `k ≤ N` pieces run in full: if `G j (1, y j) = y (j + 1)` for `j < N`,
the composite of the first `k` pieces sends `y 0` to `y k`. -/
theorem pieceChain_one {G : ℕ → ℝ × E → E} {N : ℕ} {y : ℕ → E}
    (hy : ∀ j < N, G j (1, y j) = y (j + 1)) (k : ℕ) (hk : k ≤ N) :
    pieceChain G N k (1, y 0) = y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pieceChain_succ, ih (by omega)]
    have h : (1 : ℝ) ≤ N * 1 - k := by
      have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      linarith
    simp only [Real.smoothTransition.one_of_one_le h]
    exact hy k (by omega)

/-- The time slices of the composite of the first `k ≤ M` pieces have smooth two-sided inverses,
when the slices of each piece `j < M` at parameters in `[0, 1]` have them. -/
theorem pieceChain_inverse {G : ℕ → ℝ × E → E} {N M : ℕ}
    (hinv : ∀ k < M, ∀ s ∈ Icc (0 : ℝ) 1, ∃ ψ : E → E,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ p, ψ (G k (s, p)) = p) ∧ ∀ p, G k (s, ψ p) = p)
    (k : ℕ) (hk : k ≤ M) (t : ℝ) :
    ∃ ψ : E → E, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ p, ψ (pieceChain G N k (t, p)) = p) ∧ ∀ p, pieceChain G N k (t, ψ p) = p := by
  induction k with
  | zero => exact ⟨id, contDiff_id, fun p => rfl, fun p => rfl⟩
  | succ k ih =>
    obtain ⟨ψ₀, hψ₀, h₀, h₀'⟩ := ih (by omega)
    obtain ⟨ψ₁, hψ₁, h₁, h₁'⟩ := hinv k (by omega) (Real.smoothTransition (N * t - k))
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    refine ⟨ψ₀ ∘ ψ₁, hψ₀.comp hψ₁, fun p => ?_, fun p => ?_⟩
    · simp only [Function.comp_apply, pieceChain_succ, h₁, h₀]
    · simp only [Function.comp_apply, pieceChain_succ, h₀', h₁']

end TangleStacking
