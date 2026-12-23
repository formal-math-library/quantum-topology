import Canon.Data.ZMod.Elementary
import Canon.LinearAlgebra.Matrix.Elementary.Basic

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Integer matrix invertible modulo `p`.** A square integer matrix `A` is invertible
modulo `p` if some integer matrix `B` has `AB ≡ I (mod p)` and `BA ≡ I (mod p)`, where
congruence of integer matrices means congruence of corresponding entries. The source takes `p`
prime. The body does not use primality, so the definition is stated for every `p : ℕ`: at
`p = 1` every matrix qualifies, and at `p = 0` it is invertibility over `ℤ`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Exercise 14.17
(definition embedded in the exercise statement, p. 396).
Catalogue: nt-def-matrix-invertible-modulo-a-prime. -/
def IsInvertibleMod (p : ℕ) (A : Matrix n n ℤ) : Prop :=
  ∃ B : Matrix n n ℤ, ∀ i j,
    (A * B) i j ≡ (1 : Matrix n n ℤ) i j [ZMOD p] ∧ (B * A) i j ≡ (1 : Matrix n n ℤ) i j [ZMOD p]

end Matrix

namespace Int

/-- **Balanced Chinese remainder reconstruction** (step 2 of the modular matrix multiplication
algorithm). The inputs are moduli `n_1, …, n_k` with product `n` and residues
`c_i ∈ ℤ/n_iℤ`. Let `n_i^* = n / n_i` and let `t_i` be the representative in `[0, n_i)` of
`(n_i^* mod n_i)^{-1}`. The output is the balanced remainder modulo `n`, in `[−n/2, n/2)`, of
`Σ_i c_i n_i^* t_i`, where `c_i` is read as its representative in `[0, n_i)`. For pairwise-
coprime moduli this is the unique `x ∈ [−n/2, n/2)` with `x ≡ c_i (mod n_i)` for every `i`.
For `k = 0` it is `0`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §4.4, unnumbered
(algorithm, pp. 85–86).
Catalogue: nt-con-modular-crt-based-integer-matrix-multiplication-algorithm. -/
def chineseRemainderBalanced {k : ℕ} (ns : Fin k → ℕ) (c : (i : Fin k) → ZMod (ns i)) : ℤ :=
  (∑ i, ((c i).val : ℤ) * ((∏ j, ns j) / ns i : ℕ) *
    ((((∏ j, ns j) / ns i : ℕ) : ZMod (ns i))⁻¹.val : ℤ)).bmod (∏ j, ns j)

end Int

namespace Matrix

/-- **Modular (CRT-based) integer matrix multiplication.** Given moduli `n_1, …, n_k` and integer
matrices `A`, `B`, the algorithm first reduces `A` and `B` modulo each `n_i` and multiplies the
reductions in `ℤ/n_iℤ`. It then recovers each entry `c_rt` from its `k` residues as a balanced
remainder modulo `n = ∏ n_i` by the Chinese remainder theorem
(`Int.chineseRemainderBalanced`), and outputs the matrix of the `c_rt`. When the `n_i` are
pairwise coprime and `n > 2M²m` (with `M` bounding the entries of the `m × m` matrices `A`, `B`),
the output is `AB`. Without these hypotheses the output is still defined but need not be `AB`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §4.4, unnumbered
(algorithm, pp. 85–86).
Catalogue: nt-con-modular-crt-based-integer-matrix-multiplication-algorithm. -/
def modularMul {l m o : Type*} [Fintype m] {k : ℕ} (ns : Fin k → ℕ) (A : Matrix l m ℤ)
    (B : Matrix m o ℤ) : Matrix l o ℤ :=
  of fun r t => Int.chineseRemainderBalanced ns fun i =>
    (A.map (Int.cast : ℤ → ZMod (ns i)) * B.map (Int.cast : ℤ → ZMod (ns i))) r t

end Matrix
