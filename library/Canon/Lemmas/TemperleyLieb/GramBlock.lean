import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.Ring
import Canon.Lemmas.TemperleyLieb.QuantumInteger

/-!
# Gram determinants of Temperley–Lieb cell modules on the critical line

The Gram determinants `D n p` of the cell modules of the Temperley–Lieb algebras (`n` points,
`p` arcs, `t = n - 2 p` through strands, `c n p` link states) are polynomials in the loop value
that obey the recursion

`D (n+1) (p+1) * S_t ^ c n p = D n (p+1) * D n p * S_(t+1) ^ c n p`,  `t = n + 1 - 2 (p + 1)`,

where `S_k` is the Chebyshev polynomial `Polynomial.Chebyshev.S`, whose value at `q + q⁻¹` is
the quantum integer `[k + 1]`. The recursion comes from a change of basis: the Gram matrix with
`t + 1` through strands on `n + 1` points becomes block diagonal after a unitriangular change of
basis, with blocks the Gram matrix with `t` through strands on `n` points and a multiple of the
one with `t + 2` through strands on `n` points, for generic loop values.

The first part (namespace `GramCritical`) treats the recursion abstractly, for any family of
polynomials obeying it:

* `GramCritical.mul_prodS_eq`: the closed formula, written without division,
  `D n p * ∏_{j < p} S_j ^ c n (p-1-j) = ∏_{j < p} S_(t+1+j) ^ c n (p-1-j)`;
* `GramCritical.eval_ne_zero_of_recursion`: in characteristic zero, at `q + q⁻¹` with `q ^ 2` a
  primitive `m`-th root of unity, `D n p` does not vanish when `t = m - 1`. This rests on
  `TemperleyLiebB.QuantumInteger.rootMultiplicity_S_add`: at such a point the root multiplicity
  of `S_k` only depends on `k` modulo `m`.

The second part (namespace `GramBlock`) derives the recursion from the change of basis, for
abstract families of matrices of polynomials:

* `GramBlock.det_eq_of_block`: the determinant of a matrix that a block unitriangular change of
  basis makes block diagonal;
* `GramBlock.eq_of_eval_eq_of_eval_ne_zero`: two polynomials over an infinite field that take
  the same values away from the zeros of a nonzero polynomial are equal;
* `GramBlock.det_map_eval_ne_zero_of_through_block`: the determinants of the evaluated matrices
  with `m - 1` through strands do not vanish at `q + q⁻¹`, with `q ^ 2` a primitive `m`-th root
  of unity.
-/

namespace TemperleyLiebB

namespace GramCritical

open Polynomial Finset

section Field

variable {K : Type*} [Field K]

/-- The multiplicity of a root in a power. -/
theorem rootMultiplicity_pow' {f : K[X]} (hf : f ≠ 0) (x : K) (e : ℕ) :
    rootMultiplicity x (f ^ e) = e * rootMultiplicity x f := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero e hf) hf), ih]
    ring

/-- The multiplicity of a root in a finite product of powers of non-zero polynomials. -/
theorem rootMultiplicity_prod_pow {ι : Type*} (s : Finset ι) (f : ι → K[X]) (e : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (x : K) :
    rootMultiplicity x (∏ i ∈ s, f i ^ e i) = ∑ i ∈ s, e i * rootMultiplicity x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hne : (∏ i ∈ s, f i ^ e i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hfs i hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hfa) hne), rootMultiplicity_pow' hfa,
      ih hfs]

end Field

section Recursion

variable {K : Type*} [Field K]

/-- The product `∏_{j < p} S (a + j) ^ c n (p - 1 - j)` of powers of consecutive Chebyshev
polynomials, in which the exponents run through the row `n` of an array `c` backwards. -/
noncomputable def prodS (K : Type*) [Field K] (c : ℕ → ℕ → ℕ) (a : ℤ) (n p : ℕ) : K[X] :=
  ∏ j ∈ range p, Chebyshev.S K (a + j) ^ c n (p - 1 - j)

/-- The empty product `prodS` is `1`. -/
@[simp] theorem prodS_zero (c : ℕ → ℕ → ℕ) (a : ℤ) (n : ℕ) : prodS K c a n 0 = 1 := by
  simp [prodS]

/-- Splitting off the first factor of `prodS`. -/
theorem prodS_succ (c : ℕ → ℕ → ℕ) (a : ℤ) (n p : ℕ) :
    prodS K c a n (p + 1) = Chebyshev.S K a ^ c n p * prodS K c (a + 1) n p := by
  unfold prodS
  rw [prod_range_succ', mul_comm]
  congr 1
  · simp
  · refine prod_congr rfl fun j _ => ?_
    have e1 : a + ((j + 1 : ℕ) : ℤ) = a + 1 + j := by push_cast; ring
    have e2 : p + 1 - 1 - (j + 1) = p - 1 - j := by omega
    rw [e1, e2]

/-- If the array `c` obeys Pascal's rule, `prodS` of row `n + 1` is a product of two `prodS` of
row `n`. -/
theorem prodS_pascal (c : ℕ → ℕ → ℕ) (hc0 : ∀ n, c n 0 = 1)
    (hc : ∀ n k, 2 * (k + 1) ≤ n → c (n + 1) (k + 1) = c n (k + 1) + c n k) (a : ℤ) {n p : ℕ}
    (hp : 2 * p ≤ n) :
    prodS K c a (n + 1) (p + 1) = prodS K c a n (p + 1) * prodS K c a n p := by
  unfold prodS
  rw [prod_range_succ, prod_range_succ (n := p)]
  have e0 : p + 1 - 1 - p = 0 := by omega
  rw [e0, hc0, hc0]
  have key : ∀ j ∈ range p, Chebyshev.S K (a + j) ^ c (n + 1) (p + 1 - 1 - j) =
      Chebyshev.S K (a + j) ^ c n (p + 1 - 1 - j) * Chebyshev.S K (a + j) ^ c n (p - 1 - j) := by
    intro j hj
    have hj' : j < p := mem_range.mp hj
    have e : p + 1 - 1 - j = (p - 1 - j) + 1 := by omega
    rw [e, hc n (p - 1 - j) (by omega), pow_add]
  rw [prod_congr rfl key, prod_mul_distrib]
  exact mul_right_comm _ _ _

variable (c : ℕ → ℕ → ℕ) (D : ℕ → ℕ → K[X])

/-- The closed formula for a family of polynomials obeying the recursion of the Gram
determinants of the cell modules of the Temperley–Lieb algebras. -/
theorem mul_prodS_eq [CharZero K] (hc0 : ∀ n, c n 0 = 1)
    (hc : ∀ n k, 2 * (k + 1) ≤ n → c (n + 1) (k + 1) = c n (k + 1) + c n k)
    (hD0 : ∀ n, D n 0 = 1) (hD1 : ∀ n p, n + 1 = 2 * p → D n p = 1)
    (hD : ∀ n p, 2 * (p + 1) ≤ n + 1 →
      D (n + 1) (p + 1) * Chebyshev.S K ((n : ℤ) + 1 - 2 * ((p : ℤ) + 1)) ^ c n p =
        D n (p + 1) * D n p * Chebyshev.S K ((n : ℤ) + 1 - 2 * ((p : ℤ) + 1) + 1) ^ c n p)
    (n p : ℕ) (hnp : 2 * p ≤ n + 1) :
    D n p * prodS K c 0 n p = prodS K c ((n : ℤ) - 2 * p + 1) n p := by
  induction n generalizing p with
  | zero =>
    have hp : p = 0 := by omega
    subst hp
    simp [hD0]
  | succ n ih =>
    rcases p with _ | p
    · simp [hD0]
    · rcases Nat.lt_or_ge (n + 1) (2 * (p + 1)) with hlt | hge
      · -- boundary: `n + 2 = 2 * (p + 1)`
        have hb : n + 1 + 1 = 2 * (p + 1) := by omega
        rw [hD1 (n + 1) (p + 1) hb, one_mul]
        have e : ((n + 1 : ℕ) : ℤ) - 2 * ((p + 1 : ℕ) : ℤ) + 1 = 0 := by
          have : ((n + 1 + 1 : ℕ) : ℤ) = ((2 * (p + 1) : ℕ) : ℤ) := by rw [hb]
          push_cast at this ⊢
          linarith
        rw [e]
      · -- interior
        have h1 := hD n p hge
        have ih1 := ih (p + 1) (by omega)
        have ih2 := ih p (by omega)
        have hP := prodS_pascal (K := K) c hc0 hc 0 (n := n) (p := p) (by omega)
        set t : ℤ := (n : ℤ) + 1 - 2 * ((p : ℤ) + 1) with ht
        have hQ := prodS_pascal (K := K) c hc0 hc (t + 1) (n := n) (p := p) (by omega)
        have hB1 := prodS_succ (K := K) c t n p
        have hB2 := prodS_succ (K := K) c (t + 1) n p
        have e1 : ((n : ℤ) - 2 * ((p + 1 : ℕ) : ℤ) + 1) = t := by rw [ht]; push_cast; ring
        have e2 : ((n : ℤ) - 2 * (p : ℤ) + 1) = t + 1 + 1 := by rw [ht]; ring
        have e3 : (((n + 1 : ℕ) : ℤ) - 2 * ((p + 1 : ℕ) : ℤ) + 1) = t + 1 := by
          rw [ht]; push_cast; ring
        rw [e1] at ih1
        rw [e2] at ih2
        rw [e3]
        have htnn : 0 ≤ t := by
          rw [ht]
          have : ((2 * (p + 1) : ℕ) : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hge
          push_cast at this
          linarith
        obtain ⟨t', ht'⟩ := Int.eq_ofNat_of_zero_le htnn
        have hSt : Chebyshev.S K t ^ c n p ≠ 0 := by
          rw [ht']
          exact pow_ne_zero _ (QuantumInteger.S_ne_zero t')
        apply mul_right_cancel₀ hSt
        rw [hP, hQ, hB2]
        calc D (n + 1) (p + 1) * (prodS K c 0 n (p + 1) * prodS K c 0 n p) *
              Chebyshev.S K t ^ c n p
            = (D (n + 1) (p + 1) * Chebyshev.S K t ^ c n p) *
              (prodS K c 0 n (p + 1) * prodS K c 0 n p) := by ring
          _ = (D n (p + 1) * prodS K c 0 n (p + 1)) * (D n p * prodS K c 0 n p) *
              Chebyshev.S K (t + 1) ^ c n p := by rw [h1]; ring
          _ = prodS K c t n (p + 1) * prodS K c (t + 1 + 1) n p *
              Chebyshev.S K (t + 1) ^ c n p := by rw [ih1, ih2]
          _ = Chebyshev.S K (t + 1) ^ c n p * prodS K c (t + 1 + 1) n p *
              prodS K c (t + 1) n p * Chebyshev.S K t ^ c n p := by rw [hB1]; ring

end Recursion

section Critical

variable {K : Type*} [Field K] [CharZero K] (c : ℕ → ℕ → ℕ) (D : ℕ → ℕ → K[X])

/-- The products `prodS` with a non-negative first index are not zero. -/
theorem prodS_ne_zero (a n p : ℕ) : prodS K c (a : ℤ) n p ≠ 0 := by
  unfold prodS
  refine prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ ?_
  have e : ((a : ℤ) + j) = ((a + j : ℕ) : ℤ) := by push_cast; exact rfl
  rw [e]
  exact QuantumInteger.S_ne_zero _

/-- The root multiplicity of a product `prodS` with a non-negative first index. -/
theorem rootMultiplicity_prodS (x : K) (a n p : ℕ) :
    rootMultiplicity x (prodS K c (a : ℤ) n p) =
      ∑ j ∈ range p, c n (p - 1 - j) * rootMultiplicity x (Chebyshev.S K ((a : ℤ) + j)) := by
  unfold prodS
  refine rootMultiplicity_prod_pow _ _ _ (fun j _ => ?_) x
  have e : ((a : ℤ) + j) = ((a + j : ℕ) : ℤ) := by push_cast; exact rfl
  rw [e]
  exact QuantumInteger.S_ne_zero _

/-- **Non-vanishing on the critical line.** Let `D n p` be polynomials obeying the recursion
of the Gram determinants of the cell modules of the Temperley–Lieb algebras (`n` points, `p`
arcs, `c n p` the number of link states):
`D (n+1) (p+1) * S_t ^ c n p = D n (p+1) * D n p * S_(t+1) ^ c n p` with `t = n + 1 - 2 (p + 1)`,
`D n 0 = 1`, and `D n p = 1` when `2 p = n + 1`. Then, over a field of characteristic zero, at
`δ = q + q⁻¹` with `q ^ 2` a primitive `m`-th root of unity (`m ≥ 2`), the polynomial `D n p`
does not vanish when the number `n - 2 p` of through strands is `m - 1`. -/
theorem eval_ne_zero_of_recursion (hc0 : ∀ n, c n 0 = 1)
    (hc : ∀ n k, 2 * (k + 1) ≤ n → c (n + 1) (k + 1) = c n (k + 1) + c n k)
    (hD0 : ∀ n, D n 0 = 1) (hD1 : ∀ n p, n + 1 = 2 * p → D n p = 1)
    (hD : ∀ n p, 2 * (p + 1) ≤ n + 1 →
      D (n + 1) (p + 1) * Chebyshev.S K ((n : ℤ) + 1 - 2 * ((p : ℤ) + 1)) ^ c n p =
        D n (p + 1) * D n p * Chebyshev.S K ((n : ℤ) + 1 - 2 * ((p : ℤ) + 1) + 1) ^ c n p)
    {q q' : K} (h : q * q' = 1) {m : ℕ} (hm : IsPrimitiveRoot (q ^ 2) m) (h2 : 2 ≤ m)
    {n p : ℕ} (hnp : n + 1 = 2 * p + m) : (D n p).eval (q + q') ≠ 0 := by
  have F := mul_prodS_eq c D hc0 hc hD0 hD1 hD n p (by omega)
  have e : ((n : ℤ) - 2 * p + 1) = (m : ℤ) := by
    have : ((n + 1 : ℕ) : ℤ) = ((2 * p + m : ℕ) : ℤ) := by rw [hnp]
    push_cast at this
    linarith
  rw [e] at F
  have e0 : (0 : ℤ) = ((0 : ℕ) : ℤ) := by simp
  rw [e0] at F
  have hne := prodS_ne_zero (K := K) c m n p
  have hD_ne : D n p ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at F
    exact hne F.symm
  have hmult := congrArg (rootMultiplicity (q + q')) F
  rw [rootMultiplicity_mul (by rw [F]; exact hne), rootMultiplicity_prodS,
    rootMultiplicity_prodS] at hmult
  have hsum : ∑ j ∈ range p,
      c n (p - 1 - j) * rootMultiplicity (q + q') (Chebyshev.S K (((m : ℕ) : ℤ) + j)) =
      ∑ j ∈ range p,
        c n (p - 1 - j) * rootMultiplicity (q + q') (Chebyshev.S K (((0 : ℕ) : ℤ) + j)) := by
    refine sum_congr rfl fun j _ => ?_
    have e1 : ((m : ℕ) : ℤ) + j = (j : ℤ) + m := add_comm _ _
    have e2 : ((0 : ℕ) : ℤ) + j = (j : ℤ) := by simp
    rw [e1, e2, QuantumInteger.rootMultiplicity_S_add h hm h2 j]
  rw [hsum] at hmult
  have hzero : rootMultiplicity (q + q') (D n p) = 0 := by omega
  intro hroot
  exact hD_ne (rootMultiplicity_eq_zero_iff.mp hzero hroot)

end Critical

end GramCritical

namespace GramBlock

open Matrix Polynomial

section Block

variable {R : Type*} [CommRing R] {I I₁ I₂ : Type*} [Fintype I] [DecidableEq I]
  [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]

/-- If a change of basis by a block unitriangular matrix turns the bilinear form with matrix `G`
into the block diagonal form with blocks `A` and `c • B`, then
`det G = det A * (c ^ card I₂ * det B)`. -/
theorem det_eq_of_block (e : I ≃ I₁ ⊕ I₂) (G : Matrix I I R) (M : Matrix I₁ I₂ R)
    (A : Matrix I₁ I₁ R) (B : Matrix I₂ I₂ R) (c : R)
    (h : (fromBlocks 1 M 0 1)ᵀ * reindex e e G * fromBlocks 1 M 0 1 =
      fromBlocks A 0 0 (c • B)) :
    G.det = A.det * (c ^ Fintype.card I₂ * B.det) := by
  have hU : (fromBlocks (1 : Matrix I₁ I₁ R) M 0 (1 : Matrix I₂ I₂ R)).det = 1 := by
    rw [det_fromBlocks_zero₂₁, det_one, det_one, one_mul]
  have hdet := congrArg Matrix.det h
  rw [det_mul, det_mul, det_transpose, hU, one_mul, mul_one, det_reindex_self,
    det_fromBlocks_zero₂₁, det_smul] at hdet
  exact hdet

end Block

section Generic

variable {K : Type*} [Field K]

/-- Two polynomials over an infinite field that take the same values at all points where a
nonzero polynomial `T` does not vanish are equal. -/
theorem eq_of_eval_eq_of_eval_ne_zero [Infinite K] {P Q : K[X]} (T : K[X]) (hT : T ≠ 0)
    (h : ∀ x, T.eval x ≠ 0 → P.eval x = Q.eval x) : P = Q := by
  have h0 : (P - Q) * T = 0 := by
    refine Polynomial.funext fun x => ?_
    rw [eval_mul, eval_sub, eval_zero]
    by_cases hx : T.eval x = 0
    · rw [hx, mul_zero]
    · rw [h x hx, sub_self, zero_mul]
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd h1 hT

/-- The determinant of a matrix of polynomials, evaluated at a point, is the determinant of the
matrix of values. -/
theorem det_map_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι K[X]) (x : K) :
    (G.map (eval x)).det = G.det.eval x := by
  have := RingHom.map_det (evalRingHom x) G
  simpa [RingHom.mapMatrix_apply, coe_evalRingHom] using this.symm

end Generic

section Critical

variable {K : Type*} [Field K] [CharZero K]

/-- Let `G t n` be square matrices of polynomials, indexed by finite types `L t n` (`t` through
strands, `n` points), such that `L n n` has one element, `det (G n n) = 1`, the matrix of values
of `G 0 (n+1)` at any point `x` is, up to reindexing, `x` times that of `G 1 n`, and, for every
point `x` at which the Chebyshev polynomials `S_0, …, S_(t+2)` do not vanish, a block
unitriangular change of basis turns the matrix of values of `G (t+1) (n+1)` into the block
diagonal matrix with blocks the matrix of values of `G t n` and `S_(t+2) (x) / S_(t+1) (x)`
times that of `G (t+2) n`. Then, in characteristic zero, at `q + q⁻¹` with `q ^ 2` a primitive
`m`-th root of unity, the matrix of values of `G (m-1) (m-1+2p)` has nonzero determinant. -/
theorem det_map_eval_ne_zero_of_through_block (L : ℕ → ℕ → Type*) [∀ t n, Fintype (L t n)]
    [∀ t n, DecidableEq (L t n)] (G : ∀ t n, Matrix (L t n) (L t n) K[X])
    (hL0 : ∀ n, Fintype.card (L n n) = 1) (hG0 : ∀ n, (G n n).det = 1)
    (hzero : ∀ n (x : K), ∃ e : L 0 (n + 1) ≃ L 1 n,
      reindex e e ((G 0 (n + 1)).map (eval x)) = x • (G 1 n).map (eval x))
    (hblock : ∀ t n (x : K), (∀ j : ℕ, j ≤ t + 2 → (Chebyshev.S K (j : ℤ)).eval x ≠ 0) →
      ∃ (e : L (t + 1) (n + 1) ≃ L t n ⊕ L (t + 2) n) (M : Matrix (L t n) (L (t + 2) n) K),
        (fromBlocks 1 M 0 1)ᵀ * reindex e e ((G (t + 1) (n + 1)).map (eval x)) *
            fromBlocks 1 M 0 1 =
          fromBlocks ((G t n).map (eval x)) 0 0
            (((Chebyshev.S K ((t + 2 : ℕ) : ℤ)).eval x /
              (Chebyshev.S K ((t + 1 : ℕ) : ℤ)).eval x) • (G (t + 2) n).map (eval x)))
    {q q' : K} (h : q * q' = 1) {m : ℕ} (hm : IsPrimitiveRoot (q ^ 2) m) (h2 : 2 ≤ m) (p : ℕ) :
    ((G (m - 1) (m - 1 + 2 * p)).map (eval (q + q'))).det ≠ 0 := by
  classical
  -- the polynomial whose zeros are excluded
  set T : ℕ → K[X] := fun t => ∏ j ∈ Finset.range (t + 3), Chebyshev.S K (j : ℤ) with hTdef
  have hT : ∀ t, T t ≠ 0 := fun t =>
    Finset.prod_ne_zero_iff.mpr fun j _ => QuantumInteger.S_ne_zero j
  have hTx : ∀ t x, (T t).eval x ≠ 0 →
      ∀ j : ℕ, j ≤ t + 2 → (Chebyshev.S K (j : ℤ)).eval x ≠ 0 := by
    intro t x hx j hj h0
    apply hx
    rw [hTdef, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) h0
  have hgen : ∀ t, ∃ x : K, (T t).eval x ≠ 0 := by
    intro t
    by_contra hcon
    exact hT t (Polynomial.funext fun x => by
      rw [not_not.mp (not_exists.mp hcon x), eval_zero])
  -- the three recursions, in terms of through strands
  have hcard : ∀ a b c n : ℕ, a = b + 1 → c = b + 2 → Fintype.card (L a (n + 1)) =
      Fintype.card (L b n) + Fintype.card (L c n) := by
    rintro _ t _ n rfl rfl
    obtain ⟨x, hx⟩ := hgen t
    obtain ⟨e, -, -⟩ := hblock t n x (hTx t x hx)
    rw [Fintype.card_congr e, Fintype.card_sum]
  have hZ : ∀ (a c n : ℕ) (z : ℤ), a = 0 → c = 1 → z = 0 →
      (G a (n + 1)).det * Chebyshev.S K z ^ Fintype.card (L c n) =
        1 * (G c n).det * Chebyshev.S K (z + 1) ^ Fintype.card (L c n) := by
    rintro _ _ n _ rfl rfl rfl
    rw [Chebyshev.S_zero, one_pow, mul_one, one_mul, zero_add, Chebyshev.S_one]
    refine Polynomial.funext fun x => ?_
    obtain ⟨e, he⟩ := hzero n x
    have hdet := congrArg Matrix.det he
    rw [det_reindex_self, det_smul, det_map_eval, det_map_eval] at hdet
    rw [hdet, eval_mul, eval_pow, eval_X, mul_comm]
  have hB : ∀ (a b c n : ℕ) (z : ℤ), a = b + 1 → c = b + 2 → z = (b : ℤ) + 1 →
      (G a (n + 1)).det * Chebyshev.S K z ^ Fintype.card (L c n) =
        (G b n).det * (G c n).det * Chebyshev.S K (z + 1) ^ Fintype.card (L c n) := by
    rintro _ t _ n _ rfl rfl rfl
    refine eq_of_eval_eq_of_eval_ne_zero (T t) (hT t) fun x hx => ?_
    have hS := hTx t x hx
    obtain ⟨e, M, hM⟩ := hblock t n x hS
    have hdet := det_eq_of_block e _ M _ _ _ hM
    rw [det_map_eval, det_map_eval, det_map_eval] at hdet
    have e1 : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by push_cast; exact rfl
    have e2 : ((t + 2 : ℕ) : ℤ) = (t : ℤ) + 1 + 1 := by push_cast; ring
    rw [e1, e2] at hdet
    have hne : (Chebyshev.S K ((t : ℤ) + 1)).eval x ≠ 0 := by
      rw [← e1]
      exact hS _ (by omega)
    simp only [eval_mul, eval_pow]
    rw [hdet, div_pow]
    field_simp
  -- the recursion in terms of the number of arcs
  have key := GramCritical.eval_ne_zero_of_recursion (K := K)
    (fun n p => Fintype.card (L (n - 2 * p) n))
    (fun n p => if 2 * p ≤ n then (G (n - 2 * p) n).det else 1) (fun n => hL0 n) ?_
    (fun n => by simp [hG0 n]) (fun n p hp => by rw [if_neg (by omega)]) ?_ h hm h2
    (n := m - 1 + 2 * p) (p := p) (by omega)
  · rw [if_pos (by omega), ← det_map_eval] at key
    have key' : ∀ a, a = m - 1 →
        ((G a (m - 1 + 2 * p)).map (eval (q + q'))).det ≠ 0 →
        ((G (m - 1) (m - 1 + 2 * p)).map (eval (q + q'))).det ≠ 0 := by
      rintro _ rfl h
      exact h
    exact key' _ (by omega) key
  · intro n k hk
    exact hcard _ _ _ _ (by omega) (by omega)
  · intro n k hk
    rcases Nat.eq_or_lt_of_le hk with hk | hk
    · -- no through strand
      rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
      exact hZ _ _ _ _ (by omega) (by omega) (by omega)
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      exact hB _ _ _ _ _ (by omega) (by omega) (by omega)

end Critical

end GramBlock

end TemperleyLiebB
