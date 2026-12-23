import Canon.NumberTheory.PrimalityTest.Probabilistic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Size
import Mathlib.GroupTheory.OrderOfElement

open Computability Computability.ProbabilisticExecution Polynomial

namespace Computability.ProbabilisticExecution

/-- The execution with run table `r`, kept only on the strings `σ` no proper prefix of which is in
the table's domain, and with `max t |σ|` steps. On a table that is already prefix-free and takes
at least `|σ|` steps on `σ` (as the loops below do: each draw takes at least as many steps as the
bits it reads) both changes are the identity; they make the carrier's two laws hold by
construction.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.5, Algorithm RS.
Catalogue: nt-con-algorithm-rs-random-non-increasing-sequence. -/
def ofTable {β : Type} (r : List Bool → Option (ℕ × β)) : ProbabilisticExecution β where
  run σ := if ∀ k < σ.length, (r (σ.take k)).isNone then
    (r σ).map fun x => (max x.1 σ.length, x.2) else none
  prefix_free ω τ a b h h' := by
    by_contra hτ
    have c₂ : ∀ k < (ω ++ τ).length, (r ((ω ++ τ).take k)).isNone := by
      by_contra hc; rw [if_neg hc] at h'; cases h'
    have c₃ := c₂ ω.length (by
      rw [List.length_append]; have := List.length_pos_iff.2 hτ; omega)
    rw [List.take_left] at c₃
    have c₁ : ∀ k < ω.length, (r (ω.take k)).isNone := by
      by_contra hc; rw [if_neg hc] at h; cases h
    rw [if_pos c₁, Option.isNone_iff_eq_none.mp c₃] at h
    cases h
  length_le ω t y h := by
    by_cases hc : ∀ k < ω.length, (r (ω.take k)).isNone
    · rw [if_pos hc] at h
      obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hx
      rw [← hx.1]
      exact le_max_right _ _
    · rw [if_neg hc] at h; cases h

end Computability.ProbabilisticExecution

namespace Nat

/-- The run table of Algorithm RS from the current value `n`, with at most `f` rounds: on the bits
`σ`, draw `n' ← {1, …, n}` (`uniformIcc 1 n`), test `n' = 1` (one step); if so stop with `(1)`,
otherwise prepend `n'` to the sequence produced from `n'`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.5, Algorithm RS.
Catalogue: nt-con-algorithm-rs-random-non-increasing-sequence. -/
def randomNonIncreasingLoop : ℕ → ℕ → List Bool → Option (ℕ × List ℕ)
  | 0, _, _ => none
  | f + 1, n, σ => (firstSplit (uniformIcc 1 n).run σ).bind fun a =>
      if a.1.2.toNat = 1 then (if a.2 = [] then some (a.1.1 + 1, [1]) else none)
      else (randomNonIncreasingLoop f a.1.2.toNat a.2).map fun r =>
        (a.1.1 + 1 + r.1, a.1.2.toNat :: r.2)

/-- Algorithm RS on input `m`: set `n_0 = m`; repeat `n_k ← {1, …, n_{k−1}}` until `n_k = 1`;
output `(n_1, …, n_k)`, a non-increasing sequence ending in `1`. A path `σ` is given `|σ| + 1`
rounds, which suffice: every draw from `{1, …, n}` with `n ≥ 2` reads at least one bit, and a
draw from `{1}` (only when `m = 1`) ends the loop. For `m = 0` no path halts.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.5, Algorithm RS.
Catalogue: nt-con-algorithm-rs-random-non-increasing-sequence. -/
noncomputable def randomNonIncreasingSeq (m : ℕ) : ProbabilisticExecution (List ℕ) :=
  ofTable fun σ => randomNonIncreasingLoop (σ.length + 1) m σ

/-- The test of one round of Algorithm RFN on the output `(n_1, …, n_k)` of Algorithm RS: test
`n_1, …, n_{k−1}` with `isPrime` (`τ n_i` steps each), form the product `y` of those found prime
(`len(m)^2` steps); if `y ≤ m`, draw `x ← {1, …, m}` and accept when `x ≤ y`, else reject.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.6, Algorithm RFN.
Catalogue: nt-con-algorithm-rfn-random-factored-number. -/
noncomputable def randomFactoredAccept (isPrime : ℕ → Bool) (τ : ℕ → ℕ) (m : ℕ) (ns : List ℕ) :
    ProbabilisticExecution Bool :=
  let t := (ns.dropLast.map τ).sum + m.size ^ 2
  let y := (ns.dropLast.filter isPrime).prod
  if y ≤ m then ofTable fun σ =>
    ((uniformIcc 1 m).run σ).map fun x => (t + x.1, decide (x.2 ≤ (y : ℤ)))
  else deterministic t false

/-- Algorithm RFN on input `m`, with deterministic primality test `isPrime` taking `τ n` steps on
`n`: repeat `(n_1, …, n_k) ← RS(m)`, let `(p_1, …, p_r)` be the `n_i` (`i < k`) that `isPrime`
accepts, in order and with multiplicity, `y = p_1 ⋯ p_r`, and if `y ≤ m` draw `x ← {1, …, m}`;
until `x ≤ y`. Output `(p_1, …, p_r)`, the factorisation of `y` (the empty list for `y = 1`).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.6, Algorithm RFN.
Catalogue: nt-con-algorithm-rfn-random-factored-number. -/
noncomputable def randomFactored (isPrime : ℕ → Bool) (τ : ℕ → ℕ) (m : ℕ) :
    ProbabilisticExecution (List ℕ) :=
  (rejectionSampling (randomNonIncreasingSeq m) (randomFactoredAccept isPrime τ m)).map
    fun ns => ns.dropLast.filter isPrime

/-- Step (2) of Algorithm AKS on `n > 1`: the smallest `r > 1` with `gcd(n, r) > 1`, or with
`gcd(n, r) = 1` and the multiplicative order of `[n]_r` in `ℤ_r^*` greater than `4 len(n)^2`
(`r = n` qualifies). Junk value `0` for `n ≤ 1`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Fig. 21.1, §21.2.
Catalogue: nt-con-aks-primality-test-2. -/
noncomputable def aksModulus (n : ℕ) : ℕ :=
  if h : 1 < n then
    Nat.find (p := fun r => 1 < r ∧
      (1 < n.gcd r ∨ (n.gcd r = 1 ∧ 4 * n.size ^ 2 < orderOf (n : ZMod r))))
      ⟨n, h, Or.inl (by rwa [Nat.gcd_self])⟩
  else 0

/-- The congruence of step (5) of Algorithm AKS: `(X + j)^n ≡ X^n + j (mod X^r − 1)` in
`ℤ_n[X]`, i.e. `X^r − 1` divides `(X + j)^n − (X^n + j)` in `(ZMod n)[X]`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Fig. 21.1, §21.2.
Catalogue: nt-con-aks-primality-test-2. -/
def AKSCongruence (n r j : ℕ) : Prop :=
  (X ^ r - 1 : (ZMod n)[X]) ∣ (X + C (j : ZMod n)) ^ n - (X ^ n + C (j : ZMod n))

open Classical in
/-- Algorithm AKS on `n`: (1) if `n = a^b` with `a > 1`, `b > 1`, return `false`; (2) let `r` be
`Nat.aksModulus n`; (3) if `r = n`, return `true`; (4) if `gcd(n, r) > 1`, return `false`;
(5) if `(X + j)^n ≢ X^n + j (mod X^r − 1)` in `ℤ_n[X]` for some `1 ≤ j ≤ 2 len(n) ⌊r^{1/2}⌋ + 1`,
return `false`; (6) return `true`. For `n ≤ 1`, outside the source's `n > 1`, it returns `false`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Fig. 21.1, §21.2.
Catalogue: nt-con-aks-primality-test-2. -/
noncomputable def aksTest (n : ℕ) : Bool :=
  if n ≤ 1 then false
  else if ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a ^ b = n then false
  else if aksModulus n = n then true
  else if 1 < n.gcd (aksModulus n) then false
  else decide (∀ j ∈ Finset.Icc 1 (2 * n.size * (aksModulus n).sqrt + 1),
    AKSCongruence n (aksModulus n) j)

end Nat
