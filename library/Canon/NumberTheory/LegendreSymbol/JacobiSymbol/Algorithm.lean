import Canon.Computability.Probabilistic.Complexity
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

open NumberTheorySymbols
open scoped ENNReal

/-- One pass of Shoup's Euclidean-style loop on `(a, n)` with sign `σ`: reduce `a` modulo `n`; if
`a = 0`, return `σ` when `n = 1` and `0` otherwise; else write `a = 2^h a'` with `a'` odd, flip
`σ` if `h` is odd and `n ≢ ±1 (mod 8)`, flip `σ` if `a' ≢ 1` and `n ≢ 1 (mod 4)`, and continue on
`(n, a')`. The modulus strictly decreases (`a' ≤ a mod n < n`). At `n = 0` it returns `1`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §12.3, unnumbered
algorithm (p. 348).
Catalogue: nt-con-euclidean-style-algorithm-for-computing-the-jacobi-symbol. -/
def jacobiSymAlgorithm.loop (a n : ℕ) (σ : ℤ) : ℤ :=
  if hn : n = 0 then 1 else
  if ha : a % n = 0 then (if n = 1 then σ else 0) else
  let h := padicValNat 2 (a % n)
  let a' := Nat.divMaxPow (a % n) 2
  let σ₁ := if h % 2 = 1 ∧ n % 8 ≠ 1 ∧ n % 8 ≠ 7 then -σ else σ
  let σ₂ := if a' % 4 ≠ 1 ∧ n % 4 ≠ 1 then -σ₁ else σ₁
  loop n a' σ₂
termination_by n
decreasing_by
  exact lt_of_le_of_lt
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) ⟨_, (Nat.divMaxPow_mul_pow_padicValNat 2 _).symm⟩)
    (Nat.mod_lt _ (Nat.pos_of_ne_zero hn))

/-- Shoup's Euclidean-style algorithm for the Jacobi symbol `(a | n)`: start with `σ = 1` and run
`jacobiSymAlgorithm.loop` on `(a mod n, n)`, never factoring `a` or `n`. The source's input is
`n` odd and positive, `a ∈ ℤ`; the function is total (`1` at `n = 0`, like `J(a | 0)`).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §12.3, unnumbered
algorithm (p. 348).
Catalogue: nt-con-euclidean-style-algorithm-for-computing-the-jacobi-symbol. -/
def jacobiSymAlgorithm (a : ℤ) (n : ℕ) : ℤ :=
  jacobiSymAlgorithm.loop (a % n).toNat n 1

namespace ZMod

/-- The Jacobi map `J_n : ℤ_n^* → {±1}`, `[a]_n ↦ (a | n)`, as a group homomorphism into
`ℤˣ = {±1}`. It is evaluated on the representative `rep([a]) = (a : ZMod n).val`; any other
representative gives the same value (`jacobiSym.mod_left`). The source takes `n` odd and positive;
here `n` is any natural number, `J_0` being trivial.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §12.2, unnumbered,
prose (p. 347).
Catalogue: nt-con-jacobi-map-jacobi-symbol-as-a-group-homomorphism. -/
def jacobiMap (n : ℕ) : (ZMod n)ˣ →* ℤˣ where
  toFun u := Units.mkOfMulEqOne J(((u : ZMod n).val : ℤ) | n) J(((u : ZMod n).val : ℤ) | n) <| by
    rw [← sq]
    exact jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact val_coe_unit_coprime u)
  map_one' := by
    ext
    rw [Units.val_mkOfMulEqOne, Units.val_one, val_one_eq_one_mod, Int.natCast_mod,
      Nat.cast_one, ← jacobiSym.mod_left, jacobiSym.one_left, Units.val_one]
  map_mul' u v := by
    ext
    rw [Units.val_mkOfMulEqOne, Units.val_mul, Units.val_mul, val_mul, Int.natCast_mod,
      Nat.cast_mul, ← jacobiSym.mod_left, jacobiSym.mul_left, Units.val_mkOfMulEqOne,
      Units.val_mkOfMulEqOne]

/-- The pseudosquares modulo `n`: the classes in the kernel of the Jacobi map that are not squares
in `ℤ_n^*`, `Ker J_n \ (ℤ_n^*)²`. The squares `(ℤ_n^*)²` are `{u | IsSquare u}`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §12.6, unnumbered
("The quadratic residuosity assumption", p. 355).
Catalogue: nt-def-quadratic-residuosity-assumption. -/
def pseudosquares (n : ℕ) : Set (ZMod n)ˣ :=
  {u | u ∈ (jacobiMap n).ker ∧ ¬IsSquare u}

/-- A RAM algorithm decides quadratic residuosity if, for all distinct primes `p, q`, on input
`(n, rep(α))` with `n = pq` (one number per cell; the factorization is not given) and every
`α ∈ Ker J_n`, it halts with output `1` when `α ∈ (ℤ_n^*)²` and `0` when `α` is a pseudosquare.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §12.6, unnumbered
("The quadratic residuosity assumption", p. 355).
Catalogue: nt-def-quadratic-residuosity-assumption. -/
def DecidesQuadraticResiduosity (A : Computability.RAM.Algorithm) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ u ∈ (jacobiMap (p * q)).ker,
    ∃ h : Computability.encodeNats [p * q, (u : ZMod (p * q)).val] ∈ A.valid,
      (Computability.RAM.readOutput (Part.get _ (A.halts _ h)).mem = [1] ∧ IsSquare u) ∨
        (Computability.RAM.readOutput (Part.get _ (A.halts _ h)).mem = [0] ∧ ¬IsSquare u)

/-- The moduli of the QR experiment at security parameter `ℓ`: the ordered pairs `(p, q)` of
distinct primes of bit length `ℓ` (`2^{ℓ-1} ≤ p, q < 2^ℓ`), with `n = pq`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §12.6, unnumbered
("The quadratic residuosity assumption", p. 355).
Catalogue: nt-def-quadratic-residuosity-assumption. -/
def balancedPrimePairs (ℓ : ℕ) : Set (ℕ × ℕ) :=
  {pq | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≠ pq.2 ∧ pq.1.size = ℓ ∧ pq.2.size = ℓ}

/-- The probability that the probabilistic RAM program `P` outputs `1` on input cells
`[n, rep(α)]` when `(p, q)` is uniform in `balancedPrimePairs ℓ`, `n = pq`, and `α` is uniform in
`S n`: the average over `(p, q)` of the average over `α` of `P[P(n, rep(α)) outputs [1]]` (an
empty set averages to `0`).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §12.6, unnumbered
("The quadratic residuosity assumption", p. 355).
Catalogue: nt-def-quadratic-residuosity-assumption. -/
noncomputable def qrAcceptProb (P : List Computability.RandRAM.Instr) (ℓ : ℕ)
    (S : ∀ n : ℕ, Set (ZMod n)ˣ) : ℝ≥0∞ :=
  ((balancedPrimePairs ℓ).encard : ℝ≥0∞)⁻¹ * ∑' pq : balancedPrimePairs ℓ,
    ((S (pq.1.1 * pq.1.2)).encard : ℝ≥0∞)⁻¹ * ∑' α : S (pq.1.1 * pq.1.2),
      (Computability.RandRAM.execution P (Computability.encodeNats
        [pq.1.1 * pq.1.2, ((α : (ZMod (pq.1.1 * pq.1.2))ˣ) : ZMod (pq.1.1 * pq.1.2)).val])
        ).outputProb [1]

/-- The advantage of `P` at security parameter `ℓ` in distinguishing a uniform square of
`ℤ_n^*` from a uniform pseudosquare, `n = pq` with `(p, q)` uniform in `balancedPrimePairs ℓ`:
`|P[P outputs 1 | α ← (ℤ_n^*)²] − P[P outputs 1 | α ← Ker J_n \ (ℤ_n^*)²]|`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §12.6, unnumbered
("The quadratic residuosity assumption", p. 355).
Catalogue: nt-def-quadratic-residuosity-assumption. -/
noncomputable def qrAdvantage (P : List Computability.RandRAM.Instr) (ℓ : ℕ) : ℝ :=
  |(qrAcceptProb P ℓ fun _ => {u | IsSquare u}).toReal - (qrAcceptProb P ℓ pseudosquares).toReal|

/-- A probabilistic RAM program is polynomial-time on the inputs of the QR experiment: on every
`x = [pq, rep(α)]` (`p ≠ q` primes, `α ∈ Ker J_pq`) every execution path of some length
`l ≤ (len x + 2)^C` is complete, whatever the random bits (strict polynomial time), and after `t`
steps every stored number `m` has `log(|m| + 2) ≤ (len x + t + 2)^C`, `len` Lenstra's
`Computability.logLength`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §12.6, unnumbered
("The quadratic residuosity assumption", p. 355).
Catalogue: nt-def-quadratic-residuosity-assumption. -/
def IsPolynomialTimeOnResiduosityInputs (P : List Computability.RandRAM.Instr) : Prop :=
  (∃ C : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ u ∈ (jacobiMap (p * q)).ker,
    ∃ l : ℕ, (l : ℝ) ≤ (Computability.logLength [p * q, (u : ZMod (p * q)).val] + 2) ^ C ∧
      Computability.RandRAM.RunningTimeStrictlyBoundedBy P
        (Computability.encodeNats [p * q, (u : ZMod (p * q)).val]) l) ∧
  ∃ C : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ u ∈ (jacobiMap (p * q)).ker,
    ∀ (w : List Bool) (s : Computability.RAM.State) (i : ℕ),
      Computability.RandRAM.drive P w (Computability.RAM.initState
        (Computability.encodeNats [p * q, (u : ZMod (p * q)).val])) = some s →
      Real.log (|(s.mem i : ℝ)| + 2) ≤
        (Computability.logLength [p * q, (u : ZMod (p * q)).val] + w.length + 2) ^ C

/-- The quadratic residuosity (QR) assumption: given `n = pq` alone, a random pseudosquare cannot
be told from a random square efficiently. Every probabilistic RAM program polynomial-time on the
inputs `[n, rep(α)]` has negligible advantage `qrAdvantage P ℓ` (below `ℓ^{-c}` for every `c` and
all large `ℓ`), `n = pq` for `(p, q)` uniform among the pairs of distinct primes of bit length `ℓ`
and `α` uniform in `(ℤ_n^*)²` or in `Ker J_n \ (ℤ_n^*)²`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §12.6, unnumbered
("The quadratic residuosity assumption", p. 355).
Catalogue: nt-def-quadratic-residuosity-assumption. -/
def QuadraticResiduosityAssumption : Prop :=
  ∀ P : List Computability.RandRAM.Instr, IsPolynomialTimeOnResiduosityInputs P →
    ∀ c : ℕ, ∀ᶠ ℓ in Filter.atTop, qrAdvantage P ℓ ≤ ((ℓ : ℝ) ^ c)⁻¹

/-- The Jacobi map is the Jacobi symbol of the representative.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §12.2, unnumbered,
prose (p. 347).
Catalogue: nt-con-jacobi-map-jacobi-symbol-as-a-group-homomorphism. -/
@[simp]
theorem jacobiMap_apply (n : ℕ) (u : (ZMod n)ˣ) :
    (jacobiMap n u : ℤ) = J(((u : ZMod n).val : ℤ) | n) :=
  rfl

end ZMod
