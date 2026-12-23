import Canon.NumberTheory.DirichletCharacter.CanonicalGenerators
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Padics.PadicVal.Defs

namespace DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R] {N : ℕ}

/-- The local factor of `χ` at a unitary divisor `q` of `N` (`q ∣ N`, `gcd(q, N/q) = 1`): the
pullback of `χ` along the canonical map `(ℤ/qℤ)ˣ → (ℤ/Nℤ)ˣ` sending `a mod q` to the class that is
`a mod q` and `1 mod N/q`. For `q = p ^ e ∥ N` this is the source's `εᵢ`, and the family
`p ↦ χ.localFactor (p ^ N.factorization p)` is the factorization of `χ` into local characters. If
`q` is not a unitary divisor, the value is the trivial character.

See more: stein-modular-forms-computational, Algorithm 4.16, p. 71.
Catalogue: nt-con-factorization-of-a-dirichlet-character-into-local-characters. -/
noncomputable def localFactor (χ : DirichletCharacter R N) (q : ℕ) : DirichletCharacter R q :=
  if h : q.Coprime (N / q) ∧ q ∣ N then
    MulChar.ofUnitHom <| χ.toUnitHom.comp <| Units.map <|
      (ZMod.castHom (dvd_of_eq (Nat.mul_div_cancel' h.2).symm) (ZMod N)).toMonoidHom.comp <|
        (ZMod.chineseRemainder h.1).symm.toMonoidHom.comp (MonoidHom.inl _ _)
  else 1

open scoped Classical in
/-- Algorithm 4.19: the conductor of `χ` computed from its local factors. For each prime `p ∣ N`
let `ψ` be the local factor at `p ^ e ∥ N` and `r` its order. Set `cₚ = 1` if `ψ` is trivial, and
otherwise `cₚ = p ^ (v_p(r) + 1)`, doubled when `p = 2` and `ψ(5) ≠ 1`. The output is `∏ cₚ`.

See more: stein-modular-forms-computational, Algorithm 4.19, p. 71.
Catalogue: nt-con-algorithm-to-compute-the-conductor-of-a-dirichlet-character. -/
noncomputable def conductorByLocalOrders (χ : DirichletCharacter R N) : ℕ :=
  ∏ p ∈ N.primeFactors,
    let ψ := χ.localFactor (p ^ N.factorization p)
    if orderOf ψ = 1 then 1
    else p ^ (padicValNat p (orderOf ψ) + 1) * if p = 2 ∧ ψ 5 ≠ 1 then 2 else 1

end DirichletCharacter

/-- The Kronecker symbol `(a/n)` for `n ≥ 0`: the product `∏ (a/pᵢ)` over the prime factors `pᵢ`
of `n` counted with multiplicity. Here `(a/p)` is the Legendre symbol (`jacobiSym a p`) for odd
`p`, and `(a/2)` is `0` for even `a`, `1` for `a ≡ ±1 (mod 8)` and `-1` for `a ≡ ±3 (mod 8)`
(Mathlib's `χ₈`). The source takes `n > 0`. For `n = 0` we follow Cohen's convention
`(a/0) = 1` if `a = ±1` and `0` otherwise.

See more: stein-modular-forms-computational, §4.5, unnumbered, p. 72-73.
Catalogue: nt-def-kronecker-symbol-2. -/
def DirichletCharacter.kroneckerSym (a : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then (if a = 1 ∨ a = -1 then 1 else 0)
  else (n.primeFactorsList.map fun p => if p = 2 then ZMod.χ₈ (a : ZMod 8) else jacobiSym a p).prod

/-- The Kronecker symbol `(a/n)` for `n ∈ ℤ`: `(a/n) = (a / -1) · (a/|n|)` for `n < 0`, where
`(a / -1) = -1` if `a < 0` and `1` if `a ≥ 0`; for `n ≥ 0` it is `kroneckerSym a n`.

We read the source as having a likely misprint here: the factor at `-1` is the sign of `a` (with `(0 / -1) = 1`), not a constant
`-1` for every `a ≠ 0`. A constant `-1` would give `(1 / -1) = -1`, so `a ↦ (a / -1)` would not
be multiplicative in `a`; the sign of `a` is the convention this definition carries.

See more: stein-modular-forms-computational, Remark 4.21, p. 73.
Catalogue: nt-def-kronecker-symbol-3. -/
def kroneckerSymInt (a n : ℤ) : ℤ :=
  (if n < 0 ∧ a < 0 then -1 else 1) * DirichletCharacter.kroneckerSym a n.natAbs

/-- Algorithm 4.23: the Kronecker symbol `(•/n)` as a Dirichlet character. The output is a pair:
the modulus `N` and the values `[(g₀/n), …, (gₖ/n)]` at the canonical generators `gᵢ` of
`(ℤ/Nℤ)ˣ`, each taken at its least non-negative representative. Here `N = 4n` if `n ≡ 2 (mod 4)`
and `N = n` otherwise. Then `a ↦ (a/n)` is a function of `a mod N`, so it is a character on
`(ℤ/Nℤ)ˣ`, and every unit modulo `N` is coprime to `n`.

Read literally, step (1) takes `N` from Lemma 4.22 (`M` the product of the primes of odd
exponent in `n`, and `N = M` or `8M`). For `n = 200` that gives `N = 16` and the entry
`(15/200) = 0`, which is not a character value. The source's own Examples 4.24 and 4.25 use
`N = 200` and `N = 420`, which is the modulus chosen here.

See more: stein-modular-forms-computational, Algorithm 4.23, p. 73.
Catalogue: nt-con-algorithm-to-represent-a-kronecker-symbol-as-a-dirichlet-cha. -/
noncomputable def kroneckerSymGeneratorValues (n : ℕ) : ℕ × List ℤ :=
  let N := if n % 4 = 2 then 4 * n else n
  (N, (ZMod.canonicalUnitGenerators N).map fun g => DirichletCharacter.kroneckerSym (g.val : ℤ) n)

namespace DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R] {N : ℕ}

open scoped Classical in
/-- Algorithm 4.26: a quadratic character `χ` of modulus `N` written as a Kronecker symbol. Let
`f` be the conductor of `χ` and `χ₂` the local factor of `χ` at `2 ^ v₂(N) ∥ N`. The output is
`a ↦ (a/f)` if `χ₂(-1) = 1`, and `a ↦ (a/f) · (-1/a)` otherwise. The test always passes when `N`
is odd, and for a quadratic `χ` over `ℂ` it says `χ(-1) = (-1/f)`.

Read literally, steps (2) and (3) output `(•/f)` when `f` is odd or `χ(-1) = 1`. That output fails
when the odd part of `f` is `3 mod 4`: `χ₄ · (•/3)` has conductor `12` and `χ(-1) = 1`, but
`χ(7) = -1` while `(7/12) = 1`. The test here is the parity of the `2`-local factor, the one
the source's correctness paragraph uses (its `2`-parts `[-1]`, `[1, -1]`, `[-1, -1]`).

See more: stein-modular-forms-computational, Algorithm 4.26, p. 74.
Catalogue: nt-con-algorithm-to-write-a-quadratic-dirichlet-character-as-a-kron. -/
noncomputable def kroneckerSymOfQuadratic (χ : DirichletCharacter R N) : ℤ → ℤ :=
  if χ.localFactor (2 ^ N.factorization 2) (-1) = 1 then fun a => kroneckerSym a χ.conductor
  else fun a => kroneckerSym a χ.conductor * kroneckerSymInt (-1) a

/-- The Gauss sum `τ(χ) = Σ_{r mod N} χ(r) ζ^r` with `ζ = e^{2πi/N}`, for `χ` of modulus `N`
(Mathlib's `gaussSum` with the standard additive character `ZMod.stdAddChar`). The source's
standing assumption is that `χ` is primitive, so `N` is its conductor `f`. The source writes
`Σ_{r=1}^{f-1}`, which agrees for `f ≥ 2` since `χ(0) = 0`; for `f = 1` the sum here is `1`.

See more: stein-modular-forms-computational, §5.2.2, p. 86, unnumbered.
Catalogue: nt-def-gauss-sum-4. -/
noncomputable def stdGaussSum [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  gaussSum χ ZMod.stdAddChar

end DirichletCharacter
