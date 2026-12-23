import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R]

open scoped Classical in
/-- A map `ε : ℤ → R` is a Dirichlet character of modulus `N` over `R` (with values in `⟨ζ⟩`)
if some homomorphism `f : (ℤ/Nℤ)ˣ → ⟨ζ⟩` gives `ε a = f (a mod N)` when `a` is a unit modulo `N`
(equivalently `gcd(a, N) = 1`), and `ε a = 0` otherwise.

See more: stein-modular-forms-computational, Definition 4.1, p. 64.
Catalogue: nt-def-dirichlet-character-3. -/
def IsCharacterMap (ζ : Rˣ) (N : ℕ) (ε : ℤ → R) : Prop :=
  ∃ f : (ZMod N)ˣ →* Subgroup.zpowers ζ, ∀ a : ℤ,
    ε a = if h : IsUnit (a : ZMod N) then ((f h.unit : Rˣ) : R) else 0

/-- `D(N,R)`: the subgroup of Dirichlet characters of modulus `N` over `R` whose values on
`(ℤ/Nℤ)ˣ` lie in the cyclic group `⟨ζ⟩`.

See more: stein-modular-forms-computational, §4.1, p. 64, unnumbered (following Definition 4.1).
Catalogue: nt-not-d-n-r-the-group-of-dirichlet-characters-of-modulus-n-over-r. -/
def valuedInZPowers (ζ : Rˣ) (N : ℕ) : Subgroup (DirichletCharacter R N) where
  carrier := {χ | ∀ u : (ZMod N)ˣ, MulChar.mulEquivToUnitHom χ u ∈ Subgroup.zpowers ζ}
  mul_mem' {χ ψ} hχ hψ := by
    simp only [Set.mem_ofPred_eq, map_mul, MonoidHom.mul_apply] at hχ hψ ⊢
    exact fun u => mul_mem (hχ u) (hψ u)
  one_mem' := by
    simp only [Set.mem_ofPred_eq, map_one, MonoidHom.one_apply]
    exact fun _ => one_mem _
  inv_mem' {χ} hχ := by
    simpa only [Set.mem_ofPred_eq, map_inv, MonoidHom.inv_apply, inv_mem_iff] using hχ

end DirichletCharacter

namespace ZMod

open scoped Classical in
/-- The least `g ∈ {2, …, q - 1}` whose class generates `(ℤ/qℤ)ˣ`, that is, is a primitive
`φ(q)`-th root of unity in `ZMod q`; `0` if there is none.

See more: stein-modular-forms-computational, §4.2, pp. 64-65, unnumbered.
Catalogue: nt-def-canonical-generators-g-i-of-z-nz. -/
noncomputable def minPrimitiveRoot (q : ℕ) : ℕ :=
  if h : ∃ g, 2 ≤ g ∧ g < q ∧ IsPrimitiveRoot (g : ZMod q) q.totient then Nat.find h else 0

/-- The Chinese-remainder lift to `ZMod N` of a residue `g` modulo a factor `q` of `N` with
`q` coprime to `N / q`: the class of Mathlib's `Nat.chineseRemainder`, `≡ g (mod q)` and
`≡ 1 (mod N / q)`; `0` if `q` and `N / q` are not coprime.

See more: stein-modular-forms-computational, §4.2, pp. 64-65, unnumbered.
Catalogue: nt-def-canonical-generators-g-i-of-z-nz. -/
def crtLift (N q g : ℕ) : ZMod N :=
  if h : q.Coprime (N / q) then ((Nat.chineseRemainder h g 1 : ℕ) : ZMod N) else 0

/-- The canonical generators of `(ℤ/Nℤ)ˣ`, in order of increasing prime `p ∣ N` with
`p ^ e ∥ N`. An odd `p` contributes the lift of the least generator of `(ℤ/p^eℤ)ˣ`. For `p = 2`
the contribution is the lift of `-1`, followed by the lift of `5` if `e ≥ 3`; when `e = 1` the
lift of `-1 = 1` generates the trivial factor `(ℤ/2ℤ)ˣ`, so `2 ∥ N` gives one generator, as in
the source. Each lift is `1` modulo the other prime-power factors.

See more: stein-modular-forms-computational, §4.2, pp. 64-65, unnumbered.
Catalogue: nt-def-canonical-generators-g-i-of-z-nz. -/
noncomputable def canonicalUnitGenerators (N : ℕ) : List (ZMod N) :=
  N.primeFactorsList.dedup.flatMap fun p =>
    let e := N.primeFactorsList.count p
    if p = 2 then
      crtLift N (2 ^ e) (2 ^ e - 1) :: (if 3 ≤ e then [crtLift N (2 ^ e) 5] else [])
    else [crtLift N (p ^ e) (minPrimitiveRoot (p ^ e))]

/-- Algorithm 4.4. Search `g = 2, 3, …, q - 1` for the first `g` such that
`g ^ (φ(q) / ℓ) ≠ 1` in `ZMod q` for every prime `ℓ ∣ φ(q)`, and output it (`0` if none).

See more: stein-modular-forms-computational, Algorithm 4.4, p. 65.
Catalogue: nt-con-algorithm-for-a-minimal-generator-of-z-p-rz. -/
def minGeneratorByPowering (q : ℕ) : ℕ :=
  ((List.range' 2 (q - 2)).find? fun g : ℕ =>
    decide (∀ ℓ ∈ q.totient.primeFactors, (g : ZMod q) ^ (q.totient / ℓ) ≠ 1)).getD 0

end ZMod

open scoped Classical in
/-- The discrete logarithm of `x` to the base `ζ`: the least `k` with `ζ ^ k = x`, read modulo
the order of `ζ`; `0` if `x` is not a power of `ζ`.

See more: stein-modular-forms-computational, Remark 4.7, p. 66.
Catalogue: nt-con-discrete-log-representation-of-a-dirichlet-character-s-gener. -/
noncomputable def Units.discreteLog {R : Type*} [Monoid R] (ζ : Rˣ) (x : R) :
    ZMod (orderOf ζ) :=
  if h : ∃ k : ℕ, (ζ : R) ^ k = x then (Nat.find h : ZMod (orderOf ζ)) else 0

namespace DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R]

/-- Representation (4.2.1): the list `[χ(g₀), …, χ(gₙ)]` of the values of `χ` at the canonical
generators of `(ℤ/Nℤ)ˣ`.

See more: stein-modular-forms-computational, §4.2, p. 66, equation (4.2.1).
Catalogue: nt-def-representing-a-dirichlet-character-by-its-values-on-the-cano. -/
noncomputable def generatorValues {N : ℕ} (χ : DirichletCharacter R N) : List R :=
  (ZMod.canonicalUnitGenerators N).map χ

/-- The discrete-log (exponent-vector) representation of `χ`: the list `[b₀, …, bₙ]` in
`ZMod m`, `m` the order of `ζ`, with `χ(gᵢ) = ζ ^ bᵢ` at the canonical generators `gᵢ`.

See more: stein-modular-forms-computational, Remark 4.7, p. 66.
See more: stein-modular-forms-computational, §4.7, p. 77, unnumbered.
Catalogue: nt-con-discrete-log-representation-of-a-dirichlet-character-s-gener.
Catalogue: nt-con-exponent-vector-representation-of-a-dirichlet-character. -/
noncomputable def generatorLogs (ζ : Rˣ) {N : ℕ} (χ : DirichletCharacter R N) :
    List (ZMod (orderOf ζ)) :=
  χ.generatorValues.map ζ.discreteLog

/-- The local-order vector of `χ`, an element of `∏ᵢ ℤ/dᵢℤ` indexed by the canonical generators.
At the canonical generator `gᵢ` of order `sᵢ`, with `n` the order of `ζ` and `dᵢ = gcd(sᵢ, n)`, the
entry is `bᵢ ∈ ℤ/dᵢℤ` with `χ(gᵢ) = ζ ^ (bᵢ · n / dᵢ)`.

See more: stein-modular-forms-computational, §4.7, p. 78, unnumbered.
Catalogue: nt-con-local-order-vector-representation-of-a-dirichlet-character. -/
noncomputable def localOrderVector (ζ : Rˣ) {N : ℕ} (χ : DirichletCharacter R N) :
    (i : Fin (ZMod.canonicalUnitGenerators N).length) →
      ZMod ((orderOf (ZMod.canonicalUnitGenerators N)[i]).gcd (orderOf ζ)) := fun i =>
  let g := (ZMod.canonicalUnitGenerators N)[i]
  ((ζ.discreteLog (χ g)).val / (orderOf ζ / (orderOf g).gcd (orderOf ζ)) : ℕ)

/-- Algorithm 4.11: evaluate at `a` the character with values `v` at the canonical generators
`gᵢ`. Output `0` if `gcd(a, N) > 1`. Otherwise write `a ≡ ∏ gᵢ ^ mᵢ (mod N)`, the discrete logs
being found by exhaustive search, and output `∏ vᵢ ^ mᵢ`.

See more: stein-modular-forms-computational, Algorithm 4.11, p. 68.
Catalogue: nt-con-algorithm-to-evaluate-a-dirichlet-character. -/
noncomputable def evalFromGeneratorValues (N : ℕ) (v : List R) (a : ℤ) : R :=
  let gens := ZMod.canonicalUnitGenerators N
  if Int.gcd a N ≠ 1 then 0 else
    let m := ((gens.map fun _ => List.range N).sections.find? fun m =>
      (List.zipWith (· ^ ·) gens m).prod = (a : ZMod N)).getD []
    (List.zipWith (· ^ ·) v m).prod

/-- Algorithm 4.14: the order of the character with values `v` at the canonical generators is
the least common multiple of the orders of the values `vᵢ`.

See more: stein-modular-forms-computational, Algorithm 4.14, p. 70.
Catalogue: nt-con-algorithm-to-compute-the-order-of-a-dirichlet-character. -/
noncomputable def orderFromGeneratorValues (v : List R) : ℕ :=
  (v.map orderOf).foldr Nat.lcm 1

/-- Algorithm 4.13: the table `[ε(0), …, ε(N - 1)]` of the character with values `v` at the
canonical generators `gᵢ`. Start from `N` zeros. For every exponent vector `(aᵢ)` with
`0 ≤ aᵢ < ord(gᵢ)`, write `∏ vᵢ ^ aᵢ` at position `∏ gᵢ ^ aᵢ mod N`. No discrete logs are taken.

See more: stein-modular-forms-computational, Algorithm 4.13, p. 70.
Catalogue: nt-con-algorithm-to-tabulate-all-values-of-a-dirichlet-character. -/
noncomputable def tabulateFromGeneratorValues (N : ℕ) (v : List R) : List R :=
  let gens := ZMod.canonicalUnitGenerators N
  (gens.map fun g => List.range (orderOf g)).sections.foldl
    (fun t m => t.set (List.zipWith (· ^ ·) gens m).prod.val (List.zipWith (· ^ ·) v m).prod)
    (List.replicate N 0)

end DirichletCharacter
