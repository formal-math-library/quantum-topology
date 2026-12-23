import Canon.NumberTheory.EllipticCurve.Weierstrass.Elementary
import Canon.NumberTheory.EllipticCurve.Conductor
import Canon.NumberTheory.NumberField.SUnits.Basic
import Mathlib.Computability.RE
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.DedekindDomain.SInteger

noncomputable section

open IsDedekindDomain NumberField MvPolynomial
open scoped RealInnerProductSpace

namespace Projectivization

/-- The zero locus in `ℙ(K^ι)` of a set `F` of polynomials: the points `P` such that every `f ∈ F`
vanishes at every representative of `P`; for `K = ℚ` it is `X(ℚ)`, `X ⊆ ℙⁿ_ℚ` cut out by `F`.
Original citation: Poonen (2017), Rational points on varieties, §2.6.4.3.
See more: Gathmann, Plane Algebraic Curves, Definition 3.8.
Catalogue: nt-not-counting-function-n-x-b. -/
def zeroLocus {K ι : Type*} [Field K] (F : Set (MvPolynomial ι K)) :
    Set (Projectivization K (ι → K)) :=
  {P | ∀ f ∈ F, ∀ (v : ι → K) (hv : v ≠ 0), mk K v hv = P → eval v f = 0}

/-- The counting function `N_X(B) = #{x ∈ X(ℚ) : H(x) ≤ B}` of the subscheme `X ⊆ ℙⁿ_ℚ` cut out
by `F`, for the naive height `H` (Mathlib's `mulHeight` over `ℚ`).
Original citation: Poonen (2017), Rational points on varieties, §2.6.4.3.
See more: Browning, An overview of Manin's conjecture for del Pezzo surfaces, arXiv:math/0511041, §1,
equation (1.1).
Catalogue: nt-not-counting-function-n-x-b. -/
def countingFunction {n : ℕ} (F : Set (MvPolynomial (Fin (n + 1)) ℚ)) (B : ℝ) : ℕ :=
  Nat.card {P | P ∈ zeroLocus F ∧ mulHeight P ≤ B}

end Projectivization

namespace MvPolynomial

/-- Hilbert's tenth problem over a field `k`, as a decision problem: its instances are the
polynomials `f ∈ k[x₁, …, xₙ]` (any `n`), and `f` is a YES instance iff `f(a) = 0` for some
`a ∈ kⁿ`. A standard treatment takes `k` a global field.
Original citation: Poonen (2017), Rational points on varieties, §2.6.4.1.
See more: Poonen, Hilbert's tenth problem over rings of number-theoretic interest, Definition 9.1 (2).
Catalogue: nt-def-hilbert-s-tenth-problem. -/
def hilbertTenthProblem (k : Type*) [Field k] : Set (Σ n : ℕ, MvPolynomial (Fin n) k) :=
  {f | ∃ a : Fin f.1 → k, eval a f.2 = 0}

/-- A computable presentation of a field `k` (Rabin): a surjective coding `ℕ → k` under which
addition and multiplication are computable and equality is decidable (negation and inversion are
then computable by search).
Original citation: Poonen (2017), Rational points on varieties, §2.6.4.1.
See more: Poonen, Hilbert's tenth problem over rings of number-theoretic interest, Definition 9.1 (2).
Catalogue: nt-def-hilbert-s-tenth-problem. -/
structure ComputableFieldPresentation (k : Type*) [Field k] where
  /-- The element of `k` with code `c`. -/
  decode : ℕ → k
  surjective : Function.Surjective decode
  /-- Addition on codes. -/
  add : ℕ → ℕ → ℕ
  /-- Multiplication on codes. -/
  mul : ℕ → ℕ → ℕ
  computable_add : Computable₂ add
  computable_mul : Computable₂ mul
  decode_add : ∀ a b, decode (add a b) = decode a + decode b
  decode_mul : ∀ a b, decode (mul a b) = decode a * decode b
  computable_eq : ComputablePred fun c : ℕ × ℕ => decode c.1 = decode c.2

variable {k : Type*} [Field k]

/-- The polynomial in `n` variables coded by a list of monomials `(e, c)`: the sum of the terms
`decode c · ∏ᵢ Xᵢ^{eᵢ}` (missing exponents are `0`).
Original citation: Poonen (2017), Rational points on varieties, §2.6.4.1.
See more: Poonen, Hilbert's tenth problem over rings of number-theoretic interest, Definition 9.1 (2).
Catalogue: nt-def-hilbert-s-tenth-problem. -/
def ComputableFieldPresentation.decodePoly (P : ComputableFieldPresentation k) (n : ℕ)
    (c : List (List ℕ × ℕ)) : MvPolynomial (Fin n) k :=
  (c.map fun t => C (P.decode t.2) * ∏ i : Fin n, X i ^ t.1.getD i 0).sum

/-- Hilbert's tenth problem over `k` has a positive answer for the presentation `P`: there is an
algorithm deciding, from a code of `f ∈ k[x₁, …, xₙ]`, whether `f` has a zero in `kⁿ`.
Original citation: Poonen (2017), Rational points on varieties, §2.6.4.1.
See more: Poonen, Hilbert's tenth problem over rings of number-theoretic interest, Definition 9.1 (2).
Catalogue: nt-def-hilbert-s-tenth-problem. -/
def HilbertTenthDecidable (P : ComputableFieldPresentation k) : Prop :=
  ComputablePred fun c : ℕ × List (List ℕ × ℕ) =>
    (⟨c.1, P.decodePoly c.1 c.2⟩ : Σ n : ℕ, MvPolynomial (Fin n) k) ∈ hilbertTenthProblem k

end MvPolynomial

namespace WeierstrassCurve

variable {K : Type*} [Field K] [NumberField K]

/-- `W` has good reduction outside the set `S` of finite primes of `K`: at every `v ∉ S` the
minimal model of `W` over `K_v` has good reduction.
See more: stein-modular-forms-computational, §10.7.1.
Catalogue: nt-con-strategy-for-finding-all-elliptic-curves-with-good-reduction. -/
def HasGoodReductionOutside (S : Set (HeightOneSpectrum (𝓞 K))) (W : WeierstrassCurve K) :
    Prop :=
  ∀ v ∉ S, (W.minimalAt v).HasGoodReduction (v.adicCompletionIntegers K)

/-- The `S`-integral affine points of `W`: solutions `(x, y)` of its equation with `x, y` in the
ring of `S`-integers of `K`.
See more: stein-modular-forms-computational, §10.7.1.
Catalogue: nt-con-strategy-for-finding-all-elliptic-curves-with-good-reduction. -/
def sIntegralPoints (S : Set (HeightOneSpectrum (𝓞 K))) (W : WeierstrassCurve K) :
    Set (K × K) :=
  {P | W.toAffine.Equation P.1 P.2 ∧ P.1 ∈ S.integer K ∧ P.2 ∈ S.integer K}

/-- The Mordell curve `y² = x³ + k` (step (2) of the strategy).
See more: stein-modular-forms-computational, §10.7.1.
Catalogue: nt-con-strategy-for-finding-all-elliptic-curves-with-good-reduction. -/
abbrev mordellCurve {R : Type*} [CommRing R] (k : R) : WeierstrassCurve R :=
  short 0 k

/-- The parameter `w = j²(j − 1728)³` of an elliptic curve `W`; for good reduction outside `S`
and `j ≠ 0, 1728` its class lies in `K(S, 6)` (step (1) of the strategy, `m = 6`).
See more: stein-modular-forms-computational, §10.7.1.
Catalogue: nt-con-strategy-for-finding-all-elliptic-curves-with-good-reduction. -/
def sixthPowerParameter (W : WeierstrassCurve K) [W.IsElliptic] : K :=
  W.j ^ 2 * (W.j - 1728) ^ 3

/-- The point `(j(j − 1728), j(j − 1728)²)` of `y² = x³ − 1728 w`, `w = j²(j − 1728)³`, attached
to `W`: `S`-integral when `W` has good reduction outside `S`, and `j = x³ / w` recovers `j(W)`.
See more: stein-modular-forms-computational, §10.7.1.
Catalogue: nt-con-strategy-for-finding-all-elliptic-curves-with-good-reduction. -/
def sixthPowerPoint (W : WeierstrassCurve K) [W.IsElliptic] : K × K :=
  (W.j * (W.j - 1728), W.j * (W.j - 1728) ^ 2)

end WeierstrassCurve

section LinearSymmetricSpace

/-- A self-adjoint homogeneous cone in a Euclidean (finite-dimensional real inner product) space
`V`: a nonempty open convex cone `C` equal to its dual (`C̄ = {y | ∀ x ∈ C, 0 ≤ ⟪x, y⟫}`) on which
`Aut(C)` acts transitively; e.g. the positive definite forms in `Symₙ(ℝ)`.
See more: stein-modular-forms-computational, §A.6.4, unnumbered, cited from [Ash84].
Catalogue: nt-def-linear-symmetric-space. -/
structure SelfAdjointHomogeneousCone (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] where
  /-- The underlying set of the cone. -/
  carrier : Set V
  isOpen : IsOpen carrier
  nonempty : carrier.Nonempty
  convex : Convex ℝ carrier
  smul_mem : ∀ t : ℝ, 0 < t → ∀ x ∈ carrier, t • x ∈ carrier
  selfDual : {y | ∀ x ∈ carrier, 0 ≤ ⟪x, y⟫} = closure carrier
  homogeneous : ∀ x ∈ carrier, ∀ y ∈ carrier, ∃ g : V ≃L[ℝ] V, g '' carrier = carrier ∧ g x = y

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Positive proportionality `x ∼ t • x` (`t > 0`) on a self-adjoint homogeneous cone.
See more: stein-modular-forms-computational, §A.6.4, unnumbered, cited from [Ash84].
Catalogue: nt-def-linear-symmetric-space. -/
def SelfAdjointHomogeneousCone.raySetoid (C : SelfAdjointHomogeneousCone V) :
    Setoid C.carrier where
  r x y := ∃ t : ℝ, 0 < t ∧ t • (x : V) = y
  iseqv := ⟨fun _ => ⟨1, one_pos, one_smul _ _⟩,
    fun ⟨t, ht, h⟩ => ⟨t⁻¹, inv_pos.2 ht, by rw [← h, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]⟩,
    fun ⟨t, ht, h⟩ ⟨s, hs, h'⟩ => ⟨s * t, mul_pos hs ht, by rw [← h', ← h, smul_smul]⟩⟩

/-- The linear symmetric space `C / ℝ_{>0}` of a self-adjoint homogeneous cone `C`, with the
quotient topology (for `C` the positive definite forms, `SLₙ(ℝ)/SO(n)`).
See more: stein-modular-forms-computational, §A.6.4, unnumbered, cited from [Ash84].
Catalogue: nt-def-linear-symmetric-space. -/
def LinearSymmetricSpace (C : SelfAdjointHomogeneousCone V) : Type _ :=
  Quotient C.raySetoid

/-- The quotient topology on `C / ℝ_{>0}`.
See more: stein-modular-forms-computational, §A.6.4, unnumbered, cited from [Ash84].
Catalogue: nt-def-linear-symmetric-space. -/
instance (C : SelfAdjointHomogeneousCone V) : TopologicalSpace (LinearSymmetricSpace C) :=
  inferInstanceAs (TopologicalSpace (Quotient C.raySetoid))

end LinearSymmetricSpace
