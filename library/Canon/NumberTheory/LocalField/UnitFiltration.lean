import Canon.RingTheory.AdicCompletion.AssociatedGraded
import Canon.AlgebraicGeometry.Group.FiniteFlat.Order
import Canon.NumberTheory.LocalField.Ramification
import Canon.NumberTheory.LocalField.Unramified
import Canon.NumberTheory.LocalField.RamificationFiltration
import Canon.NumberTheory.LocalField.DivisionAlgebra
import Canon.RingTheory.WittVector.StrictPRing
import Canon.NumberTheory.PAdicHodge.Sen.Operator
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Algebra.ContinuousMonoidHom

open ValuativeRel WithZero Polynomial
open scoped NNReal

noncomputable section

namespace MeasureTheory

variable (K : Type*) [Field K] [TopologicalSpace K] [IsTopologicalRing K] [LocallyCompactSpace K]

open Classical in
/-- The normalised absolute value of a local field `K`: `|a|` is the factor by which
multiplication by `a` scales a Haar measure of `(K, +)` (`μ(aS) = |a| μ(S)`, Mathlib's
`distribHaarChar`), and `|0| = 0`. It is the usual absolute value on `ℝ`, its square on `ℂ`, and
`(𝐍𝔭)^{-ord(a)}` on a nonarchimedean local field.
See more: Stein, Algebraic Number Theory, a Computational Approach (2012), §17.2; Sutherland, 18.785
Number theory I, lecture notes, Definition 13.17.
Catalogue: nt-def-normalized-absolute-value. -/
def normalizedAbs (a : K) : ℝ≥0 :=
  if h : a = 0 then 0 else distribHaarChar K (Units.mk0 a h)

end MeasureTheory

namespace IsNonarchimedeanLocalField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The filtration `⋯ ⊃ 𝔭^{-1} ⊃ 𝒪 ⊃ 𝔭 ⊃ 𝔭^2 ⊃ ⋯` of the nonarchimedean local field `K` by the
integral powers of its maximal ideal: `𝔭^n = {x | ord(x) ≥ n}`, the `𝒪`-submodule of `x` whose
valuation is at most the image of `exp (-n)` under the unique order isomorphism of the value group
with `ℤᵐ⁰` (so `𝔭^0 = 𝒪` and `𝔭^1 = 𝔭`). Each term is a compact open subgroup of `K`.
Original citation: Arthur, Ellwood, Kottwitz, Harmonic Analysis, the Trace Formula, and Shimura Varieties.
See more: *Harmonic Analysis, the Trace Formula, and Shimura Varieties* (Clay Math. Proc. 4), §3.2,
prose, p. 532.
Catalogue: nt-def-valuation-filtration-of-a-local-field. -/
def valuationFiltration (n : ℤ) : Submodule 𝒪[K] K where
  carrier := {x | valuation K x ≤ (valueGroupWithZeroIsoInt K).symm (exp (-n))}
  add_mem' {x y} hx hy := ((valuation K).map_add x y).trans (max_le hx hy)
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, zero_le]
  smul_mem' c x hx := by
    change valuation K ((c : K) * x) ≤ _
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((Valuation.mem_integer_iff _ _).mp c.2)).trans hx

/-- The higher unit groups of the nonarchimedean local field `K`, as subgroups of `Kˣ`:
`U^(n) = {u ∈ 𝒪ˣ | u ≡ 1 mod 𝔭^n}`, the image in `Kˣ` of the kernel of `𝒪ˣ → (𝒪/𝔭^n)ˣ`, which
is Canon's `IsLocalRing.higherUnitGroup 𝒪[K] n`. So `U^(0) = U = 𝒪ˣ` (`𝒪/𝔭^0` is the zero ring)
and `U^(n) = 1 + 𝔭^n` for `n ≥ 1`.
Original citation: Milne, Class Field Theory, §4.
See more: Sharifi, Algebraic Number Theory, Definition 9.1.1; Wikipedia, Local field.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.3, unnumbered standing
notation, p. 187.
See more: Milne, Arithmetic duality theorems, Examples (§1, unnumbered), p. 245.
Catalogue: nt-def-principal-units-higher-unit-groups. -/
def unitFiltration (n : ℕ) : Subgroup Kˣ :=
  (IsLocalRing.higherUnitGroup 𝒪[K] n).map (Units.map 𝒪[K].subtype.toMonoidHom)

/-- The conductor exponent (Jacquet–Langlands: the order) `m(ω)` of a quasi-character
`ω : Kˣ → ℂˣ` (a continuous homomorphism): the least `n ≥ 0` such that `ω` is trivial on the
higher unit group `U^(n)`, so that `𝔭^{m(ω)}` is the conductor of `ω`; `m(ω) = 0` exactly when
`ω` is unramified (trivial on `𝒪ˣ`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §12, unnumbered (prose preceding
Lemma 12.5), p. 210.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §2, unnumbered, prose, p. 35.
Catalogue: nt-def-conductor-exponent-of-a-local-quasi-character,
nt-def-conductor-exponent-of-a-character. -/
def conductorExponent (ω : ContinuousMonoidHom Kˣ ℂˣ) : ℕ :=
  sInf {n | unitFiltration K n ≤ ω.toMonoidHom.ker}

end IsNonarchimedeanLocalField

namespace IsLocalRing

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  [Finite (ResidueField R)]

/-- The Teichmüller representative map `k → R` of a complete local ring `R` (e.g. the ring of
integers of a field complete for a discrete absolute value) with finite residue field `k` of `q`
elements: the unique multiplicative section of the reduction `R → k`; its image is the set `S` of
the `q` roots of `X^q - X`. It is `IsAdicComplete.teichmuller` at `p = char k`.
Original citation: Milne, Algebraic Number Theory, Remark 7.36.
See more: Anschütz, Lecture notes on Lubin-Tate spaces, Exercise 1.11.
Catalogue: nt-con-teichmuller-representative. -/
def teichmullerRep : ResidueField R →*₀ R :=
  haveI : Fact (ringChar (ResidueField R)).Prime :=
    ⟨CharP.char_is_prime (ResidueField R) (ringChar (ResidueField R))⟩
  haveI : CharP (R ⧸ maximalIdeal R) (ringChar (ResidueField R)) := ringChar.charP (ResidueField R)
  haveI : PerfectRing (R ⧸ maximalIdeal R) (ringChar (ResidueField R)) :=
    inferInstanceAs (PerfectRing (ResidueField R) (ringChar (ResidueField R)))
  IsAdicComplete.teichmuller (ringChar (ResidueField R)) (maximalIdeal R)

end IsLocalRing

/-- A commutative ring `A` (an order in a number field) is tame at the positive integer `q` if for
every prime `𝔭` of `A` containing `q`, with residue characteristic `p`, there are an unramified
extension `R` of `ℤ_p` (a domain, finite free and unramified over `ℤ_p`), an integer `e > 0` prime
to `p` and a unit `u ∈ Rˣ` with `lim_m A/𝔭^m ≅ R[X]/(X^e - uq)`. A ring isomorphism is asked; it
is automatically `ℤ_p`-linear, both sides being `p`-adically complete.
See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), pp. 229–230,
unnumbered.
Catalogue: nt-def-tame-ramification. -/
def IsTameAt (A : Type*) [CommRing A] (q : ℕ) : Prop :=
  0 < q ∧ ∀ (p : ℕ) [Fact p.Prime] (P : Ideal A), P.IsPrime → (q : A) ∈ P → (p : A) ∈ P →
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℤ_[p] R)
      (_ : Module.Free ℤ_[p] R) (_ : Module.Finite ℤ_[p] R)
      (_ : Algebra.FormallyUnramified ℤ_[p] R) (e : ℕ) (u : Rˣ), 0 < e ∧ ¬ p ∣ e ∧
      Nonempty (AdicCompletion P A ≃+* R[X] ⧸ Ideal.span {X ^ e - C ((u : R) * q)})

/-- The extension `S/R` (for number fields `L/K`: `R = 𝒪_K`, `S = 𝒪_L`) is unramified if no
nonzero prime of `R` ramifies in `S`: every nonzero prime `𝔓` of `S` has ramification index `1`
over `R`. Only finite primes are asked about (the archimedean places are not).
See more: Sharifi, Algebraic Number Theory, Definition 6.2.23.
Catalogue: nt-def-unramified-extension-3. -/
def Algebra.IsUnramifiedAtNonzeroPrimes (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] :
    Prop :=
  ∀ P : Ideal S, P.IsPrime → P ≠ ⊥ → P.ramificationIdx R = 1

/-- The Newton polygon of `f = a_0 X^n + a_1 X^{n-1} + ⋯ + a_n` for the additive valuation `ord`:
the lower boundary of the convex hull of the points `P_i = (i, ord a_i)` (those with `a_i ≠ 0`),
as a subset of `ℝ²`. Indexing follows Milne: `a_i` is the coefficient of `X^{n-i}`, so a segment
of slope `s` and horizontal length `m` accounts for `m` roots of valuation `s`.
See more: Sharifi, Algebraic Number Theory, Definition 5.4.10.
Catalogue: nt-con-newton-polygon. -/
def Polynomial.newtonPolygon {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (f : K[X]) :
    Set (ℝ × ℝ) :=
  let H := convexHull ℝ {P : ℝ × ℝ | ∃ i ≤ f.natDegree, ∃ m : ℤ,
    v (f.coeff (f.natDegree - i)) = m ∧ P = ((i : ℝ), (m : ℝ))}
  {P | P ∈ H ∧ ∀ Q ∈ H, Q.1 = P.1 → P.2 ≤ Q.2}

/-- The residue map `res : K → k`, `res (∑ a_i t^i) = a_{-1}`, of a field `K` identified with
the Laurent series field `k((t))` by `φ` (in the source's setting `K` has a valuation ring of
characteristic `p` with residue field `k`, and `φ` is the isomorphism determined by the
uniformiser `t = φ⁻¹(X)`).
See more: Milne, Arithmetic duality theorems, p. 224, prose.
Catalogue: nt-def-residue-map. -/
def LaurentSeries.residueMap {K k : Type*} [Field K] [Field k] (φ : K ≃+* LaurentSeries k) :
    K →+ k :=
  (HahnSeries.coeff.addMonoidHom (-1 : ℤ)).comp φ.toAddMonoidHom
