/-
Decomposition data for the positivity of the canonical basis of `f`.
-/
import Canon.Lemmas.QuantumGroup.LusztigForm
import Canon.QuantumGroup.LusztigFreeComul
import Canon.QuantumGroup.IntegralForm
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Decomposition data

The input of the last step of the positivity theorem:
a set `P` of indecomposable summands, the multiplicities of `P` in the objects attached to the
words, the graded dimensions of the homomorphisms between the summands, and the decompositions of
their juxtapositions and restrictions.  No category occurs here, only these numbers and the
identities between them.

* `QuantumGroup.PositivityRoute.natLaurent`: the semiring `ℕ[q, q⁻¹]` inside `ℚ(q)`.
* `QuantumGroup.PositivityRoute.bilinExtend`: the bilinear extension of a function of two indices.
* `QuantumGroup.PositivityRoute.splits`: the terms of the comultiplication of a word.
* `QuantumGroup.PositivityRoute.SummandData`: the part of the input that concerns one weight
  at a time and juxtaposition.
* `QuantumGroup.PositivityRoute.DecompositionData`: the input, with the restrictions.
-/

namespace QuantumGroup

namespace PositivityRoute

universe v u

open scoped RatFunc

/-- The semiring `ℕ[q, q⁻¹]`, inside `ℚ(q)`. -/
noncomputable abbrev natLaurent : Subsemiring (RatFunc ℚ) :=
  Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}

/-- The extension to finitely supported functions, bilinear over `ℚ(q)`, of a function of two
indices. -/
noncomputable def bilinExtend {P Q M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    (f : P → Q → M) :
    (P →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] (Q →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] M :=
  Finsupp.linearCombination (RatFunc ℚ) fun a => Finsupp.linearCombination (RatFunc ℚ) (f a)

variable {I : Type u} (C : CartanDatum I)

/-- The terms of the comultiplication of a word: the pairs of complementary subwords, each with
the power of `q` by which it occurs. -/
def splits : List I → List ((List I × List I) × ℤ)
  | [] => [(([], []), 0)]
  | i :: w =>
    (splits w).map (fun s => ((i :: s.1.1, s.1.2), s.2)) ++
      (splits w).map (fun s => ((s.1.1, i :: s.1.2), s.2 - (s.1.1.map (C.pairing i)).sum))

theorem splits_nil : splits C [] = [(([], []), 0)] := rfl

theorem splits_cons (i : I) (w : List I) : splits C (i :: w) =
    (splits C w).map (fun s => ((i :: s.1.1, s.1.2), s.2)) ++
      (splits C w).map (fun s => ((s.1.1, i :: s.1.2), s.2 - (s.1.1.map (C.pairing i)).sum)) :=
  rfl

/-- The numerical data of a decomposition of the objects attached to the words into
indecomposable ones indexed by `P`, symmetric under `q ↦ q⁻¹`, with homomorphisms in degrees
`≥ 0` that are diagonal in degree `0`, and of the decompositions of their juxtapositions. -/
structure SummandData (P : Type v) where
  /-- The graded multiplicities in the object of a word. -/
  mult : List I → P →₀ RatFunc ℚ
  /-- The graded dimensions of the homomorphisms. -/
  pairing : P → P → PowerSeries ℚ
  /-- The decomposition of a juxtaposition. -/
  product : P → P → P →₀ RatFunc ℚ
  /-- The multiplicities lie in `ℕ[q, q⁻¹]`. -/
  mult_mem : ∀ w a, mult w a ∈ natLaurent
  /-- The multiplicities are symmetric under `q ↦ q⁻¹`. -/
  bar_mult : ∀ w a, ratFuncBar (mult w a) = mult w a
  /-- Every summand occurs in the object of some word. -/
  exists_mult_ne_zero : ∀ a, ∃ w, mult w a ≠ 0
  /-- The endomorphisms of degree `0` of a summand have dimension at least `1`. -/
  one_le_constantCoeff : ∀ a, 1 ≤ PowerSeries.constantCoeff (pairing a a)
  /-- Different summands have no homomorphisms of degree `0`. -/
  constantCoeff_eq_zero : ∀ a b, a ≠ b → PowerSeries.constantCoeff (pairing a b) = 0
  /-- The homomorphisms between the objects of two words are counted by Lusztig's form. -/
  pairing_mult : ∀ w w',
    bilinExtend (fun a b => HahnSeries.ofPowerSeries ℤ ℚ (pairing a b)) (mult w) (mult w') =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w'))
  /-- The decompositions of juxtapositions are positive. -/
  product_mem : ∀ a b c, product a b c ∈ natLaurent
  /-- Juxtaposition of the objects of two words gives the object of their concatenation. -/
  mult_append : ∀ w w', mult (w ++ w') = bilinExtend product (mult w) (mult w')
  /-- The object of a word with one letter is `[n]!` copies of an object, that of the divided
  power. -/
  exists_mult_replicate : ∀ i n, ∃ v : P →₀ RatFunc ℚ, (∀ a, v a ∈ natLaurent) ∧
    mult (List.replicate n i) =
      qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) n • v

/-- Summand data with the decompositions of the restrictions of the summands. -/
structure DecompositionData (P : Type v) extends SummandData C P where
  /-- The decomposition of a restriction. -/
  restriction : P → P × P →₀ RatFunc ℚ
  /-- The decompositions of restrictions are positive. -/
  restriction_mem : ∀ a p, restriction a p ∈ natLaurent
  /-- Restriction of the object of a word gives the objects of its pairs of subwords. -/
  restriction_mult : ∀ w, Finsupp.linearCombination (RatFunc ℚ) restriction (mult w) =
    ((splits C w).map fun s => (RatFunc.X : RatFunc ℚ) ^ s.2 •
      bilinExtend (fun a b => Finsupp.single (a, b) (1 : RatFunc ℚ))
        (mult s.1.1) (mult s.1.2)).sum

end PositivityRoute

end QuantumGroup
