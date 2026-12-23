import Canon.NumberTheory.GlobalField.Place
import Canon.NumberTheory.ClassFieldTheory.HilbertClassField
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Instances.ZMod

noncomputable section

namespace AbsoluteValue

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Place lying over a place**, `w ∣ v`: for an extension `L / K`, the place `w` of `L` lies
over the place `v` of `K` if some absolute value of the class `w` restricts on `K` to an absolute
value of the class `v`.
Original citation: Poonen (2017), Rational points on varieties, p. 26.
See more: Sutherland, 18.785 Number theory I, Lecture 13 (Fall 2025), Definition 13.4.
Catalogue: nt-not-place-lying-over-a-place. -/
def Place.LiesOver (w : Place L) (v : Place K) : Prop :=
  ∃ (a : AbsoluteValue L ℝ) (ha : a.IsNontrivial)
    (hb : (a.comp (algebraMap K L).injective).IsNontrivial),
    Place.mk a ha = w ∧ Place.mk _ hb = v

variable (K) in
/-- `S_∞`: the set of archimedean places of `K` (for a number field, the infinite places).
See more: arthur-intro-trace-formula, p. 89, prose, opening of §16.
Catalogue: nt-not-archimedean-places-s-and-residue-field-order-qv-for-a-number. -/
def archimedeanPlaces : Set (Place K) := {w | w.IsArchimedean}

/-- Residual characteristic `p` of a (non-archimedean) place `v`: `|n|_v < 1 ↔ p ∣ n` for all
`n : ℕ`, i.e. `p` generates the kernel of `ℤ → 𝒪_v / 𝔪_v`. Tested on a chosen representative;
the property is constant on the class.
See more: arthur-intro-trace-formula, §23, unnumbered, p. 146.
See more: clay-harmonic-analysis-trace-formula, §23, p. 146, unnumbered.
Catalogue: nt-def-closure-property-of-a-finite-set-of-valuations. -/
def Place.HasResidueChar (v : Place K) (p : ℕ) : Prop :=
  ∀ n : ℕ, (Quotient.out (s := placeSetoid K) v).1 (n : K) < 1 ↔ p ∣ n

/-- **Closure property** of a finite set `S` of places of `K`: `S` contains an archimedean place,
or all places of `S` are non-archimedean with a common residual characteristic.
See more: arthur-intro-trace-formula, §23, unnumbered, p. 146.
See more: clay-harmonic-analysis-trace-formula, §23, p. 146, unnumbered.
Catalogue: nt-def-closure-property-of-a-finite-set-of-valuations. -/
def Place.HasClosureProperty (S : Finset (Place K)) : Prop :=
  (∃ v ∈ S, v.IsArchimedean) ∨ ∃ p : ℕ, ∀ v ∈ S, v.IsNonarchimedean ∧ v.HasResidueChar p

end AbsoluteValue

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- `q_v`: the cardinality of the residue field of the completion `K_v` at the finite place `v`
(`Nat.card`, hence `0` if the residue field is infinite; for a number field it is finite).
See more: arthur-intro-trace-formula, p. 89, prose, opening of §16.
Catalogue: nt-not-archimedean-places-s-and-residue-field-order-qv-for-a-number. -/
def residueFieldCard : ℕ :=
  Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField

universe u w

variable (K : Type u) (L : Type w) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

/-- **Hilbert class field**: `L` is a maximal abelian unramified extension of `K` — `L / K` is
abelian, unramified at every prime of `K` including the real ones (every real embedding of `K`
extends only to real embeddings of `L`), and every such extension `M / K` embeds in `L` over `K`.
Original citation: Milne, Algebraic Number Theory (course notes), Remark 4.11.
See more: Sharifi, Algebraic Number Theory, Definition 12.4.1; Sutherland, 18.785 Number theory I,
Definition 22.30.
Original citation: Milne (2020), Class Field Theory, p. 4.
See more: Sharifi, Algebraic Number Theory, Definition 12.4.1; Sutherland, 18.785 Number theory I,
Definition 22.30.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 11.
See more: Sutherland, 18.785 Number Theory I (Fall 2021), Lecture 22, Definition 22.30; Sharifi,
Algebraic Number Theory, Definition 12.4.1.
Catalogue: nt-def-hilbert-class-field. -/
def IsHilbertClassField : Prop :=
  IsUnramifiedEverywhere K L ∧ IsAbelianGalois K L ∧
    ∀ (M : Type w) [Field M] [NumberField M] [Algebra K M],
      IsUnramifiedEverywhere K M → IsAbelianGalois K M → Nonempty (M →ₐ[K] L)

end NumberField

/-- **Prime-to-`p` profinite integers** `Ẑ^p = lim ℤ/nℤ` over `n ≥ 1` prime to `p`: the subring
of `∏_{(n, p) = 1} ℤ/nℤ` of the families `(x_n)` with `x_n ↦ x_d` under `ℤ/nℤ → ℤ/dℤ` whenever
`d ∣ n`. With the subspace topology of the product of the discrete `ℤ/nℤ` it is the prime-to-`p`
completion of `ℤ`. (`Ẑ` itself is `profiniteIntegers`, in
`Canon.NumberTheory.ClassFieldTheory.SplitPrime`.)
See more: fargues-scholze-geometrization, §VII.1, unnumbered (notation).
Catalogue: nt-not-profinite-completion-of-the-integers. -/
def profiniteIntegersPrimeTo (p : ℕ) : Subring (∀ n : {n : ℕ+ // Nat.Coprime n p}, ZMod n) where
  carrier := {x | ∀ (d n : {n : ℕ+ // Nat.Coprime n p}) (h : ((d : ℕ+) : ℕ) ∣ n),
    ZMod.castHom h (ZMod d) (x n) = x d}
  mul_mem' {a b} ha hb d n h := by simp only [Pi.mul_apply, map_mul, ha d n h, hb d n h]
  one_mem' d n h := map_one _
  add_mem' {a b} ha hb d n h := by simp only [Pi.add_apply, map_add, ha d n h, hb d n h]
  zero_mem' d n h := map_zero _
  neg_mem' {a} ha d n h := by simp only [Pi.neg_apply, map_neg, ha d n h]
