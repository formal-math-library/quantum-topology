import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

noncomputable section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- A *place* of `K`: an absolute value on `K` that is an infinite or a finite place, recorded
by its canonical representative, `x ↦ |φ x|` for a complex embedding `φ` (archimedean) or
`x ↦ 𝔑𝔭^{-v_𝔭(x)}` for a nonzero prime `𝔭` of `𝓞 K` (non-archimedean).
See more: lenstra-algorithms-ant-bams, §5, prose, p. 234.
Original citation: Milne (2020), Class Field Theory, p. 4.
See more: Sharifi, Algebraic Number Theory, Definitions 5.2.27–5.2.29; Definition 2.6.20; Sutherland,
18.785 Number theory I, Lecture 13 (Fall 2025), Definition 13.1.
Original citation: Milne (2020), Class Field Theory, Chapter V.
See more: Sharifi, Algebraic Number Theory, Definitions 5.2.27–5.2.29; Definition 2.6.20; Sutherland,
18.785 Number theory I, Lecture 13 (Fall 2025), Definition 13.1.
Original citation: Milne, Algebraic Number Theory (course notes), §7.
See more: Lenstra, Algorithms in algebraic number theory, arXiv:math/9204234, §5, notation;
Sutherland, 18.785 Number theory I, Lecture 13 (Fall 2025); Sutherland, 18.785 Number theory I,
lecture notes.
See more: frenkel-lectures-langlands-cft, p. 12, prose.
Catalogue: nt-def-place-of-a-number-field. -/
def Place : Type _ := {w : AbsoluteValue K ℝ // IsInfinitePlace w ∨ IsFinitePlace w}

namespace Place

/-- The set `S∞` of archimedean places of `K`.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 234.
Original citation: Milne (2020), Class Field Theory, p. 4.
See more: Sharifi, Algebraic Number Theory, Definitions 5.2.27–5.2.29; Definition 2.6.20; Sutherland,
18.785 Number theory I, Lecture 13 (Fall 2025), Definition 13.1.
Original citation: Milne (2020), Class Field Theory, Chapter V.
See more: Sharifi, Algebraic Number Theory, Definitions 5.2.27–5.2.29; Definition 2.6.20; Sutherland,
18.785 Number theory I, Lecture 13 (Fall 2025), Definition 13.1.
Original citation: Milne, Algebraic Number Theory (course notes), §7.
See more: Lenstra, Algorithms in algebraic number theory, arXiv:math/9204234, §5, notation;
Sutherland, 18.785 Number theory I, Lecture 13 (Fall 2025); Sutherland, 18.785 Number theory I,
lecture notes.
See more: frenkel-lectures-langlands-cft, p. 12, prose.
Catalogue: nt-def-place-of-a-number-field. -/
def archimedean : Set (Place K) := {p | IsInfinitePlace p.1}

variable {K}

/-- The norm `𝔑p` of a non-archimedean place `p`: the cardinality of its residue class field
`𝓞 K ⧸ 𝔭`, where `𝔭` is the prime of `𝓞 K` at `p`.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 234.
Original citation: Milne (2020), Class Field Theory, p. 4.
See more: Sharifi, Algebraic Number Theory, Definitions 5.2.27–5.2.29; Definition 2.6.20; Sutherland,
18.785 Number theory I, Lecture 13 (Fall 2025), Definition 13.1.
Original citation: Milne (2020), Class Field Theory, Chapter V.
See more: Sharifi, Algebraic Number Theory, Definitions 5.2.27–5.2.29; Definition 2.6.20; Sutherland,
18.785 Number theory I, Lecture 13 (Fall 2025), Definition 13.1.
Original citation: Milne, Algebraic Number Theory (course notes), §7.
See more: Lenstra, Algorithms in algebraic number theory, arXiv:math/9204234, §5, notation;
Sutherland, 18.785 Number theory I, Lecture 13 (Fall 2025); Sutherland, 18.785 Number theory I,
lecture notes.
See more: frenkel-lectures-langlands-cft, p. 12, prose.
Catalogue: nt-def-place-of-a-number-field. -/
def absNorm (p : Place K) (hp : IsFinitePlace p.1) : ℕ :=
  Nat.card (𝓞 K ⧸ (FinitePlace.maximalIdeal ⟨p.1, hp⟩).asIdeal)

open scoped Classical in
/-- The normalised absolute value `|·|_p` at a place `p`: the member of the class `p` with
`|2|_p = 2` at a real place, `|2|_p = 4` at a complex place (the square of the modulus), and
`|x|_p = 𝔑p^{-v(x)}` at a non-archimedean place. Multiplicative, but not an absolute value at a
complex place.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 234.
Catalogue: nt-def-normalized-absolute-value-product-formula-normalization. -/
def normalizedAbs (p : Place K) : K →*₀ ℝ where
  toFun x := p.1 x ^
    (if h : IsInfinitePlace p.1 then InfinitePlace.mult (⟨p.1, h⟩ : InfinitePlace K) else 1)
  map_zero' := by
    rw [map_zero]
    split_ifs
    · exact zero_pow InfinitePlace.mult_ne_zero
    · exact pow_one 0
  map_one' := by rw [map_one, one_pow]
  map_mul' x y := by rw [map_mul, mul_pow]

/-- The group `K_S` of `S`-units: the `x ∈ K^×` with `|x|_p = 1` for every place `p ∉ S`. For
`S∞ ⊆ S` (the sources' standing assumption) `K_{S∞} = 𝓞_K^×`.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 234.
Original citation: Milne, Algebraic Number Theory (course notes), p. 90.
See more: Lenstra, Algorithms in algebraic number theory, arXiv:math/9204234, §5, notation;
Sutherland, 18.785 Number theory I, Lecture 13 (Fall 2025); Sutherland, 18.785 Number theory I,
lecture notes.
Original citation: Milne (2020), Class Field Theory, §6.
See more: Sharifi, Algebraic Number Theory, Definition 13.7.2, Remark 13.7.3.
Original citation: Milne (2020), Class Field Theory, p. 207.
See more: Sharifi, Algebraic Number Theory, Definition 13.7.2, Remark 13.7.3.
Catalogue: nt-def-group-of-s-units. -/
def sUnits (S : Set (Place K)) : Subgroup Kˣ where
  carrier := {x | ∀ p ∉ S, p.normalizedAbs (x : K) = 1}
  mul_mem' {x y} hx hy p hp := by rw [Units.val_mul, map_mul, hx p hp, hy p hp, one_mul]
  one_mem' p _ := by rw [Units.val_one, map_one]
  inv_mem' {x} hx p hp := by rw [Units.val_inv_eq_inv_val, map_inv₀, hx p hp, inv_one]

/-- The group `I_S` of fractional `𝓞 K`-ideals attached to the set of places `S`: the
subgroup of the invertible fractional ideals generated by the primes `𝔭` whose place is in `S`.
See more: lenstra-algorithms-ant-bams, §6, prose, p. 237.
Catalogue: nt-def-the-group-i-s-of-fractional-ideals-generated-by-finite-prime. -/
def sFractionalIdeals (S : Set (Place K)) : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Subgroup.closure {I | ∃ v : HeightOneSpectrum (𝓞 K),
    (∃ p ∈ S, p.1 = (FinitePlace.mk v).1) ∧ (I : FractionalIdeal (𝓞 K)⁰ K) = v.asIdeal}

open scoped Classical in
/-- Unfolding `|x|_p`: `p(x)^{mult}` at an archimedean place, `p(x)` at a finite one.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 234.
Catalogue: nt-def-normalized-absolute-value-product-formula-normalization. -/
@[simp] lemma normalizedAbs_apply (p : Place K) (x : K) :
    p.normalizedAbs x =
      p.1 x ^
        (if h : IsInfinitePlace p.1 then InfinitePlace.mult (⟨p.1, h⟩ : InfinitePlace K) else 1) :=
  rfl

/-- Membership in `K_S`: `|x|_p = 1` for every place `p ∉ S`.
See more: lenstra-algorithms-ant-bams, §5, prose, p. 234.
Catalogue: nt-def-group-of-s-units. -/
@[simp] lemma mem_sUnits {S : Set (Place K)} {x : Kˣ} :
    x ∈ sUnits S ↔ ∀ p ∉ S, p.normalizedAbs (x : K) = 1 :=
  Iff.rfl

end Place

end NumberField
