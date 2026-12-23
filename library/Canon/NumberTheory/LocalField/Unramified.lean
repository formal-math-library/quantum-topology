import Canon.NumberTheory.LocalField.Ramification
import Mathlib.Data.Int.WithZero
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

open ValuativeRel
open scoped NNReal

noncomputable section

namespace IsNonarchimedeanLocalField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The normalised absolute value `|a| = q^{-ord_K(a)}` of the nonarchimedean local field `K`,
where `q` is the cardinality of the residue field (`Nat.card 𝓀[K]`) and `ord_K : K^× → ℤ` is
the normalised valuation (`ord_K(π) = 1` for a uniformiser `π`), with `|0| = 0`: the valuation
of `K` read in `ℤᵐ⁰` through the unique order isomorphism `valueGroupWithZeroIsoInt` (which
sends `ord_K(a) = n` to `exp (-n)`), followed by `exp n ↦ q^n`. It is a Mathlib
`Valuation K ℝ≥0` (multiplicative and ultrametric), so `|π| = q⁻¹` and `|a| ≤ 1` exactly on
`𝒪_K`.
Original citation: Milne, Class Field Theory, Chapter I.
See more: Sutherland, 18.785 Number theory I, lecture notes, Lecture 13 (Fall 2019), Proposition
13.16; Definition 13.17; Stein, Algebraic Number Theory, a Computational Approach, Definition
15.1.11; Sharifi, Algebraic Number Theory, Definition 5.2.24.
Catalogue: nt-def-normalized-absolute-value-2. -/
def normalizedAbsValue : Valuation K ℝ≥0 :=
  have hq : (1 : ℝ≥0) < Nat.card 𝓀[K] := by exact_mod_cast Finite.one_lt_card
  (valuation K).map ((WithZeroMulInt.toNNReal (ne_zero_of_lt hq)).comp
      (valueGroupWithZeroIsoInt K).toMonoidWithZeroHom)
    ((WithZeroMulInt.toNNReal_strictMono hq).monotone.comp
      (OrderHomClass.mono (valueGroupWithZeroIsoInt K)))

variable {K} in
/-- `σ ∈ Gal(L/K)` is an (arithmetic) Frobenius for the algebraic extension `L/K`:
`σ(α) ≡ α^q (mod 𝔪_L)` for every `α ∈ 𝒪_L`, where `𝒪_L` is the integral closure of `𝒪_K` in `L`,
`q` is the cardinality of the residue field `𝒪_K/𝔪_K`, and the congruence is asked modulo every
maximal ideal of `𝒪_L` (Mathlib's `AlgHom.IsArithFrobAt` for the restriction of `σ` to `𝒪_L`).
For `K` a local field `𝒪_L` is local, so this is the usual condition at `𝔪_L`; for `L/K`
finite unramified exactly one `σ` satisfies it, and for `L = K^un` it says that `σ` induces
`x ↦ x^q` on the residue field `k̄` of `K^un`.
Original citation: Milne, Class Field Theory, Chapter I.
See more: Sharifi, Algebraic Number Theory, Definition 9.2.4; Remark 9.2.5; Sutherland, 18.785 Number
Theory I, Lecture 7 (Fall 2019), Definition 7.14.
See more: Sharifi, Algebraic Number Theory, Definition 6.4.4; Yoshida, Local class field theory via
Lubin-Tate theory, arXiv:math/0606108, §2.2, after Lemma 2.3.
Catalogue: nt-def-frobenius-element-2. -/
def IsFrobenius {L : Type*} [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) : Prop :=
  ∀ Q : Ideal (integralClosure 𝒪[K] L), Q.IsMaximal →
    ((σ : L →ₐ[K] L).restrictScalars 𝒪[K]).mapIntegralClosure.IsArithFrobAt Q

open Classical in
/-- The Frobenius element `Frob_{L/K} ∈ Gal(L/K)` of a finite unramified extension `L/K`: the
unique `σ` with `σ(α) ≡ α^q (mod 𝔪_L)` for all `α ∈ 𝒪_L` (`IsFrobenius σ`); it generates the
cyclic group `Gal(L/K)`. Defined for every extension `L` as a chosen `σ` with `IsFrobenius σ`
(for ramified `L/K` an arbitrary element of the Frobenius coset of the inertia group), and as `1`
when there is none.
Original citation: Milne, Class Field Theory, Chapter I.
See more: Sharifi, Algebraic Number Theory, Definition 9.2.4; Remark 9.2.5; Stevenhagen, Number Rings.
Catalogue: nt-def-frobenius-element-2. -/
def frobenius (L : Type*) [Field L] [Algebra K L] : L ≃ₐ[K] L :=
  if h : ∃ σ : L ≃ₐ[K] L, IsFrobenius σ then h.choose else 1

/-- The Frobenius element `Frob_K ∈ Gal(K^un/K)` of the nonarchimedean local field `K`: the unique
element whose action on the residue field `k̄` of `K^un` (an algebraic closure of `k`) is
`x ↦ x^q`, i.e. the image of the `q`-power Frobenius of `Gal(k̄/k)` under
`Gal(k̄/k) ≅ Gal(K^un/K)`. Here `K^un = IntermediateField.maxUnramified 𝒪[K] K Ks` inside a
fixed separable closure `Ks`, and `Frob_K = frobenius K K^un` (arithmetic Frobenius).
See more: Yoshida, Local class field theory via Lubin-Tate theory, arXiv:math/0606108, §2.2, after
Lemma 2.3; Wedhorn, The local Langlands correspondence for GL(n) over p-adic fields,
arXiv:math/0011210; Sharifi, Algebraic Number Theory, Proposition 6.4.8.
Catalogue: nt-def-frobenius-element-3. -/
def frobeniusMaxUnramified (Ks : Type*) [Field Ks] [Algebra K Ks] [IsSepClosure K Ks] :
    IntermediateField.maxUnramified 𝒪[K] K Ks ≃ₐ[K] IntermediateField.maxUnramified 𝒪[K] K Ks :=
  frobenius K (IntermediateField.maxUnramified 𝒪[K] K Ks)

end IsNonarchimedeanLocalField
