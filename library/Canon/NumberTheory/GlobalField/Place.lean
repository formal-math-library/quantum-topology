import Canon.FieldTheory.Transcendence.Basic
import Canon.NumberTheory.Automorphic.Adelic.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation

open scoped RestrictedProduct NNReal

noncomputable section

/-- **Global field.** `K` is a number field (a finite extension of `ℚ`) or a global function
field (`GlobalFunctionField K`: a finite extension of `𝔽_p(t)` for some prime `p`, equivalently
of `𝔽_q(t)`, `q = p^r`, since `𝔽_q(t)` is finite over `𝔽_p(t)`; the embedding `𝔽_p(t) → K` is
existentially quantified).
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 1.1, p. 3.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered (opening sentence), p. 153.
See more: Milne, Arithmetic Duality Theorems, Notations and Conventions, p. vii, prose.
See more: Sutherland, MIT 18.785 Number theory I, §1.1, unnumbered.
See more: Sharifi, Algebraic Number Theory, Definitions 5.1.1 and 5.1.4; Poonen, A brief summary of
the statements of class field theory, Definition 2.1.
Original citation: Poonen, Rational Points on Varieties, §1.1.3.
See more: Sharifi, Algebraic Number Theory, Definitions 5.1.4, 5.2.4, 5.2.28.
Catalogue: nt-def-global-field. -/
def GlobalField (K : Type*) [Field K] : Prop :=
  NumberField K ∨ GlobalFunctionField K

namespace AbsoluteValue

variable (K : Type*) [Field K]

/-- Equivalence of nontrivial real absolute values on `K`: `v ~ w` iff `v x ≤ v y ↔ w x ≤ w y`,
i.e. iff `v` and `w` induce the same topology on `K`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 1.3, p. 4.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 154.
Original citation: Poonen, Rational Points on Varieties, §1.1.3.
See more: Sharifi, Algebraic Number Theory, Definitions 5.1.4, 5.2.4, 5.2.28.
Catalogue: nt-def-place-of-a-global-field. -/
abbrev placeSetoid : Setoid {v : AbsoluteValue K ℝ // v.IsNontrivial} :=
  Setoid.comap Subtype.val inferInstance

/-- **Place** of `K`: an equivalence class of nontrivial absolute values `K → ℝ`, two being
equivalent when they induce the same topology. A field with only the trivial absolute value
(a finite field) has no places.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 1.3, p. 4.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 154.
Original citation: Poonen, Rational Points on Varieties, §1.1.3.
See more: Sharifi, Algebraic Number Theory, Definitions 5.1.4, 5.2.4, 5.2.28.
Catalogue: nt-def-place-of-a-global-field. -/
def Place : Type _ := Quotient (placeSetoid K)

variable {K}

/-- The place of a nontrivial absolute value `v`: its equivalence class.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 1.3, p. 4.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 154.
Original citation: Poonen, Rational Points on Varieties, §1.1.3.
See more: Sharifi, Algebraic Number Theory, Definitions 5.1.4, 5.2.4, 5.2.28.
Catalogue: nt-def-place-of-a-global-field. -/
def Place.mk (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial) : Place K :=
  Quotient.mk (placeSetoid K) ⟨v, hv⟩

/-- A place is non-archimedean if its absolute values satisfy `|a + b| ≤ max |a| |b|` (tested
on a chosen representative; the property is constant on the class).
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 1.3, p. 4.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 154.
Original citation: Poonen, Rational Points on Varieties, §1.1.3.
See more: Sharifi, Algebraic Number Theory, Definitions 5.1.4, 5.2.4, 5.2.28.
Catalogue: nt-def-place-of-a-global-field. -/
def Place.IsNonarchimedean (w : Place K) : Prop :=
  _root_.IsNonarchimedean ⇑(Quotient.out (s := placeSetoid K) w).1

/-- A place is archimedean if it is not non-archimedean.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 1.3, p. 4.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 154.
Original citation: Poonen, Rational Points on Varieties, §1.1.3.
See more: Sharifi, Algebraic Number Theory, Definitions 5.1.4, 5.2.4, 5.2.28.
Catalogue: nt-def-place-of-a-global-field. -/
def Place.IsArchimedean (w : Place K) : Prop := ¬ w.IsNonarchimedean

end AbsoluteValue

namespace NumberField

variable {K : Type*} [Field K]

/-- The place of `K` of an infinite place `w = |ι(·)|`, `ι : K → ℂ`: the class of `x ↦ |ι x|`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 4, prose, unnumbered.
Catalogue: nt-con-archimedean-place-from-a-complex-embedding. -/
def InfinitePlace.toPlace (w : InfinitePlace K) : AbsoluteValue.Place K :=
  .mk w.1 w.isNontrivial

/-- The normalised absolute value `|x|_ι = |ι x|^{[ℝ(ι K) : ℝ]}` of a complex embedding `ι`:
`|ι x|` if `ι` is real, `|ι x|²` if not. It defines the place `(InfinitePlace.mk ι).toPlace`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 4, prose, unnumbered.
Catalogue: nt-con-archimedean-place-from-a-complex-embedding. -/
def ComplexEmbedding.normalizedAbs (ι : K →+* ℂ) (x : K) : ℝ :=
  ‖ι x‖ ^ (InfinitePlace.mk ι).mult

end NumberField

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The normalised absolute value `|x|_v = q^{-v(x)}` at the nonzero prime `v` of `R`
(`K = Frac R`, e.g. `R = 𝒪_F`), `q = |R/v|` finite, `v(x)` the `v`-adic valuation.
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 4, prose, unnumbered.
Catalogue: nt-con-normalized-absolute-value-at-a-finite-place. -/
def normalizedAbv [Finite (R ⧸ v.asIdeal)] : AbsoluteValue K ℝ :=
  v.adicAbv (b := Nat.card (R ⧸ v.asIdeal)) <| by
    have : Nontrivial (R ⧸ v.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr v.isPrime.ne_top
    exact_mod_cast Finite.one_lt_card

/-- The place of `K = Frac R` attached to the nonzero prime `v`: the class of `x ↦ b^{-v(x)}`
(any `b > 1`; `b = 2` here, so no finiteness of `R/v` is needed).
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 4, prose, unnumbered.
Catalogue: nt-con-normalized-absolute-value-at-a-finite-place. -/
def place : AbsoluteValue.Place K :=
  .mk (v.adicAbv (b := 2) one_lt_two) <| by
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    refine ⟨algebraMap R K r, by simpa only [ne_eq, FaithfulSMul.algebraMap_eq_zero_iff] using hr0,
      ?_⟩
    exact ((v.adicAbv_coe_lt_one_iff (K := K) one_lt_two r).mpr hr).ne

end IsDedekindDomain.HeightOneSpectrum

namespace RestrictedProduct

variable {V : Type*} (R : V → Type*) {S : V → Type*} [∀ v, SetLike (S v) (R v)] (O : ∀ v, S v)

/-- `A^T = ∏'_{v ∉ T} [R_v, O_v]`: the restricted product away from the set of places `T`
(for `R_v = F_v`, `O_v = 𝒪_v`, the adèles `𝔸_F^T` away from `T`).
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 5, prose, unnumbered.
Catalogue: nt-not-adeles-away-from-supported-at-a-finite-set-of-places. -/
abbrev awayFrom (T : Set V) : Type _ := Πʳ v : ↥Tᶜ, [R v, O v]

/-- `F_T = 𝔸_{F,T} = ∏_{v ∈ T} R_v`: the full product over the set of places `T`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 5, prose, unnumbered.
Catalogue: nt-not-adeles-away-from-supported-at-a-finite-set-of-places. -/
abbrev atPlaces (T : Set V) : Type _ := ∀ v : T, R v

variable {R O} {F : Type*} [Ring F] [∀ v, Ring (R v)] [∀ v, SubringClass (S v) (R v)]

/-- The diagonal `F → ∏'_v [R_v, O_v]`, `x ↦ (ι_v x)_v`, for maps `ι_v : F → R_v` with `ι_v x`
integral at all but finitely many `v` (for a global field: `F ↪ 𝔸_F`).
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 5, prose, unnumbered.
Catalogue: nt-con-diagonal-embedding-into-the-adeles. -/
def diagonal (ι : ∀ v, F →+* R v) (h : ∀ x, ∀ᶠ v in Filter.cofinite, ι v x ∈ O v) :
    F →+* Πʳ v, [R v, O v] where
  toFun x := ⟨fun v => ι v x, h x⟩
  map_one' := Subtype.ext <| funext fun v => map_one (ι v)
  map_mul' x y := Subtype.ext <| funext fun v => map_mul (ι v) x y
  map_zero' := Subtype.ext <| funext fun v => map_zero (ι v)
  map_add' x y := Subtype.ext <| funext fun v => map_add (ι v) x y

end RestrictedProduct
