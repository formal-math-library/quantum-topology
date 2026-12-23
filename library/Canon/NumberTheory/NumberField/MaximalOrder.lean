import Canon.Algebra.Polynomial.Gcd
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Polynomial.Resultant.Basic

open Polynomial

namespace NumberField

variable {K : Type*} [CommRing K]

/-- The *naive algorithm* for the ring of integers from `α`: with `m = dim_ℚ K` and
`d = disc(1, α, …, α^{m−1})`, test the coset representatives `Σ (cᵢ/d) αⁱ` (`0 ≤ cᵢ < |d|`) of
`ℤ[α]` in `d⁻¹ℤ[α]` for integrality over `ℤ`, and return the `ℤ`-span of `1, α, …, α^{m−1}`
and the integral ones (for `ℚ(α) = K`, `α` integral, this is `𝒪_K`).
Original citation: Milne, Algebraic Number Theory, p. 40.
See more: Stevenhagen, Number Rings, §4, after Example 4.11.
Catalogue: nt-con-naive-algorithm-for-computing-the-ring-of-integers-from-a-po. -/
noncomputable def naiveRingOfIntegers [Algebra ℚ K] (α : K) : Submodule ℤ K :=
  Submodule.span ℤ (Set.range (fun i : Fin (Module.finrank ℚ K) => α ^ (i : ℕ)) ∪
    {β | IsIntegral ℤ β ∧ ∃ c : Fin (Module.finrank ℚ K) →
      Fin (Algebra.discr ℚ fun i : Fin (Module.finrank ℚ K) => α ^ (i : ℕ)).num.natAbs,
      β = ∑ i, (((c i : ℕ) : ℚ) / Algebra.discr ℚ fun i : Fin (Module.finrank ℚ K) =>
        α ^ (i : ℕ)) • α ^ (i : ℕ)})

/-- One *Pohst–Zassenhaus (round two) step* at `p`: the ring of multipliers
`{x ∈ K | x·I ⊆ I}` (Mathlib's `I / I`) of the `p`-radical `I = √(pA)` of the subring `A`. It
contains `A`, and for
an order `A` it equals `A` exactly when `A` is `p`-maximal (the Pohst–Zassenhaus theorem).
See more: Lenstra, Algorithms in algebraic number theory, arXiv:math/9204234, §4, sketch of proof of
Theorem 4.5 (citing Pohst and Zassenhaus 1989, 4.6).
Catalogue: nt-con-pohst-zassenhaus-algorithm-for-computing-an-integral-basis. -/
def pohstZassenhausStep (p : ℕ) (A : Subring K) : Subring K where
  carrier := let I := (((Ideal.span {(p : A)}).radical.toAddSubgroup).map
    A.subtype.toAddMonoidHom).toIntSubmodule
    ((I / I : Submodule ℤ K) : Set K)
  mul_mem' := fun ha hb m hm => by rw [mul_assoc]; exact ha _ (hb m hm)
  one_mem' := fun m hm => by rwa [one_mul]
  add_mem' := fun ha hb => Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  neg_mem' := fun ha => Submodule.neg_mem _ ha

/-- The *Pohst–Zassenhaus algorithm*: start from `ℤ[α]` and enlarge it by round-two steps at
each prime `p` with `p² ∣ d = disc(1, α, …, α^{m−1})` until it stabilises; the output is the
union of all iterates (for `ℚ(α) = K`, `α` integral, it is `𝒪_K`, whose `ℤ`-basis in Hermite
form is `ωᵢ = (Σ_{k≤i} a_{ik} αᵏ)/Nᵢ`).
See more: Lenstra, Algorithms in algebraic number theory, arXiv:math/9204234, §4, sketch of proof of
Theorem 4.5 (citing Pohst and Zassenhaus 1989, 4.6).
Catalogue: nt-con-pohst-zassenhaus-algorithm-for-computing-an-integral-basis. -/
noncomputable def pohstZassenhausOrder [Algebra ℚ K] (α : K) : Subring K :=
  (Algebra.adjoin ℤ {α}).toSubring ⊔ ⨆ (p : ℕ) (_ : p.Prime)
    (_ : (p : ℤ) ^ 2 ∣ (Algebra.discr ℚ fun i : Fin (Module.finrank ℚ K) => α ^ (i : ℕ)).num)
    (n : ℕ), (pohstZassenhausStep p)^[n] (Algebra.adjoin ℤ {α}).toSubring

/-- The *`p`-primary part* `A_(p) = {β ∈ 𝒪_K : pᵐβ ⊆ A for some m > 0}` of the maximal order
modulo `A`, for a subring `C` of `A` and an ideal `p` of `C` (nonzero prime in the source).
See more: Lenstra, *Algorithms in algebraic number theory*, Bull. AMS 26 (1992), p. 228,
unnumbered.
Catalogue: nt-con-p-primary-part-of-the-maximal-order-relative-to-a. -/
def pPrimaryPart {A : Subring K} {C : Subring A} (p : Ideal C) : Subring K where
  carrier := {β | IsIntegral ℤ β ∧ ∃ m, 0 < m ∧ ∀ c ∈ p ^ m, ((c : A) : K) * β ∈ A}
  mul_mem' := by
    rintro β γ ⟨hβ, m, hm, hmβ⟩ ⟨hγ, n, -, hnγ⟩
    refine ⟨hβ.mul hγ, m + n, by omega, fun c hc => ?_⟩
    rw [pow_add] at hc
    refine Submodule.mul_induction_on (C := fun c : C => ((c : A) : K) * (β * γ) ∈ A) hc
      (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · have e : ((a * b : C) : A) * (β * γ) = ((a : A) : K) * β * (((b : A) : K) * γ) := by
        push_cast; ring
      rw [e]; exact A.mul_mem (hmβ a ha) (hnγ b hb)
    · simp only [Subring.coe_add, add_mul]; exact A.add_mem hx hy
  one_mem' := ⟨isIntegral_one, 1, one_pos, fun c _ => by simp only [mul_one, SetLike.coe_mem]⟩
  add_mem' := by
    rintro β γ ⟨hβ, m, hm, hmβ⟩ ⟨hγ, n, -, hnγ⟩
    refine ⟨hβ.add hγ, m + n, by omega, fun c hc => ?_⟩
    rw [mul_add]
    exact A.add_mem (hmβ c (Ideal.pow_le_pow_right (by omega) hc))
      (hnγ c (Ideal.pow_le_pow_right (by omega) hc))
  zero_mem' := ⟨isIntegral_zero, 1, one_pos, fun c _ => by simp only [mul_zero, zero_mem]⟩
  neg_mem' := by
    rintro β ⟨hβ, m, hm, hmβ⟩
    exact ⟨hβ.neg, m, hm, fun c hc => by rw [mul_neg]; exact A.neg_mem (hmβ c hc)⟩

/-- The *valuation of a nonsingular pair* `(B, q)`: for the element `y ∉ B` with `yq ⊆ B` found
by the algorithm, `v(β) = max{m ∈ ℤ_{≥0} : yᵐβ ∈ B}` for `β ∈ B` (`v(0) = ⊤`).
See more: Lenstra, *Algorithms in algebraic number theory*, Bull. AMS 26 (1992), p. 231, remark
following the proof sketch of Theorem 4.9.
Catalogue: nt-con-valuation-from-a-nonsingular-pair-b-q. -/
noncomputable def nonsingularPairValuation (B : Subring K) (y : K) (β : B) : ℕ∞ :=
  ⨆ (m : ℕ) (_ : y ^ m * β ∈ B), (m : ℕ∞)

/-- Membership in a round-two step: `x` multiplies the `p`-radical of `A` into itself.
See more: Lenstra, Algorithms in algebraic number theory, arXiv:math/9204234, §4, sketch of proof of
Theorem 4.5 (citing Pohst and Zassenhaus 1989, 4.6).
Catalogue: nt-con-pohst-zassenhaus-algorithm-for-computing-an-integral-basis. -/
@[simp] theorem mem_pohstZassenhausStep {p : ℕ} {A : Subring K} {x : K} :
    x ∈ pohstZassenhausStep p A ↔ ∀ y ∈ ((Ideal.span {(p : A)}).radical.toAddSubgroup).map
      A.subtype.toAddMonoidHom, x * y ∈ ((Ideal.span {(p : A)}).radical.toAddSubgroup).map
        A.subtype.toAddMonoidHom :=
  Iff.rfl

/-- Membership in `A_(p)`: `β` is integral over `ℤ` and `pᵐβ ⊆ A` for some `m > 0`.
See more: Lenstra, *Algorithms in algebraic number theory*, Bull. AMS 26 (1992), p. 228,
unnumbered.
Catalogue: nt-con-p-primary-part-of-the-maximal-order-relative-to-a. -/
@[simp] theorem mem_pPrimaryPart {A : Subring K} {C : Subring A} {p : Ideal C} {β : K} :
    β ∈ pPrimaryPart p ↔ IsIntegral ℤ β ∧ ∃ m, 0 < m ∧ ∀ c ∈ p ^ m, ((c : A) : K) * β ∈ A :=
  Iff.rfl

end NumberField

namespace Polynomial

variable (p : ℕ) [Fact p.Prime]

/-- The *precision* of the discriminant factoring algorithm over `ℚ_p`: `m + 1` where
`m = ord_p(disc f)`; a factorization of `f` modulo `p^{m+1}` of complementary degrees lifts.
See more: Sharifi, Algebraic Number Theory.
Catalogue: nt-con-algorithm-for-factoring-polynomials-over-q-p-using-the-discr. -/
noncomputable def padicDiscrPrecision (f : ℤ_[p][X]) : ℕ := f.discr.valuation + 1

/-- The *factorizations of `f` modulo `pⁿ`*: pairs `(g, h)` over `ℤ/pⁿℤ` with `g h ≡ f` and
`deg g + deg h = deg f`, the finite search space of the factoring algorithm.
See more: Sharifi, Algebraic Number Theory.
Catalogue: nt-con-algorithm-for-factoring-polynomials-over-q-p-using-the-discr. -/
def factorizationsModPow (n : ℕ) (f : ℤ_[p][X]) : Set ((ZMod (p ^ n))[X] × (ZMod (p ^ n))[X]) :=
  {gh | gh.1 * gh.2 = f.map (PadicInt.toZModPow n) ∧
    gh.1.natDegree + gh.2.natDegree = f.natDegree}

/-- The *algorithm for factoring over `ℚ_p` by the discriminant*: if `disc f = 0`, the common
factor `gcd(f, f')` over `ℚ_p` found by Euclid's algorithm; otherwise the factorizations of `f`
modulo `p^{m+1}`, `m = ord_p(disc f)`, among which those of `f` over `ℤ_p` are searched.
See more: Sharifi, Algebraic Number Theory.
Catalogue: nt-con-algorithm-for-factoring-polynomials-over-q-p-using-the-discr. -/
noncomputable def padicDiscrFactorization (f : ℤ_[p][X]) : ℚ_[p][X] ⊕
    Set ((ZMod (p ^ padicDiscrPrecision p f))[X] × (ZMod (p ^ padicDiscrPrecision p f))[X]) := by
  classical
  exact if f.discr = 0 then .inl (euclidGcd (f.map PadicInt.Coe.ringHom)
    (derivative (f.map PadicInt.Coe.ringHom))) else .inr (factorizationsModPow p _ f)

/-- `β` *belongs to* the root `α` of `f`: `L` splits `f` (Milne's `f(X) = ∏ (X − αᵢ)` with all
`αᵢ` in `K^al`; here the image of `f` in `L[X]` is a product of constants and monic linear
factors), `α` is a root of `f ≠ 0` in the normed field `L`, and `|β − α| < |α − α'|` for every
other root `α'` of `f` in `L`.
Original citation: Milne, Algebraic Number Theory, Ch. 7.
See more: Sutherland, 18.785 Number Theory I, Lecture 11 (Fall 2021), Definition 11.14.
Catalogue: nt-def-a-root-belonging-to-another-root. -/
def RootBelongsTo {F L : Type*} [Field F] [NormedField L] [Algebra F L] (f : F[X]) (β α : L) :
    Prop :=
  (f.map (algebraMap F L)).Splits ∧ α ∈ f.aroots L ∧
    ∀ α' ∈ f.aroots L, α' ≠ α → ‖β - α‖ < ‖α - α'‖

end Polynomial
