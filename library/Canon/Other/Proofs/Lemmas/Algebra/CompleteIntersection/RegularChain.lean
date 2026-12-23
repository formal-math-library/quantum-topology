import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Regular chains over an ideal

A regular chain of length `n` over an ideal `J` of a local ring adjoins `n` elements of the maximal
ideal, each a non zero divisor modulo what precedes it, and ends in an ideal that has the maximal
ideal among its associated primes. All regular chains over an ideal have the same length: this is
the invariance of depth, proved here by exchanging the first element.
-/

namespace Canon.Lemmas.CompleteIntersection

variable {R : Type*} [CommRing R]

/-- `x` is a non zero divisor modulo `J`. -/
def RegularMod (J : Ideal R) (x : R) : Prop :=
  ∀ a, x * a ∈ J → a ∈ J

variable {J : Ideal R} {x y : R}

/-- The elements of a sum `J + (x)`. -/
theorem mem_sup_span_singleton {a : R} :
    a ∈ J ⊔ Ideal.span {x} ↔ ∃ j ∈ J, ∃ b, a = j + x * b := by
  simp only [Submodule.mem_sup, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨j, hj, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨j, hj, b, rfl⟩
  · rintro ⟨j, hj, b, rfl⟩
    exact ⟨j, hj, _, ⟨b, rfl⟩, rfl⟩

/-- If `x`, `y` is regular modulo `J` then `x` is regular modulo `J + (y)`. -/
theorem RegularMod.swap (hx : RegularMod J x) (hy : RegularMod (J ⊔ Ideal.span {x}) y) :
    RegularMod (J ⊔ Ideal.span {y}) x := by
  intro a ha
  obtain ⟨j, hj, b, hab⟩ := mem_sup_span_singleton.1 ha
  have hb : y * b ∈ J ⊔ Ideal.span {x} :=
    mem_sup_span_singleton.2 ⟨-j, J.neg_mem hj, a, by linear_combination -hab⟩
  obtain ⟨j', hj', c, rfl⟩ := mem_sup_span_singleton.1 (hy b hb)
  have h : x * (a - y * c) ∈ J := by
    rw [show x * (a - y * c) = j + y * j' by linear_combination hab]
    exact J.add_mem hj (J.mul_mem_left y hj')
  exact mem_sup_span_singleton.2 ⟨a - y * c, hx _ h, c, by ring⟩

section Noetherian

variable [IsNoetherianRing R]

/-- An element outside every associated prime of `R / J` is regular modulo `J`. -/
theorem regularMod_of_notMem_associatedPrimes
    (h : ∀ q ∈ associatedPrimes R (R ⧸ J), x ∉ q) : RegularMod J x := by
  intro a ha
  by_contra hna
  have hx : x ∈ ⋃ q ∈ associatedPrimes R (R ⧸ J), (q : Set R) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    refine ⟨Ideal.Quotient.mk J a, mt Ideal.Quotient.eq_zero_iff_mem.1 hna, ?_⟩
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.1 hx
  exact h q hq hxq

/-- A prime is associated to `R / J` iff it is the ideal of elements multiplying some fixed
element into `J`. -/
theorem exists_mul_mem_iff_of_mem_associatedPrimes {q : Ideal R}
    (hq : q ∈ associatedPrimes R (R ⧸ J)) : ∃ s, ∀ z, z ∈ q ↔ z * s ∈ J := by
  obtain ⟨-, y, hy⟩ := isAssociatedPrime_iff.1 (AssociatedPrimes.mem_iff.1 hq)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨s, fun z => ?_⟩
  rw [hy, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]

end Noetherian

section Local

variable [IsLocalRing R]

open IsLocalRing

/-- The maximal ideal annihilates a non zero element of `R / J`. -/
def HasSocle (J : Ideal R) : Prop :=
  ∃ s ∉ J, ∀ z ∈ maximalIdeal R, z * s ∈ J

/-- There is a regular chain of length `n` over `J`. -/
def HasRegularChain : ℕ → Ideal R → Prop
  | 0, J => HasSocle J
  | n + 1, J => ∃ x ∈ maximalIdeal R, RegularMod J x ∧ HasRegularChain n (J ⊔ Ideal.span {x})

/-- An ideal with a socle has no regular element in the maximal ideal. -/
theorem HasSocle.not_regularMod (h : HasSocle J) (hx : x ∈ maximalIdeal R) : ¬ RegularMod J x :=
  fun hr => h.elim fun _ hs => hs.1 (hr _ (hs.2 x hx))

/-- The socle moves along the exchange of one regular element for another. -/
theorem HasSocle.exchange (hs : HasSocle (J ⊔ Ideal.span {y})) (hy : RegularMod J y)
    (hxm : x ∈ maximalIdeal R) (hx : RegularMod J x) : HasSocle (J ⊔ Ideal.span {x}) := by
  obtain ⟨s, hs, hms⟩ := hs
  obtain ⟨j, hj, t, ht⟩ := mem_sup_span_singleton.1 (hms x hxm)
  refine ⟨t, fun htx => hs ?_, fun z hz => ?_⟩
  · obtain ⟨j', hj', w, rfl⟩ := mem_sup_span_singleton.1 htx
    have h : x * (s - y * w) ∈ J := by
      rw [show x * (s - y * w) = j + y * j' by linear_combination ht]
      exact J.add_mem hj (J.mul_mem_left y hj')
    exact mem_sup_span_singleton.2 ⟨s - y * w, hx _ h, w, by ring⟩
  · obtain ⟨j₁, hj₁, u, hu⟩ := mem_sup_span_singleton.1 (hms z hz)
    have h : y * (z * t - x * u) ∈ J := by
      rw [show y * (z * t - x * u) = x * j₁ - z * j by linear_combination x * hu - z * ht]
      exact J.sub_mem (J.mul_mem_left x hj₁) (J.mul_mem_left z hj)
    exact mem_sup_span_singleton.2 ⟨z * t - x * u, hy _ h, u, by ring⟩

variable [IsNoetherianRing R]

/-- If the maximal ideal is an associated prime of `R / J` then `J` has a socle. -/
theorem hasSocle_of_mem_associatedPrimes (h : maximalIdeal R ∈ associatedPrimes R (R ⧸ J)) :
    HasSocle J := by
  obtain ⟨s, hs⟩ := exists_mul_mem_iff_of_mem_associatedPrimes h
  refine ⟨s, fun hJ => ?_, fun z hz => (hs z).1 hz⟩
  exact (maximalIdeal.isMaximal R).ne_top
    ((Ideal.eq_top_iff_one _).2 ((hs 1).2 (by rwa [one_mul])))

/-- Three ideals without socle have a common regular element in the maximal ideal. -/
theorem exists_regularMod_three {J₁ J₂ J₃ : Ideal R} (h₁ : ¬ HasSocle J₁) (h₂ : ¬ HasSocle J₂)
    (h₃ : ¬ HasSocle J₃) :
    ∃ z ∈ maximalIdeal R, RegularMod J₁ z ∧ RegularMod J₂ z ∧ RegularMod J₃ z := by
  have hfin : (associatedPrimes R (R ⧸ J₁) ∪ associatedPrimes R (R ⧸ J₂) ∪
      associatedPrimes R (R ⧸ J₃)).Finite :=
    ((associatedPrimes.finite R _).union (associatedPrimes.finite R _)).union
      (associatedPrimes.finite R _)
  have hnot : ¬ (maximalIdeal R : Set R) ⊆ ⋃ I ∈ associatedPrimes R (R ⧸ J₁) ∪
      associatedPrimes R (R ⧸ J₂) ∪ associatedPrimes R (R ⧸ J₃), (I : Set R) := by
    rw [Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite hfin (maximalIdeal R) (maximalIdeal R)
      (fun I hI _ _ => by
        rcases hI with (hI | hI) | hI <;> exact IsAssociatedPrime.isPrime hI)
      (maximalIdeal.isMaximal R).ne_top (maximalIdeal.isMaximal R).ne_top]
    rintro ((h | h) | h)
    exacts [h₁ (hasSocle_of_mem_associatedPrimes h), h₂ (hasSocle_of_mem_associatedPrimes h),
      h₃ (hasSocle_of_mem_associatedPrimes h)]
  obtain ⟨z, hzm, hz⟩ := Set.not_subset.1 hnot
  refine ⟨z, hzm, ?_, ?_, ?_⟩ <;> refine regularMod_of_notMem_associatedPrimes fun q hq hzq => ?_
  exacts [hz (Set.mem_iUnion₂.2 ⟨q, Or.inl (Or.inl hq), hzq⟩),
    hz (Set.mem_iUnion₂.2 ⟨q, Or.inl (Or.inr hq), hzq⟩),
    hz (Set.mem_iUnion₂.2 ⟨q, Or.inr hq, hzq⟩)]

/-- Adjoining any regular element shortens a regular chain by one. -/
theorem HasRegularChain.exchange {n : ℕ} {J : Ideal R} {x : R} (h : HasRegularChain (n + 1) J)
    (hxm : x ∈ maximalIdeal R) (hx : RegularMod J x) :
    HasRegularChain n (J ⊔ Ideal.span {x}) := by
  induction n generalizing J x with
  | zero =>
    obtain ⟨y, -, hy, hs⟩ := h
    exact HasSocle.exchange hs hy hxm hx
  | succ n ih =>
    obtain ⟨f, hfm, hf, hchain⟩ := h
    obtain ⟨f', hf'm, hf', -⟩ := id hchain
    have hnf : ¬ HasSocle (J ⊔ Ideal.span {f}) := fun hs => hs.not_regularMod hf'm hf'
    have hnx : ¬ HasSocle (J ⊔ Ideal.span {x}) := fun hs => hnf (hs.exchange hx hfm hf)
    have hnJ : ¬ HasSocle J := fun hs => hs.not_regularMod hxm hx
    obtain ⟨z, hzm, hzJ, hzf, hzx⟩ := exists_regularMod_three hnJ hnf hnx
    have h₁ : HasRegularChain (n + 1) (J ⊔ Ideal.span {z}) :=
      ⟨f, hfm, hf.swap hzf, by
        rw [sup_right_comm]
        exact ih hchain hzm hzf⟩
    refine ⟨z, hzm, hzx, ?_⟩
    rw [sup_right_comm]
    exact ih h₁ hxm (hx.swap hzx)

/-- All regular chains over an ideal have the same length. -/
theorem HasRegularChain.unique {n m : ℕ} {J : Ideal R} (hn : HasRegularChain n J)
    (hm : HasRegularChain m J) : n = m := by
  induction n generalizing m J with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      obtain ⟨x, hxm, hx, -⟩ := hm
      exact absurd hx (HasSocle.not_regularMod hn hxm)
  | succ n ih =>
    cases m with
    | zero =>
      obtain ⟨x, hxm, hx, -⟩ := hn
      exact absurd hx (HasSocle.not_regularMod hm hxm)
    | succ m =>
      obtain ⟨x, hxm, hx, hm'⟩ := hm
      rw [ih (hn.exchange hxm hx) hm']

end Local

end Canon.Lemmas.CompleteIntersection
