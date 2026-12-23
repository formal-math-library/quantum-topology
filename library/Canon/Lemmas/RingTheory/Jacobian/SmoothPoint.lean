/-
A complete intersection is prime of the expected height at a point where its Jacobian matrix
has full rank.
-/
import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Canon.Lemmas.RingTheory.RegularLocal.Quotient
import Canon.Lemmas.RingTheory.CohenMacaulay.Regular
import Canon.Lemmas.RingTheory.RegularSequenceHeight
import Canon.Lemmas.RingTheory.Jacobian.PointDimension
import Canon.Lemmas.RingTheory.Jacobian.Cotangent
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# The ideal of a complete intersection at a point of full Jacobian rank

Let `F i`, `i : ι`, be polynomials over a field `k` in the variables `σ`, vanishing at a point
`x`, such that the Jacobian matrix `(∂ F i / ∂ X j) (x)` has rank `|ι|` (its rows are linearly
independent: the map `v ↦ (∑ j, v j ∂ F i / ∂ X j (x)) i` is onto).  Then the ideal generated
by the `F i` in the local ring of the affine space at `x` is a prime ideal of height `|ι|`:
`MvPolynomial.isPrime_map_span_of_surjective_jacobian`.

The local ring `A` at `x` is regular of dimension `|σ|`
(`MvPolynomial.ringKrullDim_localization_vanishingIdeal_singleton`), and the images of the `F i`
are part of a generating set of its maximal ideal with at most `|σ|` elements
(`MvPolynomial.exists_finset_span_union_eq_maximalIdeal`).  So the quotient of `A` by them is a
regular local ring (`IsRegularLocalRing.quotient_span_of_span_union`), hence a domain
(`IsRegularLocalRing.isDomain`): the ideal is prime.  Its height is at most `|ι|` by Krull's
height theorem and at least `|ι|` because the images of the `F i` form a regular sequence
(`IsRegularLocalRing.isWeaklyRegular_of_span_union`,
`Ideal.length_le_height_of_isWeaklyRegular`).
-/

open IsLocalRing RingTheory.Sequence

namespace MvPolynomial

variable {k : Type*} [Field k] {σ : Type*}

/-- **A point of full Jacobian rank.**  If the polynomials `F i`, `i : ι`, vanish at the point
`x` and their Jacobian matrix at `x` has rank `|ι|`, then they generate, in the local ring of
the affine space at `x`, a prime ideal of height `|ι|`. -/
theorem isPrime_map_span_of_surjective_jacobian [Fintype σ] {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial σ k) (x : σ → k) (hx : ∀ i, eval x (F i) = 0)
    (hJ : Function.Surjective fun (v : σ → k) (i : ι) => ∑ j, v j * eval x (pderiv j (F i))) :
    ((Ideal.span (Set.range F)).map (algebraMap (MvPolynomial σ k)
        (Localization.AtPrime (vanishingIdeal k ({x} : Set (σ → k)))))).IsPrime ∧
      ((Ideal.span (Set.range F)).map (algebraMap (MvPolynomial σ k)
        (Localization.AtPrime (vanishingIdeal k ({x} : Set (σ → k)))))).height =
        (Fintype.card ι : ℕ) := by
  classical
  set A := Localization.AtPrime (vanishingIdeal k ({x} : Set (σ → k))) with hA
  set f : ι → A := fun i => algebraMap (MvPolynomial σ k) A (F i) with hf
  obtain ⟨t, ht, hcard⟩ := exists_finset_span_union_eq_maximalIdeal F x hx hJ
  have hdim : ringKrullDim A = (Fintype.card σ : ℕ) :=
    ringKrullDim_localization_vanishingIdeal_singleton x
  have : IsRegularLocalRing A := inferInstance
  have hI : (Ideal.span (Set.range F)).map (algebraMap (MvPolynomial σ k) A) =
      Ideal.span (Set.range f) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hI]
  set s : Finset A := Finset.univ.image f with hs
  have hsr : (s : Set A) = Set.range f := by simp [hs]
  have hscard : s.card ≤ Fintype.card ι := Finset.card_image_le.trans (by simp)
  have hst : Ideal.span ((s : Set A) ∪ (t : Set A)) = maximalIdeal A := by
    rw [hsr]
    exact ht
  have hc : ((s.card + t.card : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A := by
    rw [hdim]
    exact_mod_cast (by omega : s.card + t.card ≤ Fintype.card σ)
  obtain ⟨hreg, -⟩ := IsRegularLocalRing.quotient_span_of_span_union s t hst hc
  rw [hsr] at hreg
  have hdom : IsDomain (A ⧸ Ideal.span (Set.range f)) :=
    @IsRegularLocalRing.isDomain (A ⧸ Ideal.span (Set.range f)) _ hreg
  have hprime : (Ideal.span (Set.range f)).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 hdom
  refine ⟨hprime, le_antisymm ?_ ?_⟩
  · have hmin : Ideal.span (Set.range f) ∈ (Ideal.span (s : Set A)).minimalPrimes := by
      rw [hsr, Ideal.minimalPrimes_eq_subsingleton_self]
      rfl
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans
      (by exact_mod_cast hscard)
  · set l : List A := Finset.univ.toList.map f with hl
    have hlen : l.length = Fintype.card ι := by simp [hl]
    have hlset : {a | a ∈ l} = Set.range f := by
      ext a
      simp [hl]
    have hreg' : IsWeaklyRegular A l :=
      IsRegularLocalRing.isWeaklyRegular_of_span_union l t (by rw [hlset]; exact ht)
        (by rw [hdim, hlen]; exact_mod_cast hcard)
    have hof : Ideal.ofList l ≤ Ideal.span (Set.range f) := by
      rw [Ideal.ofList, hlset]
    have h1 := Ideal.length_le_height_of_isWeaklyRegular hreg' hof
    rw [hlen] at h1
    exact h1

end MvPolynomial
