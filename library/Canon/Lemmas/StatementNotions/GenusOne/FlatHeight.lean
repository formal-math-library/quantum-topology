/-
Heights of primes in flat extensions.
-/
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.Height

/-!
# Codimensions in flat extensions

A bound for the heights of the primes over an ideal of a ring is one for the primes of a flat
extension, and it improves by one at the zeros of a function that vanishes on no component.

## Main results

* `Ideal.height_comap_le_of_hasGoingDown`: heights in extensions with going down.
* `StatementNotions.GenusOne.le_height_of_flat`: codimensions in flat extensions.
-/

/-- **Heights in extensions with going down** are at least those of the contractions. -/
theorem Ideal.height_comap_le_of_hasGoingDown {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
    [Algebra.HasGoingDown A S] (q : Ideal S) [q.IsPrime] :
    (q.comap (algebraMap A S)).height ≤ q.height := by
  let x : PrimeSpectrum S := ⟨q, inferInstance⟩
  refine ((x.comap (algebraMap A S)).height_eq_orderHeight.le.trans ?_).trans
    x.height_eq_orderHeight.ge
  refine Order.height_le fun l hl => ?_
  have : q.LiesOver l.last.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hl⟩
  obtain ⟨L, hL, hq, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown l q
  rw [← hL]
  exact Order.length_le_height hq.le

namespace StatementNotions.GenusOne

/-- **Codimensions in flat extensions**: a bound for the height of the primes over an ideal `J` of
`A` that lie under a prime of `S` is one for `S`, and the height is larger at the zeros of functions
that vanish on no component of `J`. -/
theorem le_height_of_flat {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] [Module.Flat A S]
    {J : Ideal A} {n : ℕ} (h : ∀ (q : Ideal S) [q.IsPrime], J ≤ q.comap (algebraMap A S) →
      n ≤ (q.comap (algebraMap A S)).height) {q : Ideal S} [q.IsPrime]
    (hq : J ≤ q.comap (algebraMap A S)) {f : A} (hf : ∀ p ∈ J.minimalPrimes, f ∉ p) :
    n ≤ q.height ∧ (algebraMap A S f ∈ q → (n + 1 : ℕ) ≤ q.height) := by
  refine ⟨(h q hq).trans q.height_comap_le_of_hasGoingDown, fun hfq => ?_⟩
  obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le hq
  have := hp.isPrime
  obtain ⟨r, hr, hr', hrp⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p)
    (q := q.comap (algebraMap A S)) q hpq
  have hrp : p = r.comap (algebraMap A S) := hrp.over
  have hlt : r < q := hr.lt_of_ne fun e => hf p hp (by rw [hrp, e]; exact hfq)
  have h1 := (h r (hrp ▸ hp.le)).trans r.height_comap_le_of_hasGoingDown
  push_cast
  exact (add_le_add_left h1 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

end StatementNotions.GenusOne
