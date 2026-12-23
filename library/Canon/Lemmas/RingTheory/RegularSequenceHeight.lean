/-
Regular sequences, Krull dimension and the height of primes.
-/
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Regular.Flat

/-!
# Regular sequences and height

A regular sequence on a finite module is at most as long as the dimension of the module, and a
prime ideal containing a weakly regular sequence of the ring has height at least the length of
the sequence.  No Noetherian hypothesis is needed: a regular element lies in no minimal prime of
the annihilator, so each step lowers the dimension of the support by at least one; the statement
on heights follows in the localisation at the prime, where the sequence is regular.

## Main results

* `RingTheory.Sequence.IsRegular.length_le_supportDim`: the length of a regular sequence on a
  finite module is at most the dimension of its support.
* `RingTheory.Sequence.IsRegular.length_le_ringKrullDim`: the length of a regular sequence of a
  commutative ring is at most its Krull dimension.
* `Ideal.length_le_height_of_isWeaklyRegular`: a prime over a weakly regular sequence has height
  at least its length.
-/

open RingTheory.Sequence

namespace RingTheory.Sequence.IsRegular

/-- A regular sequence on a finite module is at most as long as the dimension of the support of
the module. -/
theorem length_le_supportDim {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] {rs : List R} (h : IsRegular M rs) :
    ((rs.length : ℕ) : WithBot ℕ∞) ≤ Module.supportDim R M := by
  induction rs generalizing M with
  | nil =>
    have := h.nontrivial
    have : Nonempty (Module.support R M) := Module.nonempty_support_of_nontrivial.to_subtype
    simpa [Module.supportDim] using Order.krullDim_nonneg (α := Module.support R M)
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := (isRegular_cons_iff M r rs).mp h
    calc ((List.length (r :: rs) : ℕ) : WithBot ℕ∞) = (rs.length : ℕ) + 1 := by simp
      _ ≤ Module.supportDim R (QuotSMulTop r M) + 1 := by gcongr; exact ih hrs
      _ ≤ Module.supportDim R M :=
        Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes
          fun _ hp => hr.notMem_of_mem_minimalPrimes hp

/-- A regular sequence of a commutative ring is at most as long as the Krull dimension. -/
theorem length_le_ringKrullDim {R : Type*} [CommRing R] {rs : List R} (h : IsRegular R rs) :
    ((rs.length : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R :=
  Module.supportDim_self_eq_ringKrullDim (R := R) ▸ h.length_le_supportDim

end RingTheory.Sequence.IsRegular

/-- A prime ideal containing a weakly regular sequence has height at least the length of the
sequence. -/
theorem Ideal.length_le_height_of_isWeaklyRegular {R : Type*} [CommRing R] {rs : List R}
    (h : IsWeaklyRegular R rs) {p : Ideal R} [p.IsPrime] (hp : Ideal.ofList rs ≤ p) :
    (rs.length : ℕ∞) ≤ p.height := by
  have hreg : IsRegular (Localization.AtPrime p)
      (rs.map (algebraMap R (Localization.AtPrime p))) :=
    h.isRegular_of_isLocalization_of_mem (Localization.AtPrime p) p
      fun r hr => hp (Ideal.subset_span hr)
  have hdim := hreg.length_le_ringKrullDim
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p),
    List.length_map] at hdim
  exact WithBot.coe_le_coe.mp hdim
