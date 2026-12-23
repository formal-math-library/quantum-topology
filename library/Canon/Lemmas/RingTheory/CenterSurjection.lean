/-
The Krull dimension under integral ring maps.
-/
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# The Krull dimension under integral ring maps

## Main result

* `Algebra.ringKrullDim_le_of_isIntegral`: integral ring maps do not raise the dimension.
-/

universe u v

/-- An integral ring map `R →+* S` does not raise the Krull dimension: primes of `S` in a strict
chain lie over a strict chain of primes of `R`. -/
theorem Algebra.ringKrullDim_le_of_isIntegral {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (g : R →+* S) (hg : g.IsIntegral) : ringKrullDim S ≤ ringKrullDim R := by
  let := g.toAlgebra
  refine Order.krullDim_le_of_strictMono (fun p => PrimeSpectrum.comap g p) fun p q hpq => ?_
  obtain ⟨hle, x, hxq, hxp⟩ :=
    SetLike.lt_iff_le_and_exists.1 (show p.asIdeal < q.asIdeal from hpq)
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff (R := R) hle ⟨hxq, hxp⟩ (hg x)
