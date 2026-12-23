import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Localization.AtPrime.Basic

namespace Ideal

variable {A : Type*} [CommRing A]

/-- A prime ideal `p` of the domain `A` (an order of a number field) is *nonsingular* (a regular
point of `Spec A`) if the local ring `A_p` is a discrete valuation ring. For an order and a
nonzero prime this is equivalent to `dim_{A/p} p/p² = 1`; the zero prime is never nonsingular.
See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), p. 227, unnumbered.
Catalogue: nt-def-regular-nonsingular-local-ring-point. -/
def IsNonsingular [IsDomain A] (p : Ideal A) [p.IsPrime] : Prop :=
  IsDiscreteValuationRing (Localization.AtPrime p)

/-- A prime ideal `p` of `A` (an order of a number field) is a *plane singularity* if the
`A/p`-vector space `p/p²` has dimension `2`. The zero prime is never a plane singularity
(`0/0² = 0`).
See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), p. 227, unnumbered.
Catalogue: nt-def-plane-singularity. -/
def IsPlaneSingularity (p : Ideal A) [p.IsPrime] : Prop :=
  Module.finrank (A ⧸ p) p.Cotangent = 2

end Ideal

namespace FractionalIdeal

variable {R : Type*} [CommRing R] {S : Submonoid R} {P : Type*} [CommRing P] [Algebra R P]

/-- The *multiplier ring* (ring of multipliers) `R_a = {β ∈ K : βa ⊆ a}` of a fractional ideal
`a` of `R` in `P` (for Lenstra, of an order `A` in its number field `K`): an `R`-subalgebra of
`P`. Its underlying set is Mathlib's submodule quotient `a / a`
(`Submodule.mem_div_iff_forall_mul_mem`), which contains `1` and is closed under products. For a
nonzero fractional ideal of an order it is again an order containing `A`; for `a = 0` it is the
whole of `P`.
See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), p. 228, unnumbered.
Catalogue: nt-def-multiplier-ring. -/
def multiplierRing (I : FractionalIdeal S P) : Subalgebra R P :=
  ((I : Submodule R P) / I).toSubalgebra
    (Submodule.mem_div_iff_forall_mul_mem.mpr fun y hy => (one_mul y).symm ▸ hy)
    fun _ _ ha hb => Submodule.mem_div_iff_forall_mul_mem.mpr fun y hy =>
      (mul_assoc _ _ y).symm ▸ ha _ (hb y hy)

end FractionalIdeal

namespace Ring

variable (A : Type*) [CommRing A] [IsDomain A]

/-- The domain `A` (an order of a number field) is *nonsingular at* the integer `q` (positive in
the source) if every prime ideal of `A` containing `q` is nonsingular. Every domain is
nonsingular at `q = 1` (no prime contains `1`) and none is nonsingular at `q = 0` (the zero prime
contains `0`).
See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), p. 229, unnumbered.
Catalogue: nt-def-order-nonsingular-at-an-integer-q. -/
def IsNonsingularAt (q : ℕ) : Prop :=
  ∀ (p : Ideal A) [p.IsPrime], (q : A) ∈ p → p.IsNonsingular

end Ring
