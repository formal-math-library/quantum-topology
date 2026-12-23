import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Defs
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The Azumaya locus

For an algebra `A` over a commutative ring `B`, in practice its centre or a central subalgebra,
the Azumaya locus is the set of maximal ideals of `B` at which the localisation of `A` is an
Azumaya algebra.
-/

open scoped TensorProduct

namespace Canon

variable (B A : Type*) [CommRing B] [Ring A] [Algebra B A]

/-- The Azumaya locus of a `B`-algebra `A`: the maximal ideals `m` of `B` for which the
localisation `B_m ⊗[B] A` is an Azumaya algebra over the local ring `B_m`.



-/
def azumayaLocus : Set (MaximalSpectrum B) :=
  {m | IsAzumaya (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal ⊗[B] A)}

variable {B A}

/-- Membership in the Azumaya locus. -/
theorem mem_azumayaLocus {m : MaximalSpectrum B} :
    m ∈ azumayaLocus B A ↔
      IsAzumaya (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal ⊗[B] A) :=
  Iff.rfl

end Canon
