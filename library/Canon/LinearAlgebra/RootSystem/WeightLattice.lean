import Canon.RepresentationTheory.Lie.ParabolicWeights
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank


noncomputable section

namespace RootPairing

variable {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

def coweightLattice : Submodule ℤ N := P.flip.weightLattice

end RootPairing

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

def dominantWeightMonoid : AddSubmonoid M := P.dominantWeights b.support

def dominantCoweights : AddSubmonoid N := b.flip.dominantWeightMonoid

end RootPairing.Base

namespace LieModule

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

def weightMultiplicity (μ : Module.Dual R L) : ℕ := Module.finrank R (weightSpace M μ)

end LieModule
