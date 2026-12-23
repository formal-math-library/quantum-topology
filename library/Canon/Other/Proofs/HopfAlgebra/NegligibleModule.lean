import Canon.Other.Proofs.HopfAlgebra.QuantumTrace

/-!
# Negligible modules
-/

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- A module is negligible when every endomorphism of it has quantum trace zero.


-/
def IsNegligibleModule {g : H} (hg : IsPivotalElement k g) (M : Type*) [AddCommGroup M]
    [Module k M] [Module H M] [IsScalarTower k H M] [Module.Free k M] [Module.Finite k M] : Prop :=
  ∀ f : Module.End H M, quantumTrace hg f = 0

end Canon
