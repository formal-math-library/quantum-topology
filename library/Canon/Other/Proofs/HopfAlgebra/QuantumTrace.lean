import Canon.Other.Proofs.HopfAlgebra.Ribbon
import Mathlib.LinearAlgebra.Trace

/-!
# Quantum trace and quantum dimension of modules over a Hopf algebra
-/

open LinearMap

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
variable {M : Type*} [AddCommGroup M] [Module k M]
  [Module H M] [IsScalarTower k H M]

/-- The quantum trace `Tr(ρ(g) ∘ f)` of an endomorphism of a finite free module, relative to a
pivotal element `g`.


-/
noncomputable def quantumTrace [Module.Free k M] [Module.Finite k M] {g : H}
    (_hg : IsPivotalElement k g) (f : Module.End H M) : k :=
  LinearMap.trace k M (Algebra.lsmul k k M g ∘ₗ f.restrictScalars k)

variable (M) in
/-- The quantum dimension: the quantum trace of the identity.


-/
noncomputable def quantumDim [Module.Free k M] [Module.Finite k M] {g : H}
    (hg : IsPivotalElement k g) : k :=
  quantumTrace hg (1 : Module.End H M)

end Canon
