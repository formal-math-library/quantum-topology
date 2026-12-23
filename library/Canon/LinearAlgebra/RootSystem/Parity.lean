import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.IsValuedIn


noncomputable section

namespace RootPairing
variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]

abbrev DualCenterCharacters (P : RootDatum ι M N) := N ⧸ P.corootSpan ℤ

namespace Base
variable {P : RootDatum ι M N} (b : P.Base)

open Classical in
def twoRho : M := ∑ i ∈ Finset.univ.filter b.IsPos, P.root i

def parity : N →ₗ[ℤ] ZMod 2 :=
  (Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ P.toLinearMap b.twoRho

end Base
end RootPairing
