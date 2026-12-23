import Canon.Lemmas.RingTheory.CohenMacaulay.Regular

/-!
# Extensions by the ring as modules over the opposite ring

Right multiplications make the extensions of a module by the ring a module over the opposite
ring. Along the resolution by stages the maps out of the stage `n` give all extensions of degree
`n` of the presented module, and those which factor through the free module before give zero.
-/

open CategoryTheory Limits Matrix MulOpposite

universe w v u

noncomputable section

namespace SatakeTheory.RankOne.FilteredAlgebra

variable {D : Type v} [Ring D]

/-- Right multiplication by a scalar, as an endomorphism of the ring as a left module. -/
def rightScalar (a : Dᵐᵒᵖ) : ModuleCat.of D D ⟶ ModuleCat.of D D :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton D D a.unop)

end SatakeTheory.RankOne.FilteredAlgebra
