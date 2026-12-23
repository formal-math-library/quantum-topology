import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DifferentialFrame.TransferKoszul
import Canon.Lemmas.SatakeTheory.RankOne.RingTheory.Filtered.ExtTop

/-!
# Extensions of a holonomic module by a transfer module

For a holonomic module `M` over the source of a map in coordinates and the transfer module `T` of
the map, the extensions of `M` by `T` are finitely generated over the operators of the target,
which act on `T` from the right, and vanish above the dimension of the source: they are the direct
image of the dual of `M`.
-/

noncomputable section

open CategoryTheory Limits Abelian

universe w u

namespace SatakeTheory.RankOne.DifferentialFrame

variable {D E T : Type u} [Ring D] [Ring E] [AddCommGroup T] [Module D T] [Module E T]
  [SMulCommClass E D T] [SMulCommClass D E T]

variable (D T) in
/-- The action of an operator of the target on the transfer module, as a map of modules. -/
def transferAction (s : E) : ModuleCat.of D T ⟶ ModuleCat.of D T :=
  ModuleCat.ofHom (DistribSMul.toLinearMap D T s)

end SatakeTheory.RankOne.DifferentialFrame

end
