import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.SharedLemmas.Switch.LieQuantization.QuantizedEnveloping

/-!
# Quantisation of Lie bialgebras by Drinfel'd series

The existence of a quantisation of every Lie bialgebra over a field of characteristic zero, from a
Drinfel'd series in the sense of `Associator.IsDrinfeldSeries`.
-/

universe u v

namespace LieBialgebra

/-- Proof of `LieBialgebra.exists_isQuantization`.

Route: a Drinfel'd series exists by `Associator.exists_isDrinfeldAssociator_one_of_algebra`. It
deforms the category of dimodules to the braided category `SharedLemmas.SeriesDimod`, in which `U(g)`
is a cocommutative comonoid. The coinvariants form a braided oplax functor adapted to it, after
Ševera, so the coinvariants of `U(g) ⊗ U(g)` are a bimonoid; read on `U(g)` it is the quantisation,
by `SharedLemmas.SeriesDimod.exists_isQuantization`. No finiteness of `g` is used. -/
theorem exists_isQuantization_switched (k : Type u) [Field k] [CharZero k] (g : Type v) [LieRing g]
    [LieAlgebra k g] (B : LieBialgebra k g) : ∃ A : QUEAlgebra k g, A.IsQuantization B.cobracket :=
  have ⟨_, hΦ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra k
  SharedLemmas.SeriesDimod.exists_isQuantization B hΦ

end LieBialgebra
