/-
The comodules of `O_q(SL_n)` as representations of the restricted quantum group of type A.
-/
import Canon.Lemmas.Hopf.FRT.ComoduleFunctor
import Canon.Lemmas.VerlindeSL.TiltingModules.Separation

/-!
# Comodules as representations

Let `q` be a complex unit.  Through the pairing of `O_q(SL_(n+1))` with the restricted quantum group
of type `A_n` at `q`, every comodule of `O_q(SL_(n+1))` is a representation of the quantum group.

* `VerlindeSL.toRep q n`: this functor.  It is linear, monoidal and fully faithful for every `q`.
-/

open CategoryTheory MonoidalCategory QuantumGroup

noncomputable section

namespace VerlindeSL

/-- The functor from the comodules of `O_q(SL_(n+1))` to the representations of the restricted
quantum group of type `A_n` at `q`. -/
def toRep (q : ℂˣ) (n : ℕ) : FDComod ℂ (OqSL ℂ q (n + 1)).1 ⥤
    Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q) :=
  (TypeAVector.isDualPairing_pairing q).functor ⟨OqSL.coalgebra_comul_x, OqSL.coalgebra_counit_x⟩
    OqSL.adjoin_range_x

variable {q : ℂˣ} {n : ℕ}

instance additive_toRep : (toRep q n).Additive := Bialgebra.FRT.IsDualPairing.additive_functor ..

instance linear_toRep : (toRep q n).Linear ℂ := Bialgebra.FRT.IsDualPairing.linear_functor ..

instance faithful_toRep : (toRep q n).Faithful := Bialgebra.FRT.IsDualPairing.faithful_functor ..

instance monoidal_toRep : (toRep q n).Monoidal := Bialgebra.FRT.IsDualPairing.monoidal_functor ..

instance full_toRep : (toRep q n).Full :=
  Bialgebra.FRT.IsDualPairing.full_functor _ _ _ fun _ _ h =>
    TypeAVector.toFunctional_injective (WithConv.ext h)

end VerlindeSL
