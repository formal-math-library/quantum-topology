import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.CentralAlgebra
import Canon.Published3.TensorCat.CentrePairing

/-!
# Pairs of central objects in a product of tensor categories

Central objects `z` of `C` and `w` of `D` give a central object `z ⊠ w` of a product of the tensor
categories `C` and `D`.  The functor of the proofs and the official one are equal.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor

namespace Published3.Links.CentrePairing

attribute [local instance] pairBraiding

variable {k : Type u} [Field k]

/-- Functors to the centre over one functor are equal when their half-braidings are. -/
theorem liftFunctor_congr {P M : Type*} [Category* P] [Category* M] [MonoidalCategory M] {G : P ⥤ M}
    {b b' : ∀ p, HalfBraiding (G.obj p)} (h : b = b')
    (hb : ∀ {p q : P} (f : p ⟶ q) (U : M),
      G.map f ▷ U ≫ ((b q).β U).hom = ((b p).β U).hom ≫ U ◁ G.map f)
    (hb' : ∀ {p q : P} (f : p ⟶ q) (U : M),
      G.map f ▷ U ≫ ((b' q).β U).hom = ((b' p).β U).hom ≫ U ◁ G.map f) :
    Center.liftFunctor G b hb = Center.liftFunctor G b' hb' := by
  subst h
  rfl

/-- Half-braidings in a product of tensor categories are equal when they are on pairs. -/
theorem halfBraiding_ext {C D E : PrTensor.TensCat k} (T : PrTensor.TensCat.Product C D E)
    {z : E.carrier} {h h' : HalfBraiding z}
    (e : ∀ y, (h.β (T.functor.obj y)).hom = (h'.β (T.functor.obj y)).hom) : h = h' := by
  have key : h.β = h'.β := funext fun q => Iso.ext (by
    have := T.comm_of_app h h' (𝟙 z) (fun y => by simp [e]) q
    simpa using this.symm)
  cases h
  cases h'
  cases key
  rfl

end Published3.Links.CentrePairing

open Canon BraidedDualizability Bridge PrTensor

namespace Published3.Links.CentrePairing

attribute [local instance] pairBraiding

variable {k : Type u} [Field k]

/-- **Pairs of central objects.**  Over a field, the functor `(z, w) ↦ z ⊠ w` of the proofs is the
official one. -/
theorem centerPairing_eq {C D E : PrTensor.TensCat k}
    (X : Canon.TensorCatProduct (PrTensorCells.tens C) (PrTensorCells.tens D)
      (PrTensorCells.tens E)) :
    X.centerPairing = (Published3.centrePairing (tensProductBack X)).toFunctor := by
  let T : PrTensor.TensCat.Product _ _ _ := tensProductBack X
  refine liftFunctor_congr
    (G := (Center.forget C.carrier).prod (Center.forget D.carrier) ⋙ T.functor)
    (b := fun Z => (X.centerPairing.obj Z).2) (funext fun Z => halfBraiding_ext T fun y => ?_)
    (fun f => (X.centerPairing.map f).comm) fun f => ((boxFunctor T).map f).comm
  exact (X.centerPairing_β Z.1 Z.2 y).trans (congrArg Iso.hom (boxHalfBraiding_app T Z y)).symm

end Published3.Links.CentrePairing
