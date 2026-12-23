import Canon.CategoryTheory.Monoidal.Braided.Centered
import Canon.Lemmas.Checks.PrTensor.CentralFunctor
import Canon.Lemmas.PrTensor.PrCells

/-!
# Central algebras over a pair and central structures over the product

`PrTensor.CentralAlg A B` has a functor of two variables from `A` and the reverse of `B` to the
Drinfeld centre, `CategoryTheory.Pr.CentralAlgebraStructure` a functor of one variable.  The first
notion is the second one for the Deligne–Kelly product `Q` of `A` and the reverse of `B`.

## Main definitions and results

* `SharedLemmasB.centralAlgOfStructure`: a central structure over `Q` gives a central algebra.
* `SharedLemmasB.exists_centralAlgebraStructure`: every central algebra comes from one.
* `SharedLemmasB.existsUnique_iso_centralAlgebraStructure`: which is unique up to one isomorphism.
-/

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas

open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SharedLemmasB

universe u

variable {k : Type u} [Field k] {A B Q : BrTensCat k} (P : BrTensCat.Product A B.bop Q)
  {T : TensCat k}

/-- The braiding of a braided tensor category, on the object of `Pr`. -/
@[instance_reducible]
def braidedToPr (Q : BrTensCat k) : BraidedCategory (toPr Q.toTensCat) := Q.braided

attribute [local instance] braidedToPr

/-- The functor of a central structure over `Q`, between the categories themselves. -/
abbrev centralFunctor (S : Pr.CentralAlgebraStructure (toPr Q.toTensCat) (toPr T)) :
    Q.carrier ⥤ Center T.carrier :=
  S.functor

/-- The functor of a central structure is cocontinuous and linear to the category under it. -/
theorem isCocontinuousLinear_centralFunctor
    (S : Pr.CentralAlgebraStructure (toPr Q.toTensCat) (toPr T)) :
    IsCocontinuousLinear k (centralFunctor S ⋙ Center.forget T.carrier) :=
  ⟨S.additive, S.linear, S.preservesColimits⟩

/-- The functor of a central structure is braided. -/
@[instance_reducible]
def braidedCentralFunctor (S : Pr.CentralAlgebraStructure (toPr Q.toTensCat) (toPr T)) :
    (centralFunctor S).Braided where
  toMonoidal := S.monoidal
  braided a b := by
    let : (centralFunctor S).Monoidal := S.monoidal
    have h : (centralFunctor S).map (β_ a b).hom = δ (centralFunctor S) a b ≫
      (β_ ((centralFunctor S).obj a) ((centralFunctor S).obj b)).hom ≫ μ (centralFunctor S) b a :=
      S.map_braiding a b
    rw [h, Functor.Monoidal.μ_δ_assoc]

/-- **A central structure over the product gives a central algebra.** Its functor of two variables
is the given one on pairs of objects. -/
def centralAlgOfStructure (S : Pr.CentralAlgebraStructure (toPr Q.toTensCat) (toPr T)) :
    CentralAlg A B :=
  letI := braidedCentralFunctor S
  Checks.centralAlgOfBraided P (centralFunctor S) (isCocontinuousLinear_centralFunctor S)

/-- **Every central algebra comes from a central structure over the product**, by a monoidal
isomorphism of the functors on pairs of objects. -/
theorem exists_centralAlgebraStructure (C : CentralAlg A B) :
    ∃ S : Pr.CentralAlgebraStructure (toPr Q.toTensCat) (toPr C.toTensCat),
      letI := braidedCentralFunctor S
      ∃ e : P.functor ⋙ centralFunctor S ≅ C.functor, NatTrans.IsMonoidal e.hom := by
  obtain ⟨G, hG, hc, e, he⟩ := Checks.exists_braided_of_centralAlg P C
  exact ⟨{ functor := G
           monoidal := hG.toMonoidal
           map_braiding := fun a b => by
             have h : μ G a b ≫ G.map (β_ a b).hom = (β_ (G.obj a) (G.obj b)).hom ≫ μ G b a :=
               hG.braided a b
             exact ((Functor.Monoidal.δ_μ_assoc G a b _).symm.trans (congrArg (δ G a b ≫ ·) h))
           additive := hc.1
           linear := hc.2.1
           preservesColimits := hc.2.2 }, e, he⟩

/-- Central structures that agree on pairs of objects are isomorphic, by exactly one isomorphism
that restricts to the given one. -/
theorem existsUnique_iso_centralAlgebraStructure
    (S S' : Pr.CentralAlgebraStructure (toPr Q.toTensCat) (toPr T))
    (e : P.functor ⋙ centralFunctor S ≅ P.functor ⋙ centralFunctor S') :
    ∃! θ : centralFunctor S ≅ centralFunctor S',
      ∀ x, θ.hom.app (P.functor.obj x) = e.hom.app x :=
  Checks.existsUnique_iso_of_restrict_iso P (isCocontinuousLinear_centralFunctor S)
    (isCocontinuousLinear_centralFunctor S') e

end SharedLemmasB
