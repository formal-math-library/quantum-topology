import Canon.LanglandsStatement.VacuumCoefficient.Statements
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.Covectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ValuesAtPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HalfTwistedIntegral
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Basic
import Canon.Lemmas.SatakeTheory.Tori.Characters.Entries

/-!
# Covectors of half-twisted crystals on which a ring acts
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
open ClassicalLanglands HopfAlgebra LanglandsStatement DerivedGeometry InfinityCat SSet
open DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

section Covectors

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Y : ClassicalPrestack k} {F : StableHomotopy (isStableCategory_qcoh Y.deRham)}
  {K : Type u} [CommRing K] [Algebra k K]

/-- A covector at a point with values in an algebraically closed field belongs to the characteristic
variety of a crystal on which a ring acts. -/
def IsCovectorOf (α : K →ₐ[k] End F) {x : Y.obj} (ξ : Covector x) : Prop :=
  ∃ hx : IsField (Y.p.obj x), letI := hx.toField
    IsAlgClosed (Y.p.obj x) ∧ ∃ χ : K →ₐ[k] Y.p.obj x, Joint.IsCharacteristic α χ ξ

variable {W : ClassicalPrestack k} (L : StackLine W) (T : ClassicalPrestack k)

/-- Half-twisted crystals as crystals on the gerbe. -/
abbrev onGerbe :
    HoHalfTwisted L ⥤ StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) :=
  StableHomotopy.map _ _ (halfTwisted L).ι

/-- Half-twisted crystals with a parameter as crystals on the product of the gerbe. -/
abbrev onGerbeProd : HoHalfTwistedProd L T ⥤
    StableHomotopy (isStableCategory_qcoh ((squareRootGerbe L).prod T).deRham) :=
  StableHomotopy.map _ _ (halfTwistedProd L T).ι

variable {L T} {N : HoHalfTwisted L} (α : K →ₐ[k] End ((onGerbe L).obj N))
  (V : HoHalfTwisted L ⥤ HoHalfTwistedProd L T)

/-- **(EIG)** The covectors of the value of a functor at a crystal with an action of a ring are
constant along the parameters, and those of the crystal along the bundles. -/
def HasConstantCovectors : Prop :=
  ∀ β : K →ₐ[k] End ((onGerbeProd L T).obj (V.obj N)),
    (∀ a, ∃ f : N ⟶ N, (onGerbe L).map f = α a ∧ (onGerbeProd L T).map (V.map f) = β a) →
      ∀ ⦃x : ((squareRootGerbe L).prod T).obj⦄ (ζ : Covector x), IsCovectorOf β ζ →
        ∃ ξ : Covector x.fst, IsCovectorOf α ξ ∧ ∀ ⦃w : ((squareRootGerbe L).prod T).obj⦄
          (g : w ⟶ x) (D : tangentVectors ((squareRootGerbe L).p.map g.fst).hom),
            ζ.toFun g D = ξ.toFun g.fst D

end Covectors

end SatakeTheory.MainEquivalence

end
