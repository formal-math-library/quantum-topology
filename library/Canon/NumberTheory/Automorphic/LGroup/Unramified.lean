import Canon.NumberTheory.FunctionField.WeilGroup
import Canon.NumberTheory.Automorphic.LGroup.Geometric
import Canon.NumberTheory.Automorphic.LGroup.Parameter.Basic
import Canon.LinearAlgebra.RootSystem.WeightLattice
import Canon.AlgebraicGeometry.Group.Reductive.Representation
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic


universe u w

noncomputable section

open CategoryTheory

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}

def twoRhoCharacter (k : Type*) [CommRing k] [Fintype ι] {P : RootDatum ι X Y} (b : P.Base) :
    AddMonoidAlgebra k ℤ →ₐc[k] AddMonoidAlgebra k X :=
  AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom X b.twoRho)

end RootPairing.Base

namespace HopfAlgebra.SplitReductiveGroup

open AlgebraicGeometry.AffineGroupScheme TensorProduct

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type u}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  (G : SplitReductiveGroup k H ι X Y) {V : Type u} [AddCommGroup V] [Module k V]

/-- `v` is a lowest weight vector of the representation `ρ` for the positive roots of the base `b`:
a nonzero weight vector that the root subgroups of the negative roots fix. In characteristic zero
these are the nonzero weight vectors that the root vectors of the negative roots in the Lie algebra
send to zero. -/
def IsLowestWeightVector (b : G.rootDatum.Base) (ρ : Representation (convPointsFunctor k H) V)
    (v : V) : Prop :=
  v ≠ 0 ∧ (∃ ν, v ∈ G.weightSpace ρ ν) ∧ ∀ i, b.IsPos i → ∀ u : H →ₐ[k] Polynomial k,
    IsRootHom (G.torus : H →ₐ[k] AddMonoidAlgebra k X) (-G.rootDatum.root i) u →
      ∀ (R : CommAlgCat.{u} k) (x : R), Units.val (α := Module.End R (R ⊗[k] V))
        ((ρ.app R).hom (rootPoint u x)) (1 ⊗ₜ v) = 1 ⊗ₜ v

end HopfAlgebra.SplitReductiveGroup

namespace HopfAlgebra

variable (E : Type u) [Field E] (Hv : Type u) [CommRing Hv] [HopfAlgebra E Hv]

structure LanglandsParameter (k F Fs : Type*) [Field k] [Fintype k] [Field F] [Field Fs]
    [Algebra k F] [Algebra F Fs] [Algebra k Fs] [IsScalarTower k F Fs]
    [IsAlgClosed (algebraicClosure k Fs)] [TopologicalSpace E] where
  toHom : Field.weilGroup k F Fs →* Points E Hv E
  continuous : @Continuous _ _ (TopologicalSpace.induced (fun w : Field.weilGroup k F Fs =>
      ((w : Fs ≃ₐ[F] Fs), Field.weilArithDegree k F Fs w)) inferInstance)
    (LanglandsDual.pointsTopology E Hv) toHom
  isSemisimple_frob : ∀ (B : ValuationSubring Fs) (w : Field.weilGroup k F Fs),
    B.IsGeomFrobenius (w : Fs ≃ₐ[F] Fs) →
    (∀ (i : Field.weilGroup k F Fs) (hi : (i : Fs ≃ₐ[F] Fs) ∈ B.decompositionSubgroup F),
      ⟨_, hi⟩ ∈ B.inertiaSubgroup F → toHom i = 1) →
    LanglandsDual.IsSemisimplePoint (toHom w)

structure UnramifiedParameter (W : Type*) [Group W] (d : W →* Multiplicative ℤ) where
  toHom : W →* Points E Hv E
  factors : ∃ ψ : Multiplicative ℤ →* Points E Hv E, toHom = ψ.comp d
  isSemisimple : ∀ w, LanglandsDual.IsSemisimplePoint (toHom w)

end HopfAlgebra

namespace CategoryTheory

variable (E : Type*) [Field E]

structure SatakeFunctors (E : Type w) [Field E] (RepG : Type*) [Category RepG]
    [MonoidalCategory RepG] (ω : RepG ⥤ ModuleCat.{w} E) [ω.Monoidal] (P : Type*) [Category P]
    [MonoidalCategory P] (H : P ⥤ ModuleCat.{w} E) [H.Monoidal] (P' : Type*) [Category P']
    [MonoidalCategory P'] (forget : P' ⥤ P) [forget.Monoidal] [forget.Full] [forget.Faithful]
    where
  satakeTilde : RepG ⥤ P
  [monoidal : satakeTilde.Monoidal]
  [isEquivalence : satakeTilde.IsEquivalence]
  cohomologyIso : satakeTilde ⋙ H ≅ ω
  [isMonoidal_cohomologyIso : NatTrans.IsMonoidal cohomologyIso.hom]
  satake : RepG ⥤ P'
  [monoidal' : satake.Monoidal]
  forgetIso : satake ⋙ forget ≅ satakeTilde
  [isMonoidal_forgetIso : NatTrans.IsMonoidal forgetIso.hom]

attribute [instance] SatakeFunctors.monoidal SatakeFunctors.isEquivalence SatakeFunctors.monoidal'
  SatakeFunctors.isMonoidal_cohomologyIso SatakeFunctors.isMonoidal_forgetIso

variable {E}

def wFiltration {RepG P : Type*} [Category RepG] [Category P] {ω : RepG ⥤ ModuleCat.{w} E}
    {S : RepG ⥤ P} {Ht : P ⥤ ModuleCat.{w} E} (η : S ⋙ Ht ≅ ω)
    (F : ∀ X : P, ℤ → Submodule E (Ht.obj X)) (V : RepG) (i : ℤ) : Submodule E (ω.obj V) :=
  (F (S.obj V) i).map (η.hom.app V).hom

end CategoryTheory
