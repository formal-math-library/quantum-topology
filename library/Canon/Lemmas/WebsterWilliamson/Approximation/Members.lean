import Canon.Lemmas.CategoryTheory.Adjunction.IsoUnit
import Canon.Lemmas.Supplements.WebsterWilliamson.LimitCohomology.FiniteSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.DirectImage
import Canon.Lemmas.WebsterWilliamson.Approximation.AcyclicObjects
import Canon.Lemmas.WebsterWilliamson.Approximation.SystemAdjunction

/-!
# Direct images of projective systems and of their members

The direct image of a projective system of sheaves under a smooth map consists of the direct images
of its members, and the same holds for the higher direct images. So a system has the maps of its
inverse image up to degree `n`, if the members have no higher direct images up to this degree.

## Main definitions

* `WebsterWilliamson.Weil.memberSheaf S F R m`: the `m`-th sheaf of a system.
* `WebsterWilliamson.Weil.directImage hφ adj`: the direct image of a system.

## Main results

* `WebsterWilliamson.isFullUpTo_adicInverseImage`
-/

open CategoryTheory DerivedCategory Functor Limits FurtherNotions.WebsterWilliamson
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k]

/-- The `m`-th sheaf of a system of Weil sheaves. -/
abbrev Weil.memberSheaf (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (m : ℕ) :
    WeilSystem S F R ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) :=
  WeilModule.member S F R m ⋙ WeilModule.forget S F R

variable {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {φ : Map S T} (hφ : φ.IsSmooth)

section

variable {R : Type} [CommRing R] {G : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤
    Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} R)} (adj : sheafInverseImage F hφ R ⊣ G)

/-- The direct images of the members of a system form a system. -/
def Weil.directImage : WeilSystem S F R ⥤ WeilSystem T F R :=
  mapSystem G (adjointConj adj
    (inverseImageConj F hφ R (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm))

/-- The direct image of systems is right adjoint to the inverse image. -/
def Weil.directImageAdjunction : Weil.inverseImage F hφ R ⊣ directImage hφ adj :=
  mapSystemAdjunction adj _

/-- The unit of the direct image of a system is an isomorphism, if the units of its members are. -/
theorem isIso_unit_directImageAdjunction {V : WeilSystem T F R}
    (h : ∀ m, IsIso (adj.unit.app ((memberSheaf T F R m).obj V))) :
    IsIso ((directImageAdjunction hφ adj).unit.app V) := by
  have : IsIso ((forgetSystem T F R).map ((directImageAdjunction hφ adj).unit.app V)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun m ↦ h m.unop
  exact isIso_of_reflects_iso _ (forgetSystem T F R)

variable [G.Additive] [HasDerivedCategory (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))]
  [HasDerivedCategory (Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} R))]

include adj in
/-- A higher direct image of a complex of systems vanishes, if those of its members do. -/
theorem isZero_homology_directImage {K : Plus (WeilSystem S F R)} {j : ℤ}
    (h : ∀ m, IsZero ((Plus.homologyFunctor _ j).obj
      (G.rightDerivedFunctorPlus.obj ((memberSheaf S F R m).mapDerivedPlus.obj K)))) :
    IsZero ((Plus.homologyFunctor _ j).obj
      ((Weil.inverseImage F hφ R).rightAdjoint.rightDerivedFunctorPlus.obj K)) := by
  have := adj.rightAdjoint_preservesLimits
  let H := (Plus.homologyFunctor _ j).obj
    ((Weil.inverseImage F hφ R).rightAdjoint.rightDerivedFunctorPlus.obj K)
  have hm (m : ℕ) : IsZero ((memberSheaf T F R m).obj H) := by
    obtain ⟨e⟩ := nonempty_rightDerived_mapDerivedPlus_iso (T' := memberSheaf T F R m)
      (T := memberSheaf S F R m) (G := (Weil.inverseImage F hφ R).rightAdjoint) (G' := G)
      (isoWhiskerRight ((Adjunction.ofIsLeftAdjoint _).rightAdjointUniq
        (directImageAdjunction hφ adj)) _) fun X _ ↦
          WeilModule.injective_forget_obj (WeilModule.injective_member X m).1
    exact ((h m).of_iso ((Plus.homologyFunctor _ j).mapIso (e.app K))).of_iso
      (((memberSheaf T F R m).mapDerivedPlusHomologyIso j).symm.app _)
  have h₀ : IsZero ((forgetSystem T F R).obj H) := (Functor.isZero_iff _).2 fun m ↦ hm m.unop
  exact (IsZero.iff_id_eq_zero _).2 ((forgetSystem T F R).map_injective (h₀.eq_of_src _ _))

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  {G : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (IntegerRing E)) ⥤
    Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} (IntegerRing E))}
  (adj : sheafInverseImage F hφ (IntegerRing E) ⊣ G) {V : Adic.ModuleSystem T F E}
  (h : ∀ m, IsIso (adj.unit.app ((memberSheaf T F _ m).obj V.obj)))

include h

/-- The unit of the direct image of `ℓ`-adic systems is an isomorphism at a system, if the units are
isomorphisms at its members. -/
theorem isIso_unit_adicInverseImage :
    IsIso ((Adjunction.ofIsLeftAdjoint (adicInverseImage F hφ E)).unit.app V) :=
  Adjunction.isIso_unit_app_of_fullyFaithful _ (directImageAdjunction hφ adj)
    (T := adicι T F E) (U := adicι S F E) (.refl _) (isIso_unit_directImageAdjunction hφ adj h)

/-- Let the members of a system have no higher direct images up to degree `n`. Then the inverse
image is fully faithful for maps to the system up to degree `n`. -/
theorem isFullUpTo_adicInverseImage [G.Additive]
    [HasDerivedCategory (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (IntegerRing E)))]
    [HasDerivedCategory (Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} (IntegerRing E)))] {n : ℕ}
    (h' : ∀ (m : ℕ) (j : ℤ), 0 < j → j ≤ n → IsZero ((Plus.homologyFunctor _ j).obj
      (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor _ 0).obj
        ((sheafInverseImage F hφ _).obj ((memberSheaf T F _ m).obj V.obj)))))) :
    Plus.TStructure.t.IsFullUpTo (adicInverseImage F hφ E).mapDerivedPlus n
      ((Plus.singleFunctor _ 0).obj V) := by
  refine isFullUpTo_singleFunctor _ (isIso_unit_adicInverseImage hφ adj h) fun j hj hj' ↦ ?_
  obtain ⟨e⟩ := nonempty_derivedDirectImage_iso F hφ E
  refine (isZero_homology_mapDerivedPlus_iff (adicι T F E) j).1 (IsZero.of_iso
    (isZero_homology_directImage hφ adj fun m ↦ (h' m j hj hj').of_iso
      ((Plus.homologyFunctor _ j).mapIso (G.rightDerivedFunctorPlus.mapIso ?_)))
    ((Plus.homologyFunctor _ j).mapIso (e.app _)))
  exact (memberSheaf S F _ m).mapDerivedPlus.mapIso ((singlePlusIso (adicι S F E)).app _) ≪≫
    (singlePlusIso (memberSheaf S F _ m)).app _

end WebsterWilliamson
