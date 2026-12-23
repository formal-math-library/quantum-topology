import Canon.Lemmas.MainEquivalence.FacedProducts.Proofs.LoopProducts
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.KernelStrata
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.SatakeFactors

/-!
# Satake functors constructed from the Satake category

The systems of the Satake category give half-twisted sheaves on the local Hecke spaces over one
label.  A Satake functor is *constructed* if its values at representations are those of a functor of
one label of this form.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ConstructedSatake`: a constructed Satake functor.
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsTheory MainEquivalence SatakeTheory.OneLabel
open ClassicalLanglands (pushforwardDModule)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (𝒜 : HalfFormAtlas X) (F₀ : AdjointForm k H)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  (E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (CrystalPoint.schemePrestack Y.obj))
  (P : HopfAlgebra.BorelTorus k H Λ) (Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ))
  {W : Prestack k} (η : classifyingPoints k A ⟶ W.obj)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- A **Satake functor constructed from the Satake category**: its values at representations are
those of a rigid commutative functor of one label, which takes them to systems of the Satake
category and these to their half-twisted sheaves. -/
structure ConstructedSatake where
  /-- A realisation of the group by matrices. -/
  realisation : MatrixRealisation k H
  isSelfDual : IsSelfDual realisation
  isSum : realisation.IsSumOfIntersectionCohomologyAtLevels P
  /-- The crystals of the modules on the lattice ambients. -/
  crystals : LatticeCrystals realisation (P := realisation.IsSatakeModule P)
    (F := fun N => pushforwardDModule (realisation.ambientInclusion N k))
    fun _ _ => LanglandsSatake.isSatakeModule_pushforward realisation hH
  crystal_eq : crystals.crystal = levelCrystal realisation P E
  /-- Representations as systems of the Satake category. -/
  system : FDComod.{u, u} k A ⥤ realisation.SatakeCategory P
  isEquivalence : system.IsEquivalence
  isIntersectionCohomologySystem (l : Module.Dual ℤ Λ) (V : FDComod.{u, u} k A) : Simple V →
    Pd.IsHighestWeight V l →
      realisation.IsIntersectionCohomologySystem P l.toAddMonoidHom (system.obj V)
  exists_product : ∃ μ : (loopSpaces k H).Product (PullbackComp.sheaves k) (loopColours (system ⋙
    crystals.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k)), μ.IsUniversal
  /-- Representations as sheaves over one label. -/
  functor : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
  toFunctor_eq : functor.toFunctor = system ⋙
    crystals.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k ⋙
      stepSheaf hH 𝒜 F₀ hL
  isFullyFaithful : functor.IsFullyFaithful
  isExchanged : functor.IsExchanged
  isRigid : functor.IsRigid
  preservesFiniteCoproducts : PreservesFiniteCoproducts functor.toFiber
  map_smul (V : FDComod.{u, u} k A) (c : k) :
    functor.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c
  keepsUnitsIn (hP : HasTuples (indexFunctor (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))) :
    functor.KeepsUnitsIn (halfTwisted k H X) hP
  hasRigidJoins (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))) : OneLabelFunctor.HasRigidJoins.{u} functor
    (localStrata hL hH hq).realisation (halfTwisted k H X)
  /-- The Satake functor. -/
  map : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})
  isSatakeMap : IsSatakeMap P Pd η map
  exists_iso {V : FDComod.{u, u} k A} {v} :
    IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v →
      ∃ i : functor.toFunctor.obj V ≅
          (mapHo (map ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v),
        (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom

end SatakeTheory.MainEquivalence

end
