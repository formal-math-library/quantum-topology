import Canon.Lemmas.MainEquivalence.Local.Proofs.LineBounds
import Canon.Lemmas.MainEquivalence.Local.Proofs.LocalColours
import Canon.Lemmas.MainEquivalence.Local.Proofs.StrictProducts
import Canon.Lemmas.SatakeTheory.Existence.Proofs.TwistedMaps
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.ImageFunctors
import Canon.Lemmas.SatakeTheory.Unique.Scalars.TupleScalars
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.SatakeUnits
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.UnitCrystals

/-!
# Values of Satake functors over one label

Two Satake functors agree at the trivial representation, as their values there are units on chains.
Half-twisted sheaves over one step that differ by a line have the same bounds at the trivial chains.

## Main results

* `SatakeTheory.MainEquivalence.imageFunctor_map_smul`: maps that are the identity on tuples keep
  scalars.
* `SatakeTheory.MainEquivalence.exists_iso_unit`: values at the trivial representation.
* `SatakeTheory.MainEquivalence.sheafClass_colourCrystal_of_iso`: classes of half-twisted sheaves.
* `SatakeTheory.MainEquivalence.triviallyCoconnective_shift_of_line`: bounds at the trivial chains.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet
  DerivedGeometry LanglandsTheory InfinityCat Simplicial
open DerivedGeometry.Prestack (sheafClass pullbackClass sheafClass_eq_iff)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.CrystalPoint (dgPoint)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.LocalHecke
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {A : Type u} [CommRing A] [HopfAlgebra k A]
  {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X BG))}
  {S S' : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  (hP : HasTuples (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))))

/-- **Maps that are the identity on tuples keep scalars.** -/
theorem imageFunctor_map_smul [Quasicategory (localHeckeSheaves k H X)]
    (hS : IsIdentityOnTuples S)
    (hΦ : PreservesValuesAndColimits (representationFamily.proj X BG)
      (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) (S ≫ (automorphicFamily k H X).ι))
    (hRl : ∀ V (c : k), R.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c)
    (V : FDComod.{u, u} k A) (c : k) :
    (imageFunctor hq hP R hΦ).toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c := by
  have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X BG
  have := hr.1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  exact (congrArg (mapHo (S ≫ (automorphicFamily k H X).ι)).map (hRl V c)).trans
    (map_scalarMap _ _ _ hP hΦ.choose (keepsAt_of_preservesValuesAndColimits hr hq hΦ) hS
      (R.obj_toFunctor V) c)

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)

section Unit

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)}
  {η : classifyingPoints k A ⟶ BG.obj} (hS : IsSatakeMap P Pd η S) (hη : IsClassifyingStack k A η)
  (hR : ∀ V : FDComod.{u, u} k A, ∃ v : (representationFamily X BG) _⦋0⦌,
    R.toFunctor.obj V = HomotopyCategory.mk v ∧
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)

include hq hL hH hη hR hS in
/-- **Two Satake functors agree at the trivial representation.** -/
theorem exists_iso_unit (hS' : IsSatakeMap P Pd η S') :
    ∃ i : (mapHo (S ≫ (automorphicFamily k H X).ι)).obj (R.toFunctor.obj (𝟙_ _)) ≅
      (mapHo (S' ≫ (automorphicFamily k H X).ι)).obj (R.toFunctor.obj (𝟙_ _)),
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom := by
  have hA₀ : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)
  have := hA₀.1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hQ := hasTuples_automorphicFamily hH hA₀
  let y := (imageFunctor hA₀ hQ R hS.1).toFiber.obj (𝟙_ _)
  let y' := (imageFunctor hA₀ hQ R hS'.1).toFiber.obj (𝟙_ _)
  have h : IsChainUnit hL hH ((stepCrystals hL).obj y).as.as :=
    isChainUnit_satake hL hH hS.hasSatakeValues hη hR
  have h' : IsChainUnit hL hH ((stepCrystals hL).obj y').as.as :=
    isChainUnit_satake hL hH hS'.hasSatakeValues hη hR
  obtain ⟨e⟩ := nonempty_iso_of_isChainUnit h h' (negatedSteps_stepCrystals hL hH y)
    (negatedSteps_stepCrystals hL hH y')
  let i := (stepCrystals hL).preimageIso e
  exact ⟨(mapHo (automorphicFamily k H X).ι).mapIso (Functor.Fiber.fiberInclusion.mapIso i),
    Hecke.isHomLift_map (mapHomotopyCategory_comp_indexFunctor _ _) i.hom.2⟩

end Unit

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
  (automorphicPoints.toAlgebras k H X))]

section Classes

variable {B C : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
  (automorphicPoints.toAlgebras k H X) (steps 1))}

/-- The class of the crystal of a half-twisted sheaf over one step. -/
theorem sheafClass_colourCrystal_of_iso [InnerFibration (automorphicFamily.proj k H X)]
    (y : (twistedIndex k H X).Fiber (steps 1))
    (i : (mapHo (automorphicFamily k H X).ι).obj y.1 ≅ ((localRealisation hL hH hq).incl _).obj B)
    (hi : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) :
    sheafClass ((colourCrystal hL hH (steps 1) (0 : Fin 1)).app _ B.as.as) =
      sheafClass ((stepCrystals hL).obj y).as.as := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨M, rfl⟩ := HomotopyCategory.mk_surjective y
  let x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (steps 1)) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨M.1, (vertex_mem_fibre_iff _ _ _).2
      (nerveEquiv.injective (hy.trans (Equiv.apply_symm_apply _ _).symm))⟩
  refine Eq.trans ?_ ((sheafClass_colourCrystal_eq hL hH (M := M) (x := x) rfl hy
    (0 : Fin 1)).trans (sheafClass_stepCrystals hL ⟨_, hy⟩).symm)
  let D : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) (steps 1)) := hoObj x
  have key (i : ((localRealisation hL hH hq).incl _).obj D ≅
      ((localRealisation hL hH hq).incl _).obj B) (hi : (indexFunctor (sheafFamily.proj
        (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))).IsHomLift
          (𝟙 (steps 1)) i.hom) : Nonempty (D ≅ B) := by
    have := (localRealisation hL hH hq).isHomLift (𝟙 D)
    exact ⟨((localRealisation hL hH hq).exists_iso_of_isStronglyCocartesian (A := D)
      (((localRealisation hL hH hq).incl (steps 1)).map (𝟙 D)) (.of_isIso _ (𝟙 (steps 1)) _) i.hom
        (.of_isIso _ _ _)).choose⟩
  obtain ⟨e⟩ := key i hi
  exact sheafClass_eq_iff.2
    ⟨(hoFunctor.map (colourCrystal hL hH (steps 1) (0 : Fin 1))).toFunctor.mapIso e.symm⟩

variable {hL hH}

/-- Sheaves over one step that differ by a line have the same bounds at the trivial chains. -/
theorem triviallyCoconnective_shift_of_line {Z : Prestack k}
    (g : (localFibre hL (colourIdentity (steps.{u + 1} 1) (0 : Fin 1))).deRham ⟶ Z)
    (l : (Tori.connectiveClasses Z)ˣ)
    (h : sheafClass ((colourCrystal hL hH (steps 1) (0 : Fin 1)).app _ B.as.as) =
      pullbackClass g l.val.1 *
        sheafClass ((colourCrystal hL hH (steps 1) (0 : Fin 1)).app _ C.as.as))
    (hC : triviallyCoconnective hL hH (steps 1) (0 : Fin 1) (C⟦(1 : ℤ)⟧)) :
    triviallyCoconnective hL hH (steps 1) (0 : Fin 1) (B⟦(1 : ℤ)⟧) := by
  refine triviallyCoconnective_shift_iff.2 fun w hw n hn => ?_
  have hC := triviallyCoconnective_shift_iff.1 hC w hw
  let T := trivialCrystalHo hL hH (steps 1) (0 : Fin 1)
  let t := ClassicalPrestack.deRhamMap
    (trivialFibre hL hH (colourIdentity (steps.{u + 1} 1) (0 : Fin 1)))
  let ψ : Tori.connectiveClasses Z →* Tori.connectiveClasses (ClassicalPrestack.ofFunctor
      (colourTuples X ((steps.{u + 1} 1).colour (0 : Fin 1)))).deRham :=
    ((pullbackClass (t ≫ g)).comp (Tori.connectiveClasses Z).subtype).codRestrict _
      fun x => Tori.pullbackClass_mem_connectiveClasses (t ≫ g) x.2
  exact homologyVanishes_of_line (M := T.obj B) (N := T.obj C) (Units.map ψ l)
    ((Prestack.pullbackClass_sheafClass t _).symm.trans ((congrArg _ h).trans
      ((map_mul _ _ _).trans (congrArg₂ (· * ·) (Prestack.pullbackClass_pullbackClass t g _)
        (Prestack.pullbackClass_sheafClass t _))))) fun m hm => hC m (by lia)

end Classes

end SatakeTheory.MainEquivalence
