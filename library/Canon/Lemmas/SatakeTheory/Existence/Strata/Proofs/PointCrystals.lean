import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.SeparateProducts
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ElementTwists
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ChainUnits
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.OperationCrystals

/-!
# Tensor products of the crystals of a sheaf

The crystals of a sheaf on the local Hecke spaces at the colours of a tuple may be read off from the
points over operations.  Over an operator the tensor product of the crystals of a half-twisted sheaf
is negated at all steps, and it is supported where one of the crystals is.

## Main definitions and results

* `SatakeTheory.mem_zeroCrystals_of_sheafClass_eq_mul`: supports of products.
* `SatakeTheory.LocalHecke.pointCrystal`: the crystal at a colour, from the points.
* `SatakeTheory.LocalHecke.negatedAtInputs_of_isPointwiseTensorOf`,
  `SatakeTheory.LocalHecke.mem_zeroCrystals_of_isPointwiseTensorOf`: tensor products.
* `SatakeTheory.LocalHecke.negatedCrystals_output`: the crystal at an output.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke Simplicial
open DerivedGeometry.Prestack (SheafClasses sheafClass QCoh)
open DerivedGeometry.ClassicalPrestack (dmodPullback)
open LanglandsTheory.Kashiwara (CutOut avoiding zeroCrystals)
open SatakeTheory.OneLabel (ZeroOver mem_zeroCrystals_iff)

namespace SatakeTheory

section General

variable {k : Type u} [Field k] [CharZero k] {T P : ClassicalPrestack k}
  (G : T.toBasedCategory ⥤ᵇ P.toBasedCategory) {S : Set P.obj} {S' : Set T.obj}

/-- **A product with a supported sheaf from another prestack is supported** over its support. -/
theorem mem_zeroCrystals_of_sheafClass_eq_mul (hS : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ S → b ∈ S)
    (hcut : CutOut P S (avoiding P S)) (hSS' : ∀ a, G.obj a ∈ S → a ∈ S')
    {D : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hD : ZeroOver (avoiding P S) (hoObj D))
    {E : (QCoh T.deRham : SSet.{u + 1}) _⦋0⦌} {c : SheafClasses T.deRham}
    (hE : sheafClass E = sheafClass ((dmodPullback G).app _ D) * c) :
    E ∈ zeroCrystals T (avoiding T S') := by
  have h := mem_zeroCrystals_avoiding (ι := Unit) (fun _ => hcut.preimage G) E
    (fun _ _ _ g ha => hS (G.map g) ha) fun _ => (mem_zeroCrystals_iff (M := hoObj E)).2
      (zeroOver_of_sheafClass_eq_mul (O := {a | G.obj a ∈ avoiding P S})
        (fun g ha => OneLabel.mem_avoiding_of_hom (G.map g) ha) hE fun y hy n =>
          (OneLabel.homologyVanishes_crystalPullback_iff G (hoObj D) y n).2 (hD _ (by
            rwa [classicalPointAt_dgPointsMap]) n))
  exact (mem_zeroCrystals_iff (M := hoObj E)).2 fun y hy =>
    (mem_zeroCrystals_iff (M := hoObj E)).1 h y fun b g hb hbS => hy b g hb (hSS' b (hbS ()))

end General

namespace LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))]

/-- The crystal at a colour, from the points over the operation. -/
abbrev pointCrystal (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card) :
    (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
      QCoh (localFibre hL (colourIdentity Y r)).deRham :=
  OperationFibre.colourCrystal (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
      (leftFibrations_localPoints hL) Y r

/-- It is the crystal at the colour. -/
theorem areNaturallyEquivalent_pointCrystal (Y : FactorisationOperad.{u + 1})
    (r : Fin Y.index.card) :
    AreNaturallyEquivalent (pointCrystal hL Y r) (colourCrystal hL hH Y r) :=
  areNaturallyEquivalent_colourSheaf_colourCrystal hL hH Y r

variable {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {c : Fin Z.index.card} {n : ℕ}
  {i : Fin n → Fin Y.index.card}
  (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c ↔ a ∈ Set.range i)

variable {x pr b t}
  (hb : IsPointwiseTensorOf (Prestack.qcohProj (localFibre hL ⟨Y, Z, f, c⟩).deRham)
    (fun j => pointCrystal hL Y (i j) ≫
      dmodPullback (localTransport hL (toInputIdentity ((h (i j)).2 ⟨j, rfl⟩)))) x pr b t)
  {A : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}

include hH hb in
/-- **The tensor product of the crystals of a half-twisted sheaf** is negated at all steps. -/
theorem negatedAtInputs_of_isPointwiseTensorOf (hi : Function.Injective i)
    (hA : IsHalfTwisted A.1) : negatedAtInputs hL ⟨Y, Z, f, c⟩ (hoObj (b.app _ A)) := by
  have := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y)
  have := (Prestack.isStableCategory_qcoh (localFibre hL ⟨Y, Z, f, c⟩).deRham).quasicategory
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily k
  have := fun U : Prestack k =>
    Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) U
  obtain ⟨x', pr', b', t', hb'⟩ := exists_isPointwiseTensorOf
    (Prestack.qcohProj (localFibre hL ⟨Y, Z, f, c⟩).deRham) fun j => colourCrystal hL hH Y (i j) ≫
      dmodPullback (localTransport hL (toInputIdentity ((h (i j)).2 ⟨j, rfl⟩)))
  obtain ⟨e⟩ := (hb'.areNaturallyEquivalent hb fun j =>
    ((areNaturallyEquivalent_pointCrystal hL hH Y (i j)).symm.comp_right _)).nonempty_iso_hoFunctor
  have hM := negatedAtInputs_of_isTensorOf hL hH h hi hA (isTensorOf_app hb' A)
  exact fun a => negatedCrystals_of_iso (e.app (hoObj A)) (hM a)

include hH hb in
/-- It is supported on the chains whose bundles agree at a step with a crystal supported there. -/
theorem mem_zeroCrystals_of_isPointwiseTensorOf {S : Set (localFibre hL ⟨Y, Z, f, c⟩).obj}
    (j : Fin n) (hS : ∀ w, (localTransport hL (toInputIdentity ((h (i j)).2 ⟨j, rfl⟩))).obj w ∈
      agreeing hL Set.univ → w ∈ S)
    (hA : ZeroOver (avoiding _ (agreeing hL Set.univ))
      (hoObj ((colourCrystal hL hH Y (i j)).app _ A))) :
    b.app _ A ∈ zeroCrystals _ (avoiding _ S) := by
  have := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y)
  have := (Prestack.isStableCategory_qcoh (localFibre hL (colourIdentity Y (i j))).deRham
    ).quasicategory
  obtain ⟨e⟩ := (areNaturallyEquivalent_pointCrystal hL hH Y (i j)).nonempty_iso_hoFunctor
  exact mem_zeroCrystals_of_sheafClass_eq_mul (localTransport hL (toInputIdentity
    ((h (i j)).2 ⟨j, rfl⟩))) (fun g => mem_agreeing_of_hom hL g) (cutOut_agreeing hL Set.univ) hS
      (hA.of_iso (e.app (hoObj A)).symm) ((sheafClass_eq_prod hb A).trans
        (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm)

variable {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) Z)}

include hH in
/-- **The crystal of a half-twisted sheaf at an output** is negated at all steps. -/
theorem negatedCrystals_output (hA : halfTwisted k H X ((fibreHo (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) Z).obj A))
    {a : Fin Y.index.card} (ha : (Y.colour a).isHecke = true)
    (hac : InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c) :
    negatedCrystals ((localFibre hL ⟨Y, Z, f, c⟩).hoCentre (inputCentre (ρ := ⟨Y, Z, f, c⟩) hL ha))
      ((transportPullbackHo hL (toOutputIdentity c f)).obj
        (hoObj ((pointCrystal hL Z c).app _ A.as.as))) := by
  have := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Z)
  have := (Prestack.isStableCategory_qcoh (localFibre hL (colourIdentity Z c)).deRham).quasicategory
  have := (Prestack.isStableCategory_qcoh (localFibre hL ⟨Y, Z, f, c⟩).deRham).quasicategory
  obtain ⟨e⟩ := (areNaturallyEquivalent_pointCrystal hL hH Z c).nonempty_iso_hoFunctor
  have hc : (Z.colour c).isHecke = true := f.hecke_of_meets hac ha
  have h := negatedAtInputs_colourCrystal hL hH (x := A.as.as) hA c ⟨c, hc, rfl⟩
  exact negatedCrystals_hoPullback (localTransport hL (toOutputIdentity c f))
    (localTransport_map_inputCentre (ρ := ⟨Y, Z, f, c⟩) hL ha (toOutputIdentity c f) hc hac)
      (negatedCrystals_of_iso (e.app (hoObj A.as.as)).symm h)

end LocalHecke

end SatakeTheory

end
