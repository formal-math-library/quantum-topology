import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.CrystalClasses

/-!
# Half-twisted sheaves over one step as crystals

Half-twisted sheaves over one step are crystals on the chains of one step, with the same maps.

## Main definitions and results

* `SatakeTheory.LocalHecke.stepCrystals`: the crystal of a half-twisted sheaf over one step.
* `SatakeTheory.LocalHecke.sheafClass_stepCrystals`: its class.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits DerivedGeometry DerivedGeometry.Prestack
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity)

noncomputable section

/-- The fibre of a functor is equivalent to a model of it. -/
theorem CategoryTheory.Functor.IsFibreModel.exists_inverse {𝒮 𝒳 A : Type*} [Category* 𝒮]
    [Category* 𝒳] [Category* A] {π : 𝒳 ⥤ 𝒮} {R : 𝒮} {ι : A ⥤ 𝒳} (h : π.IsFibreModel R ι) :
    ∃ Ψ : π.Fiber R ⥤ A, Ψ.Full ∧ Ψ.Faithful ∧
      ∀ y, ∃ e : ι.obj (Ψ.obj y) ≅ y.1, π.IsHomLift (𝟙 R) e.hom := by
  let J : A ⥤ π.Fiber R :=
    { obj a := ⟨ι.obj a, have := h.isHomLift (𝟙 a); IsHomLift.domain_eq π (𝟙 R) (ι.map (𝟙 a))⟩
      map m := ⟨ι.map m, h.isHomLift m⟩
      map_id a := Subtype.ext (ι.map_id a)
      map_comp m n := Subtype.ext (ι.map_comp m n) }
  have : J.Full := ⟨fun φ => (h.exists_map_eq φ.1 φ.2).imp fun _ e => Subtype.ext e⟩
  have : J.Faithful := ⟨fun e => h.map_injective (congrArg Subtype.val e)⟩
  have : J.EssSurj := ⟨fun y => (h.exists_obj_eq y.1 y.2).imp fun a e =>
    ⟨eqToIso (Subtype.ext e.symm)⟩⟩
  have : J.IsEquivalence := {}
  refine ⟨J.inv, inferInstance, inferInstance, fun y => ?_⟩
  let e := J.asEquivalence.counitIso.app y
  exact ⟨Fiber.fiberInclusion.mapIso e, e.hom.2⟩

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (automorphicFamily.proj k H X)]

private theorem exists_stepCrystals :
    ∃ Φ : (twistedIndex k H X).Fiber (steps 1) ⥤
        HoCrystals (localFibre hL (identity (heckeColour.{u} 0))),
      Φ.Full ∧ Φ.Faithful ∧ ∀ y, sheafClass (Φ.obj y).as.as =
        pullbackClass (chainsIso hL (identity (heckeColour.{u} 0))).hom
          (crystalClass hL y.2 (alone (heckeColour.{u} 0))) := by
  let A := (chainsIso hL (identity (heckeColour.{u} 0))).hom
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily k
  have := (isStableCategory_qcoh
    (localFibre hL (identity (heckeColour.{u} 0))).deRham).quasicategory
  have := (isStableCategory_qcoh (positionPrestack (leftFibrations_localPoints hL)
    (ComposableArrows.mk₀ (steps 1)) (alone (heckeColour.{u} 0)))).quasicategory
  have : InnerFibration (fullPartProj (ω := automorphicPoints.toOperation k H X)
      (a := automorphicPoints.toAlgebras k H X) (halfTwistedObjects k H X)) :=
    ‹InnerFibration (automorphicFamily.proj k H X)›
  obtain ⟨Ψ, _, _, hΨ⟩ := (isFibreModel_fibreHo (p := fullPartProj
    (ω := automorphicPoints.toOperation k H X) (a := automorphicPoints.toAlgebras k H X)
      (halfTwistedObjects k H X)) (steps 1)).exists_inverse
  let B : _ ⥤ hoFunctor.obj (QCoh (operationPrestack _ _ (leftFibrations_localPoints hL)
      (identity (heckeColour.{u} 0))) : SSet.{u + 1}) :=
    (hoFunctor.map (fibreSheaf (P := halfTwistedObjects k H X) (leftFibrations_localPoints hL)
      isClosedUnderEquivalences_isHalfTwisted (Z := steps 1) (alone (heckeColour.{u} 0)))).toFunctor
  obtain ⟨_, _⟩ : B.Full ∧ B.Faithful := full_and_faithful_fibreSheaf
    (P := halfTwistedObjects k H X) (leftFibrations_localPoints hL)
      isClosedUnderEquivalences_isHalfTwisted (Z := steps 1) (c := alone (heckeColour.{u} 0))
        fun _ => Subsingleton.elim (α := Fin 1) _ _
  let D := (hoFunctor.map (underlyingPullback A)).toFunctor
  have : D.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlying_pullback_of_fibrewise A
      (isPointwiseEquivalence_of_isIso _))
  have h₁ : (B ⋙ D).Full := inferInstance
  have h₂ : (B ⋙ D).Faithful := inferInstance
  refine ⟨Ψ ⋙ B ⋙ D, @Functor.Full.comp _ _ _ _ _ _ Ψ (B ⋙ D) _ h₁,
    @Functor.Faithful.comp _ _ _ _ _ _ Ψ (B ⋙ D) _ h₂, fun y => ?_⟩
  obtain ⟨e, he⟩ := hΨ y
  refine (pullbackClass_sheafClass A _).symm.trans (congrArg (pullbackClass A) ?_)
  have hv := @IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ (𝟙 (steps 1)) e.hom he
  exact (objectClass_mk (P := halfTwistedObjects k H X) (leftFibrations_localPoints hL)
    isClosedUnderEquivalences_isHalfTwisted (v := (Ψ.obj y).as.as) hv _).symm.trans
      (objectClass_eq_of_iso _ _ hv y.2 e he _)

/-- **The crystals of half-twisted sheaves over one step**, on the chains of one step. -/
def stepCrystals : (twistedIndex k H X).Fiber (steps 1) ⥤
    HoCrystals (localFibre hL (identity (heckeColour.{u} 0))) :=
  (exists_stepCrystals hL).choose

instance : (stepCrystals hL).Full := (exists_stepCrystals hL).choose_spec.1

instance : (stepCrystals hL).Faithful := (exists_stepCrystals hL).choose_spec.2.1

/-- The class of the crystal of a half-twisted sheaf. -/
theorem sheafClass_stepCrystals (y : (twistedIndex k H X).Fiber (steps 1)) :
    sheafClass ((stepCrystals hL).obj y).as.as =
      pullbackClass (chainsIso hL (identity (heckeColour.{u} 0))).hom
        (crystalClass hL y.2 (alone (heckeColour.{u} 0))) :=
  (exists_stepCrystals hL).choose_spec.2.2 y

end SatakeTheory.LocalHecke
