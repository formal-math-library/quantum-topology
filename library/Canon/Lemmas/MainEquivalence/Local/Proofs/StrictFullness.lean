import Canon.Lemmas.MainEquivalence.Local.Proofs.LocalColours
import Canon.Lemmas.SatakeTheory.Existence.Duals.FullRigidity
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.UnitEndomorphisms
import Canon.Lemmas.SatakeTheory.Existence.Representations.SimpleMaps
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TwistedStrata
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.DegreeSheaf
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique
import Canon.Lemmas.SatakeTheory.Unique.Scalars.ScalarUnits

/-!
# Functors with strict values are fully faithful

The unit on chains is not zero and has only the scalars as endomorphisms, since both are seen at one
trivial chain.  So a functor of one label with strict values is fully faithful as soon as units can
be dropped from half-twisted sheaves.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.IsChainUnit.exists_eq_sectionScalar`: endomorphisms of units on chains.
* `SatakeTheory.MainEquivalence.HasStrictValues.isFullyFaithful`: full faithfulness.
-/

universe u v₁ u₁

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  HopfAlgebra SSet DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  InfinityCat FactorisationOperad TensorCat
open LanglandsTheory.UnitAssociative (steps)
open DerivedGeometry.Prestack (sheafClass_eq_iff pullbackClass_sheafClass sheafClass_structureSheaf)
open LanglandsStatement.FactorisationOperation (colour)
open SatakeTheory.LocalHecke
open SatakeTheory.OneLabel (Crystals crystalPullback crystalPullback_comp)
open scoped Simplicial

noncomputable section

namespace SatakeTheory

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H}

namespace IsChainUnit

variable {ρ : FactorisationOperation.{u + 1}}
  {E : (Prestack.QCoh (localFibre hL ρ).deRham : SSet.{u + 1}) _⦋0⦌} (hE : IsChainUnit hL hH E)
  (z : (colourTuples X (colour ρ)).obj (CommAlgCat.of k k))

include hE z

/-- **Units on chains** are not zero. -/
theorem not_isZero : ¬ IsZero (hoObj E) := fun h => by
  obtain ⟨e⟩ := hE.nonempty_chartCrystal_iso (x := z)
  let e' : (crystalPullback ((specToFunctor z).comp (trivialFibre hL hH ρ))).obj (hoObj E) ≅
      hoObj (Prestack.structureSheaf _) :=
    eqToIso (CategoryTheory.Functor.congr_obj (crystalPullback_comp _ _) (hoObj E)) ≪≫ e
  exact not_isZero_of_iso_structureSheaf ⟨_, smoothSeparatedFiniteType_point k⟩ e'
    (Tori.isZero_obj_sheafPullback _ h)

/-- **Endomorphisms of units on chains** are scalars. -/
theorem exists_eq_sectionScalar (f : hoObj E ⟶ hoObj E) : ∃ c : k, f = sectionScalar _ c := by
  obtain ⟨i⟩ := sheafClass_eq_iff.1 ((pullbackClass_sheafClass _ _).symm.trans
    (hE.pullbackClass_eq.trans (sheafClass_structureSheaf _).symm))
  obtain ⟨e⟩ := hE.nonempty_chartCrystal_iso (x := z)
  let Q : Crystals (idleFibre hL ρ) := (crystalPullback (idleFibreι hL)).obj (hoObj E)
  let T := (specToFunctor z).comp (trivialIdle hL ρ hH)
  let i' : (hoPullback (trivialIdle hL ρ hH)).obj Q ≅ hoObj (Prestack.structureSheaf _) :=
    eqToIso (CategoryTheory.Functor.congr_obj (crystalPullback_comp _ _).symm (hoObj E)) ≪≫ i
  let e' : (crystalPullback T).obj Q ≅ hoObj (Prestack.structureSheaf _) :=
    eqToIso (congrArg hoObj chartCrystal_eq.symm) ≪≫ e
  obtain ⟨c, hc⟩ := exists_eq_sectionScalar_of_iso ⟨_, smoothSeparatedFiniteType_point k⟩ e'
    ((crystalPullback T).map ((crystalPullback (idleFibreι hL)).map f))
  refine ⟨c, (bijective_map_idleFibreι hE.zeroOver).1 (eq_of_trivialIdle z i' i' ?_)⟩
  exact hc.trans ((congrArg (crystalPullback T).map
    (OneLabel.crystalPullback_map_crystalScalar (idleFibreι hL) c _)).trans
      (OneLabel.crystalPullback_map_crystalScalar T c _)).symm

end IsChainUnit

namespace MainEquivalence

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))}

omit [CharZero k] in
/-- There is a rational tuple of one label. -/
theorem nonempty_colourTuples_step : Nonempty ((colourTuples X
    (colour (colourIdentity (steps 1) (0 : Fin 1)))).obj (CommAlgCat.of k k)) :=
  have : Subsingleton ((steps.{u + 1} 1).colour (0 : Fin 1)).Label :=
    inferInstanceAs (Subsingleton (Fin 1))
  nonempty_colourTuples_of_hasOneLabel (hasOneLabel_colourIdentity rfl)

section Unit

variable {U : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) (steps 1))}
  (hU : IsChainUnit hL hH ((colourCrystal hL hH (steps 1) (0 : Fin 1)).app _ U.as.as))

include hU

/-- Sheaves over one step whose crystal is the unit on chains are not zero. -/
theorem not_isZero_of_isChainUnit : ¬ IsZero U := fun h => by
  obtain ⟨z⟩ := nonempty_colourTuples_step (k := k) (X := X)
  let G := StableHomotopy.map (isStableCategory_fibreQCat _ _ (steps 1))
    (Prestack.isStableCategory_qcoh _) (colourCrystal hL hH (steps 1) (0 : Fin 1))
  have : G.IsEquivalence := StableHomotopy.isEquivalence_map
    (isEquivalence_colourCrystal hL hH fun s => Subsingleton.elim (α := Fin 1) s 0)
  exact hU.not_isZero z (G.map_isZero h)

/-- Endomorphisms of sheaves over one step whose crystal is the unit on chains are scalars. -/
theorem exists_map_eq_scalarMap (g : U ⟶ U) :
    ∃ c : k, ((localRealisation hL hH hq).incl _).map g = scalarMap _ fun _ => c := by
  obtain ⟨z⟩ := nonempty_colourTuples_step (k := k) (X := X)
  have hY : ∀ s : Fin (steps.{u + 1} 1).index.card, s = (0 : Fin 1) := fun s =>
    Subsingleton.elim (α := Fin 1) s 0
  let G := StableHomotopy.map (isStableCategory_fibreQCat _ _ (steps 1))
    (Prestack.isStableCategory_qcoh _) (colourCrystal hL hH (steps 1) (0 : Fin 1))
  have : G.IsEquivalence := StableHomotopy.isEquivalence_map (isEquivalence_colourCrystal hL hH hY)
  let T := StableHomotopy.map (Prestack.isStableCategory_qcoh _)
    (isStableCategory_fibreQCat _ _ (steps 1)) (ofColourCrystal hL hY)
  obtain ⟨e⟩ := StableHomotopy.nonempty_iso (hC := Prestack.isStableCategory_qcoh _)
    (hD := Prestack.isStableCategory_qcoh _) (areNaturallyEquivalent_ofColourCrystal hH hL hY)
  let e' : T ⋙ G ≅ 𝟭 _ := eqToIso (StableHomotopy.map_comp _ _).symm ≪≫ e ≪≫
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))
  let j : T.obj (G.obj U) ≅ U := G.preimageIso (e'.app (G.obj U))
  obtain ⟨c, hc⟩ := hU.exists_eq_sectionScalar z (G.map g)
  refine ⟨c, ?_⟩
  have h : T.map (G.map g) ≫ j.hom = j.hom ≫ g := G.map_injective (by
    simpa [j] using e'.hom.naturality (G.map g))
  let M := localRealisation hL hH hq
  have h₁ : (M.incl (steps 1)).map (T.map (G.map g)) = scalarMap _ fun _ => c := by
    rw [hc]
    exact (eq_of_heq (Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp
      (ofColourCrystal hL hY) (fibre _ _).ι)) _)).symm.trans
        (map_ofColourCrystal_sectionScalar hL hY _ c rfl)
  have : (indexFunctor (correspondenceFamily.proj (π := toFinPtd) _ _
      (moduleFamilyProj k))).IsHomLift (𝟙 (steps 1)) ((M.incl (steps 1)).map j.hom) :=
    M.isHomLift j.hom
  have h₂ := scalarMap_comp_of_isHomLift (𝟙 (steps 1)) ((M.incl (steps 1)).map j.hom)
    (s := fun _ => c) (t := fun _ => c) (congrFun (pushScalars_some _))
  refine (cancel_epi ((M.incl (steps 1)).map j.hom)).1 (Eq.trans ?_ h₂)
  exact ((M.incl (steps 1)).map_comp _ _).symm.trans ((congrArg (M.incl (steps 1)).map h.symm).trans
    (((M.incl (steps 1)).map_comp _ _).trans (congrArg (· ≫ (M.incl (steps 1)).map j.hom) h₁)))

end Unit

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))}

/-- **Functors with strict values are fully faithful** when units can be dropped from half-twisted
sheaves. -/
theorem HasStrictValues.isFullyFaithful (hF : HasStrictValues hL hH hq F) [Linear k C]
    [IsLocallyFinite k C] [IsSemisimple C] [Simple (𝟙_ C)] [RightRigidCategory C]
    [PreservesFiniteCoproducts F.toFiber]
    (hl : ∀ V (c : k), F.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c)
    {hP : HasTuples (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)))} (hF𝒬 : ∀ V, halfTwisted k H X (F.toFunctor.obj V))
    (hu : F.KeepsUnitsIn (halfTwisted k H X) hP) : F.IsFullyFaithful := by
  let p := sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)
  have := quasicategory_of_innerFibration p
  let J : StableHomotopy (isStableCategory_fibreQCat _ _ (steps.{u + 1} 1)) ⥤
    (indexFunctor p).Fiber (steps 1) := fibreToFiber p (nerveEquiv.symm (steps 1))
  have : J.IsEquivalence := isEquivalence_fibreToFiber p (nerveEquiv.symm (steps 1))
  let T := F.toFiber ⋙ J.inv
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : PreservesFiniteCoproducts T := ⟨fun n => inferInstance⟩
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
  have : T.Additive := T.additive_of_preservesBinaryBiproducts
  let M := localRealisation hL hH hq
  let i (V : C) : F.toFunctor.obj V ≅ (M.incl (steps 1)).obj (T.obj V) :=
    Functor.Fiber.fiberInclusion.mapIso (J.asEquivalence.counitIso.app (F.toFiber.obj V)).symm
  have hi (V : C) : (indexFunctor p).IsHomLift (𝟙 (steps 1)) (i V).hom :=
    (J.asEquivalence.counitIso.app (F.toFiber.obj V)).inv.2
  have hU := hF.unit _ (i (𝟙_ C)) (hi _)
  have (V W : C) : Module.Finite k (V ⟶ W) := IsLocallyFinite.finite_hom V W
  have key (W : C) : Function.Bijective (T.map : (𝟙_ C ⟶ W) → _) := by
    refine bijective_map_of_simple T k (fun f => ?_) (not_isZero_of_isChainUnit hU) (fun g => ?_)
      (fun {V} _ hV => ?_) W
    · exact (endomorphism_simple_eq_smul_id k f).imp fun c hc => hc.symm
    · obtain ⟨c, hc⟩ := exists_map_eq_scalarMap (hq := hq) hU g
      refine ⟨c, (M.existsUnique_map _ (M.isHomLift g)).unique rfl ?_⟩
      have h₁ : (M.incl (steps 1)).map (T.map (c • 𝟙 (𝟙_ C))) =
          (i (𝟙_ C)).inv ≫ F.toFunctor.map (c • 𝟙 (𝟙_ C)) ≫ (i (𝟙_ C)).hom :=
        (Iso.eq_inv_comp _).2 (congrArg Subtype.val
          (J.asEquivalence.counitIso.inv.naturality (F.toFiber.map (c • 𝟙 (𝟙_ C))))).symm
      have : (indexFunctor (correspondenceFamily.proj (π := toFinPtd) _ _
          (moduleFamilyProj k))).IsHomLift (𝟙 (steps 1)) (i (𝟙_ C)).hom := hi _
      refine (h₁.trans ((Iso.inv_comp_eq _).2 ((congrArg (· ≫ (i _).hom) (hl _ c)).trans ?_))).trans
        hc.symm
      exact scalarMap_comp_of_isHomLift (𝟙 (steps 1)) (i (𝟙_ C)).hom (s := fun _ => c)
        (t := fun _ => c) (congrFun (pushScalars_some _))
    · have hN := hF.trivialCoaisle_shift ⟨fun e => hV.false e.symm⟩ (i V) (hi V)
      have h := subsingleton_hom_shift_of_isChainUnit hq (f := 𝟙 (steps 1))
        (fun s => Subsingleton.elim (α := Fin 1) s 0)
        (fun r => (Subsingleton.elim (α := Fin 1) 0 r) ▸ hU) hN
      have h₁ : (indexFunctor p).IsStronglyCocartesian (𝟙 (steps 1))
          (𝟙 ((M.incl (steps 1)).obj (T.obj (𝟙_ C)))) := by
        have := IsHomLift.id (p := indexFunctor p) (M.obj_incl (T.obj (𝟙_ C)))
        infer_instance
      obtain ⟨j, -⟩ := M.exists_iso_of_isStronglyCocartesian _
        (M.isStronglyCocartesian (𝟙 (steps 1)) (T.obj (𝟙_ C))) _ h₁
      exact ⟨fun a b => (cancel_epi j.hom).1
        ((cancel_mono (shiftShiftNeg (T.obj V) (1 : ℤ)).inv).1 (h.elim _ _))⟩
  refine OneLabelFunctor.isFullyFaithful_of_mem (isTupleClass_halfTwisted hH) hF𝒬 hu
    fun {W} g hg => ?_
  obtain ⟨f, hf⟩ := (key W).2 (J.inv.map ⟨g, hg⟩)
  refine ⟨f, congrArg Subtype.val (J.inv.map_injective hf), fun f' hf' => (key W).1 ?_⟩
  exact (congrArg J.inv.map (Subtype.ext hf')).trans hf.symm

end MainEquivalence

end SatakeTheory
