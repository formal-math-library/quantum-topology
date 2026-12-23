import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledColour

/-!
# The universal arrow of an action of a colour with several labels

Let a Hecke colour with several labels act on a half-twisted crystal on bundles with a root and
points, with another such crystal as the value.  On the chains of the action the product of the
D-module of the colour with the pullback of the first crystal from the first bundle has an arrow
universal to pullback of the second one from the last bundle.  For one label this is
`SatakeTheory.Tori.hasProductArrow_of_isAction`; with several labels the points may collide.

## Main definitions and results

* `SatakeTheory.MainEquivalence.labelsActionFibre`, `SatakeTheory.MainEquivalence.labelsFirst`,
  `SatakeTheory.MainEquivalence.labelsLast`, `SatakeTheory.MainEquivalence.labelsChainSheaf`: the
  chains, their two bundles and the D-module of the colour on them.
* `SatakeTheory.MainEquivalence.hasProductArrow_of_isAction`: the universal arrow.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open LanglandsTheory.HeckeAction (fibreSheaf sheaf_ext)
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberInclusion_comp_eq)
open DerivedGeometry.Prestack (sheafPullback pullbackClass sheafClass qcohHo)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} {e : Fin (n + 1) → Fin s}

section Sign

variable {v : partPoints (globalOperations χ hχ) (labelsChain.{u} e) ⟶ moduleFamily k}
  (hv : IsCorrespondenceSection (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
    (labelsChain.{u} e) v)
  (hcurve : IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 1 ⟨_, v, hv⟩))
  (hcolour : IsHalfTwisted
    ((globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1 ⟨_, v, hv⟩)))
  [Quasicategory (Prestack.QCoh (chainFibre hG (mapOperation (colourAction.{u + 1} n e))).deRham :
    SSet.{u + 1})]

include hcurve hcolour in
/-- **The sign of the first root fixes the product of the values at a colour and at the module.** -/
theorem hoCentre_startHom_app_eq_id
    {M : Prestack.qcohHo.obj (op (chainFibre hG (mapOperation (colourAction.{u + 1} n e))).deRham)}
    (w : (toFibre (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
        (leftFibrations_globalPoints hG) (labelsStart.{u} e)).obj
      (valueObj hv (labelsStart.{u} e)) ⟶ ((toSheafColours _).obj M).1)
    (hw : Operators.IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) w)
    (hw' : (sectionsIndex (moduleFamilyProj k) _).IsHomLift ((SubOperation.toFinPtd _).map
      (pushHom (π := toFinPtd.{u + 1}) (σ := labelsChain.{u} e)
        (ModuleOperation.modulePosition (moduleObject.{u + 1} s)))) w) :
    ((chainFibre hG (mapOperation (colourAction.{u + 1} n e))).hoCentre
      (startHom χ hχ (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) _ ⟨-1⟩)).app M = 𝟙 M := by
  have := quasicategory_dgAlgebra k
  let σ := labelsChain.{u} e
  let out : Fin (toFinPtd.{u + 1}.obj (σ.obj 1)).card :=
    ModuleOperation.modulePosition (moduleObject.{u + 1} s)
  have hout : out = ModuleOperation.modulePosition (σ.obj 1) := rfl
  have : Subsingleton (Fin (σ.obj 0).points.index.card) := inferInstanceAs (Subsingleton (Fin 1))
  refine hoCentre_app_eq_id_of_iso (startHom χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) _) ⟨-1⟩ M (Iso.refl _) ?_
  have hleaf := fun i => (eq_colourPosition_or.{u} (inputLeaf (σ := σ) out i).root).elim
    (fun hi => exists_negating_sign_of_colour_leaf χ hχ (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) hv hcolour hout (0 : Fin 1) rfl i hi)
    (fun hi => exists_negating_sign_of_module_leaf χ hχ (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) hv hcurve hout i hi)
  choose ε hε hn hs hf hneg using hleaf
  refine sectionsCentre_app_eq_id_of_negated_leaves (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
    (leftFibrations_globalPoints hG) hv (isCoCartesianFamily_moduleFamilyProj k)
    (ULift.ext _ _ (by simp)) (card_leaves_labelsStart.{u} e) _
    (leafPart (π := toFinPtd) (ρ := σ) out) (leafHom (π := toFinPtd) (ρ := σ) out) (fun _ => rfl)
    (fun i => card_leaves_eq_one (inputLeaf (σ := σ) out i) rfl)
    (leafHom_rho (π := toFinPtd) (ρ := σ) out)
    (fun i => signHom (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (ε i) (hε i) (hn i) (hs i))
    (fun i => transport_map_signHom (hn := fun φ => startSign_fibre_naturality χ hχ φ)
      (hn' := hn i) _ (hf i)) hneg
    (ψ := (SubOperation.toFinPtd _).map (pushHom (π := toFinPtd.{u + 1}) (σ := σ) out) ≫
      eqToHom (congrArg FinPtd.of (card_leaves_eq_one (labelsEnd.{u} e) rfl)))
    (map_pushHom_apply (π := toFinPtd) (ρ := σ) out) ((toSheafColours _).obj M) w hw
    ((IsHomLift.lift_comp_eqToHom_iff _ _ _ _).2 hw')

include hcurve hcolour in
/-- **The universal arrow of an action** on the chains over it. -/
theorem exists_chainArrow (hu : IsUniversalGlobalEdge χ hχ ⟨_, v, hv⟩) :
    ∃ (m : (Prestack.QCoh (chainFibre hG (mapOperation (colourAction.{u + 1} n e))).deRham :
        SSet.{u + 1}) _⦋0⦌)
      (η : hoObj m ⟶ (Prestack.sheafPullback (ClassicalPrestack.deRhamMap
        (chainTransport hG (toEnd (colourAction.{u + 1} n e))))).obj
          (hoObj (fibreSheaf (hlift := exists_isHomLift_of_leftFibrations hG)
            (hfac := existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
            (leftFibrations_globalPoints hG) hv (labelsEnd.{u} e) (card_leaves_eq_one _ rfl)))),
      (Prestack.sheafPullback (ClassicalPrestack.deRhamMap
        (chainTransport hG (toEnd (colourAction.{u + 1} n e))))).IsUniversalArrowTo η ∧
      ((chainFibre hG (mapOperation (colourAction.{u + 1} n e))).hoCentre
        (startHom χ hχ (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG) _ ⟨-1⟩)).app (hoObj m) = 𝟙 (hoObj m) ∧
      Prestack.sheafClass m =
        inputClass (exists_isHomLift_of_leftFibrations hG)
            (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
            (leftFibrations_globalPoints hG) hv (labelsInput.{u} e 0) *
          inputClass (exists_isHomLift_of_leftFibrations hG)
            (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
            (leftFibrations_globalPoints hG) hv (labelsInput.{u} e 1) := by
  obtain ⟨m, w, η, hw, hw', hη, hm⟩ := exists_valueArrow (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
    (leftFibrations_globalPoints hG) hv (hu _) (strictMono_labelsInput.{u} e)
    (card_leaves_labelsStart.{u} e)
  exact ⟨m, η, hη, hoCentre_startHom_app_eq_id hG hv hcurve hcolour w hw hw', hm⟩

end Sign

section Values

/-- The identity of the colour is a part of its action. -/
abbrev toColourPart (e : Fin (n + 1) → Fin s) :
    ModuleOperation.toOperation.obj (mapOperation (colourAction.{u + 1} n e)) ⟶
      (labelsColour.{u} n s).whole :=
  (SubOperation.toOperation (labelsChain.{u} e)).map
    (⟨le_rfl, le_rfl, Fin.zero_le _, SubOperation.mem_leaves.1 (labelsInput.{u} e 0).2⟩ :
      labelsStart.{u} e ⟶ inputPart (π := toFinPtd.{u + 1}) (colourPosition.{u} n s))

/-- **The colour of a chain over an action.** -/
abbrev labelsTransport (e : Fin (n + 1) → Fin s) :
    (chainFibre hG (mapOperation (colourAction.{u + 1} n e))).toBasedCategory ⥤ᵇ
      (labelsFibre hG n s).toBasedCategory :=
  operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (toColourPart.{u} e)

variable {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)
  {v : partPoints (globalOperations χ hχ) (labelsChain.{u} e) ⟶ moduleFamily k}
  (hv : IsCorrespondenceSection (globalOperations χ hχ) (globalAlgebras χ hχ)
    (moduleFamilyProj k) (labelsChain.{u} e) v)

/-- **The class at the colour.** -/
theorem inputClass_colour (h : toPoints (globalOperations χ hχ) (labelsChain.{u} e)
      (inputPart (colourPosition.{u} n s)) ≫ v = labelsValue χ hχ hv₀ s) :
    inputClass (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
      (leftFibrations_globalPoints hG) hv (labelsInput.{u} e 0) =
    Prestack.pullbackClass (deRhamMap (labelsTransport hG e))
      (Prestack.sheafClass (labelsSheaf hG hv₀ s)) :=
  congrArg (fun V => Prestack.pullbackClass _ (Prestack.sheafClass V))
    (sheaf_ext ((sectionMap_pulledSheaf hv _ _ _ _).trans
      (((labelsSpaceIso hG n s).hom ≫= h).trans (sectionMap_labelsSheaf hG hv₀ s).symm)))

/-- **The class at the module.** -/
theorem inputClass_module {M : (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : toPoints (globalOperations χ hχ) (labelsChain.{u} e)
      (inputPart (modulePlace.{u} n s)) ≫ v =
        operationMap hG (startFunctor L (identityOperation (besideLabels.{u} n s))) ≫
          Prestack.sectionMap _ M) :
    inputClass (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
      (leftFibrations_globalPoints hG) hv (labelsInput.{u} e 1) =
    Prestack.pullbackClass (deRhamMap (chainTransport hG (toStart (colourAction.{u + 1} n e))))
      (Prestack.sheafClass (chainCrystal hG (besideLabels.{u} n s) M)) :=
  congrArg (fun V => Prestack.pullbackClass _ (Prestack.sheafClass V))
    (fibreSheaf_inputPart hG (Y := besideLabels.{u} n s) hv h)

end Values

section Ends

variable (e)

omit [CharZero k] in
/-- **The bundle at the end of an action** and the tuple are those of the transport to the end. -/
theorem nonempty_finish_hom :
    Nonempty (cutTuple L (finish (mapOperation (colourAction.{u + 1} n e))) ⟶
      (chainInclusion hG _).comp ((chainTransport hG (toEnd (colourAction.{u + 1} n e))).comp
        ((chainProjection hG (identityOperation (moduleObject s))).comp (startFunctor L _)))) := by
  have h := cutTransport hG (toEnd (colourAction.{u + 1} n e)) (GlobalCut.start _)
  rw [start_lift_toEnd, show relabel L (labels (toEnd (colourAction.{u + 1} n e))) =
    BasedFunctor.id _ from relabel_id L _] at h
  exact ⟨h⟩

omit [CharZero k] in
/-- **The bundle at the start of an action** and the tuple are those of the transport to the
start. -/
theorem nonempty_start_hom :
    Nonempty (cutTuple L (GlobalCut.start (mapOperation (colourAction.{u + 1} n e))) ⟶
      (chainInclusion hG _).comp ((chainTransport hG (toStart (colourAction.{u + 1} n e))).comp
        ((chainProjection hG (identityOperation (besideLabels n s))).comp
          (startFunctor L _)))) := by
  have h := cutTransport hG (toStart (colourAction.{u + 1} n e)) (GlobalCut.start _)
  rw [start_lift_toStart, show relabel L (labels (toStart (colourAction.{u + 1} n e))) =
    BasedFunctor.id _ from relabel_id L _] at h
  exact ⟨h⟩

end Ends

section Chains

variable (L) (e)

/-- The chains with roots on the curve over the action of a colour. -/
abbrev labelsActionFibre : ClassicalPrestack k :=
  rootedCurveFibre L (mapOperation (colourAction.{u + 1} n e))

/-- Their first bundle with its root and the tuple of points. -/
abbrev labelsFirst : (labelsActionFibre L e).toBasedCategory ⥤ᵇ
    (rootedTuples L s).toBasedCategory :=
  cutTuple L (GlobalCut.start (mapOperation (colourAction.{u + 1} n e)))

/-- Their last bundle with its root and the tuple of points. -/
abbrev labelsLast : (labelsActionFibre L e).toBasedCategory ⥤ᵇ (rootedTuples L s).toBasedCategory :=
  cutTuple L (finish (mapOperation (colourAction.{u + 1} n e)))

variable {L}

/-- Their colour. -/
abbrev labelsChainColour : (labelsActionFibre L e).toBasedCategory ⥤ᵇ
    (labelsFibre hG n s).toBasedCategory :=
  (chainInclusion hG (mapOperation (colourAction.{u + 1} n e))).comp (labelsTransport hG e)

variable {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

/-- The D-module of a colour on the chains over its action. -/
def labelsChainSheaf : (Prestack.QCoh (labelsActionFibre L e).deRham : SSet.{u + 1}) _⦋0⦌ :=
  (Prestack.underlyingPullback (deRhamMap (labelsChainColour hG e))).app _ (labelsSheaf hG hv₀ s)

/-- Its class. -/
theorem sheafClass_labelsChainSheaf : sheafClass (labelsChainSheaf hG e hv₀) =
    pullbackClass (deRhamMap (labelsChainColour hG e)) (sheafClass (labelsSheaf hG hv₀ s)) :=
  (Prestack.pullbackClass_sheafClass _ _).symm

end Chains

variable {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

/-- **The universal arrow of an action** on the chains with roots on the curve. -/
theorem hasProductArrow_of_isUniversalGlobalEdge
    {v : partPoints (globalOperations χ hχ) (labelsChain.{u} e) ⟶ moduleFamily k}
    (hv : IsCorrespondenceSection (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) (labelsChain.{u} e) v)
    (hu : IsUniversalGlobalEdge χ hχ ⟨_, v, hv⟩)
    (hcurve : IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 1 ⟨_, v, hv⟩))
    (hcolour : IsHalfTwisted
      ((globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1 ⟨_, v, hv⟩)))
    (hV : toPoints (globalOperations χ hχ) (labelsChain.{u} e)
      (inputPart (colourPosition.{u} n s)) ≫ v = labelsValue χ hχ hv₀ s)
    {M N : (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : toPoints (globalOperations χ hχ) (labelsChain.{u} e)
      (inputPart (modulePlace.{u} n s)) ≫ v =
        operationMap hG (startFunctor L (identityOperation (besideLabels.{u} n s))) ≫
          Prestack.sectionMap _ M)
    (hN : toPoints (globalOperations χ hχ) (labelsChain.{u} e)
      (endPart (ModuleOperation.modulePosition (moduleObject.{u + 1} s))) ≫ v =
        operationMap hG (startFunctor L (identityOperation (moduleObject.{u + 1} s))) ≫
          Prestack.sectionMap _ N) :
    HasProductArrow (startCentre L _) (labelsFirst L e) (labelsLast L e)
      (labelsChainSheaf hG e hv₀) M N := by
  have := Prestack.quasicategory_qcoh
    (chainFibre hG (mapOperation (colourAction.{u + 1} n e))).deRham
  obtain ⟨m, η, hη, hm, hc⟩ := exists_chainArrow hG hv hcurve hcolour hu
  obtain ⟨α⟩ := nonempty_finish_hom hG e
  obtain ⟨β⟩ := nonempty_start_hom hG e
  refine hasProductArrow_of_between α
    (fun R _ => isEquivalence_fiber_curveInclusion χ hχ _
      (existsUnique_factor_of_leftFibrations hG) _ R)
    (fun R _ => isEquivalence_fibre_curveProjection_comp χ hχ _
      (existsUnique_factor_of_leftFibrations hG) _ _ R
        (isEquivalence_fibre_startFunctor (isIdle_identityOperation _) L R))
    (fibreSheaf_endPart hG hv hN) hη (chainInclusion_map_startCentre hG _) hm hc ?_ ?_
  · rw [inputClass_colour hG hv₀ hv hV, sheafClass_labelsChainSheaf, pullbackClass_deRhamMap_comp]
  · exact (congrArg _ (inputClass_module hG hv hM)).trans (pullbackClass_between β M)

/-- The colours of sections with given restriction to the colours. -/
theorem keepColours_toFamily {a₀ : (vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) (ComposableArrows.mk₀ (besideLabels.{u} n s))) _⦋0⦌}
    {C : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject n).points) : SSet.{u + 1}) _⦋0⦌}
    (h : (colourRestriction χ hχ (besideLabels.{u} n s)).app _ a₀ = C.1) :
    (globalHeckeSheaves.keepColours χ hχ).app _ ((toFamily _ _ _ _).app _ a₀) =
      ((toFullFibre _ _).app _ C).1.1 := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (toFamily_colourRestriction (χ := χ) (hχ := hχ) (besideLabels.{u} n s)) (op ⦋0⦌)) a₀
  exact h₁.trans (congrArg ((toFamily _ _ _ _).app _) h)

/-- **The universal arrow of an action of a colour** with several labels on crystals on bundles with
roots. -/
theorem hasProductArrow_of_isAction
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
      (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG)
          ((SubOperation.toOperation σ).map (pushHom c)))))
    {c₀ : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject n).points) :
      SSet.{u + 1}) _⦋0⦌} (hc₀ : c₀.1.1 = ⟨_, v₀, hv₀⟩)
    {M N : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌}
    (h : IsAction χ hχ e (SSet.const c₀ : Δ[0] ⟶ _) (SSet.const M ≫ crystalsToFibre hG s)
      (SSet.const N ≫ crystalsToFibre hG s)) :
    HasProductArrow (startCentre L _) (labelsFirst L e) (labelsLast L e)
      (labelsChainSheaf hG e hv₀) (tupleCrystal (k := k) M) (tupleCrystal (k := k) N) := by
  obtain ⟨C, rfl⟩ : ∃ C : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject n).points) : SSet.{u + 1}) _⦋0⦌,
      (toFullFibre _ _).app _ C = c₀ := exists_toFullFibre_eq c₀
  obtain ⟨a, g, haC, haM, hg, hcol⟩ := exists_isColoured_crystals hG hA hL
    (SSet.const C : Δ[0] ⟶ _) (SSet.const M : Δ[0] ⟶ _)
  have hcar := h.carries hG hL hA
    ((congrArg (fun c => IsColoured χ hχ c _ g) (SSet.const_comp _ _)).mp hcol)
  have hb : (SSet.const N ≫ crystalsToFibre hG s) ≫ (fibre (globalAutomorphicFamily.proj χ hχ)
      (moduleTuple s)).ι ≫ (globalAutomorphicFamily χ hχ).ι =
        (SSet.const ((tupleSections hG s).app _ (tupleCrystal (k := k) N)) :
          (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ toFamily _ _ _ (moduleTuple s) := by
    rw [Category.assoc, crystalsToFibre_ι, SSet.const_comp, SSet.const_comp]
    rfl
  let l : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨v, hv, hvA, hcart, hin, hout⟩ := exists_edge_of_carries hcar (a' := a) hg
    (b' := SSet.const ((tupleSections hG s).app _ (tupleCrystal (k := k) N))) hb l
  have h₁ : (colourRestriction χ hχ (besideLabels.{u} n s)).app _ (a.app _ l) = C.1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app haC (op ⦋0⦌)) l).trans
      (congrArg Subtype.val (InfinityCat.const_app_zero C l))
  have h₂ : (globalHeckeSheaves.keepColours χ hχ).app _ ((toFamily _ _ _ _).app _ (a.app _ l)) =
      ⟨_, v₀, hv₀⟩ := (keepColours_toFamily h₁).trans hc₀
  have h₃ : (valueAt _ _ _ _ (ModuleOperation.modulePosition (besideLabels.{u} n s))).app _
      (a.app _ l) = (moduleSections hG (besideLabels.{u} n s)).app _ (tupleCrystal (k := k) M) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app haM (op ⦋0⦌)) l).trans
      (congrArg (fun M => (moduleSections hG (besideLabels.{u} n s)).app _
        (tupleCrystal (k := k) M)) (InfinityCat.const_app_zero M l))
  have hs := (vertex_mem_fullSubcomplex_iff _).1
    ((globalAutomorphicFamily χ hχ : SSet.{u + 1}).δ 1 ⟨_, hvA⟩).2
  exact hasProductArrow_of_isUniversalGlobalEdge hG hv₀ hv
    (isUniversalGlobalEdge_of_isCoCartesianEdge χ hχ hG hA hU hcart) hs.1 hs.2
    ((hin _).trans (toParts_colourPosition hv₀ h₂)) ((hin _).trans (toParts_modulePosition hG h₃))
    ((hout _).trans ((congrArg (fun y => Sections.toParts (globalOperations χ hχ) _ _ ≫
      sectionValue y) (InfinityCat.const_app_zero _ l)).trans (toParts_tupleSections hG _)))

end SatakeTheory.MainEquivalence

end
