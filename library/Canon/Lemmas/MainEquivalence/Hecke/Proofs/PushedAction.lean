import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledArrow
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.PositionSheaves
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TensorPush
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.AdjointableCompose
import Canon.Lemmas.SatakeTheory.Tori.Fibres.KeptSpaceValues

/-!
# The action of Hecke colours as a pushed tensor product

Hecke colours act on half-twisted crystals as follows: pull the crystals back from the first bundle
to the chains over the action, take the tensor product with the D-modules of the colours, and apply
the left adjoint of pullback from the last bundle.  This is natural in the colour and the crystal.

## Main definitions and results

* `SatakeTheory.MainEquivalence.isUniversallyLeftAdjointable_labelsLast`: the left adjoint.
* `SatakeTheory.MainEquivalence.colourSheaves`: the D-modules of colours, with
  `SatakeTheory.MainEquivalence.valueAt_colourPosition` and
  `SatakeTheory.MainEquivalence.colourSheaves_app_eq`.
* `SatakeTheory.MainEquivalence.exists_isAction_of_isUniversalTransformation`: the action.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open LanglandsSpectral hiding localOperations localAlgebras
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.HeckeAction (sheaf_ext)
open LanglandsTheory.Sections (positionPoints)
open SatakeTheory.LocalHecke (localAlgebras colourValue)
open SatakeTheory.ModuleFibre SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} {e : Fin (n + 1) → Fin s}

/-- **The last bundle of the chains over an action** is universally left adjointable when transport
to the end is. -/
theorem isUniversallyLeftAdjointable_labelsLast (hU : Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (chainTransport hG (toEnd (colourAction.{u + 1} n e))))) :
    Prestack.IsUniversallyLeftAdjointable (deRhamMap (labelsLast L e)) := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  obtain ⟨α⟩ := nonempty_finish_hom hG e
  let β := CoarseFunctor.invTransformation α
  have hβ a : IsIso (β.toNatTrans.app a) := CoarseFunctor.isIso_transformation_app β a
  refine isUniversallyLeftAdjointable_deRhamMap_congr (NatIso.ofComponents
    (fun a => @asIso _ _ _ _ (β.toNatTrans.app a) (hβ a)) fun f => β.toNatTrans.naturality f)
    (fun a => map_basedNatTrans_app β a) ?_
  have h := SatakeTheory.Hecke.IsUniversallyLeftAdjointable.of_pointwiseEquivalence_comp
    (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ fun R _ =>
      isEquivalence_fiber_curveInclusion χ hχ _ (existsUnique_factor_of_leftFibrations hG) _ R)
    (Prestack.IsUniversallyLeftAdjointable.comp (fun A t => hU.isLeftAdjointableAt_field _)
      (isUniversallyLeftAdjointable_of_isPointwiseEquivalence
        (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ fun R _ =>
          isEquivalence_fibre_curveProjection_comp χ hχ _
            (existsUnique_factor_of_leftFibrations hG) _ _ R
              (isEquivalence_fibre_startFunctor (isIdle_identityOperation _) L R))))
  rwa [← deRhamMap_comp, ← deRhamMap_comp] at h

/-- The colour and the module as parts of the action. -/
abbrev toPlace (e : Fin (n + 1) → Fin s) (i : Fin 2) : labelsStart.{u} e ⟶
    inputPart (π := toFinPtd.{u + 1}) (![colourPosition.{u} n s, modulePlace.{u} n s] i) :=
  ⟨le_rfl, le_rfl, Fin.zero_le _, SubOperation.mem_leaves.1 (labelsInput.{u} e i).2⟩

section Colour

variable (n s)

omit [CharZero k] in
/-- The dg points of the chains over the identity of a colour lie over the algebras. -/
theorem labelsSpaceIso_inv_algebra : (labelsSpaceIso hG n s).inv ≫ Prestack.dgPoints.algebra _ =
    pullback.snd _ _ ≫ globalAlgebras χ hχ :=
  (Iso.inv_comp_eq _).2 (fibreSpaceIso_hom_base _
    (existsUnique_factor_of_leftFibrations hG) _ _ _).symm

/-- D-modules on the chains over the identity of a colour are sections at the colour. -/
abbrev labelsSections := positionSections (ω := globalOperations χ hχ) (β := globalAlgebras χ hχ)
  (σ₀ := ComposableArrows.mk₀ (besideLabels.{u} n s)) (r := colourPosition.{u} n s)
  (moduleFamilyProj k) (labelsSpaceIso hG n s).inv (labelsSpaceIso_inv_algebra hG n s)

omit [CharZero k] in
/-- The local points over a colour as chains over its identity. -/
def toLabelsFibre : positionPoints (localOperations k H X)
      (ComposableArrows.mk₀ (heckeObject.{u + 1} n).points) (0 : Fin 1) ⟶
    (Prestack.dgPoints (labelsFibre hG n s).deRham : SSet.{u + 1}) :=
  keptPositionPoints algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s)) (0 : Fin 1) ≫
      (labelsSpaceIso hG n s).inv

/-- They lie over the algebras. -/
theorem toLabelsFibre_algebra : toLabelsFibre hG n s ≫ Prestack.dgPoints.algebra _ =
    pullback.snd _ _ ≫ localAlgebras k H X :=
  (Category.assoc _ _ _).trans ((_ ≫= labelsSpaceIso_inv_algebra hG n s).trans
    (keptPointsAt_base algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) (labelsColour.{u} n s)))

omit [CharZero k] in
instance isIso_toLabelsFibre : IsIso (toLabelsFibre hG n s) :=
  IsIso.comp_isIso' (isIso_keptPointsAt_keptColourDgPoints χ hχ (labelsColour.{u} n s))
    (Iso.isIso_inv _)

/-- D-modules on the chains over its identity are sections at the colour. -/
abbrev ofLabelsSheaf := positionSections (ω := localOperations k H X) (β := localAlgebras k H X)
  (σ₀ := ComposableArrows.mk₀ (heckeObject.{u + 1} n).points) (r := (0 : Fin 1))
  (moduleFamilyProj k) (toLabelsFibre hG n s) (toLabelsFibre_algebra hG n s)

/-- These are all sections. -/
theorem isIso_ofLabelsSheaf : IsIso (ofLabelsSheaf hG n s) :=
  isIso_positionSections_of_isIso _ _

/-- **The D-modules of colours** on the chains over their identity. -/
def colourSheaves : vertexSections (localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k) (ComposableArrows.mk₀ (heckeObject n).points) ⟶
    (Prestack.QCoh (labelsFibre hG n s).deRham : SSet.{u + 1}) :=
  have := isIso_ofLabelsSheaf hG n s
  colourValue k H X (Y := (heckeObject.{u + 1} n).points) (0 : Fin 1) ≫
    (asIso (ofLabelsSheaf hG n s)).inv

/-- They are the values of local sections. -/
theorem colourSheaves_ofLabelsSheaf : colourSheaves hG n s ≫ ofLabelsSheaf hG n s =
    colourValue k H X (Y := (heckeObject.{u + 1} n).points) (0 : Fin 1) :=
  have := isIso_ofLabelsSheaf hG n s
  (Category.assoc _ _ _).trans ((_ ≫= (asIso (ofLabelsSheaf hG n s)).inv_hom_id).trans
    (Category.comp_id _))

/-- **The value at the colour** is given by its D-module. -/
theorem valueAt_colourPosition : valueAt (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) (ComposableArrows.mk₀ (besideLabels.{u} n s)) (colourPosition.{u} n s) =
    (colourRestriction χ hχ (besideLabels.{u} n s) ≫ colourSheaves hG n s) ≫
      labelsSections hG n s := by
  have : IsIso (keptPositionPoints algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s))
        (0 : Fin 1)) := isIso_keptPointsAt_keptColourDgPoints χ hχ (labelsColour.{u} n s)
  refine (Category.id_comp _).symm.trans (comp_valueAt_of_keepSections
    (σ₀ := ComposableArrows.mk₀ (besideLabels.{u} n s)) (r := (0 : Fin 1)) algebraEmbedding
    (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
    (toLabelsFibre_algebra hG n s) ((Category.id_comp _ =≫ _).trans (Eq.symm
      ((Category.assoc _ _ _).trans (_ ≫= colourSheaves_ofLabelsSheaf hG n s)))) _ rfl)

variable {n} {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

/-- The D-module of one colour is its sheaf. -/
theorem colourSheaves_app_eq {C : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject n).points) : SSet.{u + 1}) _⦋0⦌}
    (hC : ((toFullFibre _ _).app _ C).1.1 = ⟨_, v₀, hv₀⟩) :
    (colourSheaves hG n s).app _ C.1 = labelsSheaf hG hv₀ s := by
  obtain ⟨M, -⟩ := (Prestack.isStableCategory_qcoh (rootedTuples L s).deRham).exists_zero
  obtain ⟨a, ha, -⟩ := exists_colouredSections (χ := χ) (hχ := hχ) (s := s) (K := Δ[0])
    (SSet.const C.1) (SSet.const ((moduleSections hG (besideLabels.{u} n s)).app _ M))
  let l : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have h₁ : (colourRestriction χ hχ (besideLabels.{u} n s)).app _ (a.app _ l) = C.1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app ha (op ⦋0⦌)) l).trans
      (InfinityCat.const_app_zero C.1 l)
  have h₂ := toParts_colourPosition hv₀ ((keepColours_toFamily h₁).trans hC)
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (valueAt_colourPosition hG n s)
    (op ⦋0⦌)) (a.app _ l)
  have h₄ (N) : sectionValue ((labelsSections hG n s).app _ N) =
      (labelsSpaceIso hG n s).inv ≫ Prestack.sectionMap _ N :=
    (sectionValue_positionSections _ _ _).trans (_ ≫= (Prestack.sectionMap_eq_qcohFamily _).symm)
  rw [← h₁]
  refine sheaf_ext (Eq.trans ((Iso.inv_comp_eq (labelsSpaceIso hG n s)).1 ((h₄ _).symm.trans ?_))
    (sectionMap_labelsSheaf hG hv₀ s).symm)
  exact (congrArg sectionValue h₃).symm.trans ((sectionValue_restriction _ _ _).trans h₂)

variable {s} in
/-- The D-modules of half-twisted colours on the chains over their action. -/
abbrev chainSheaves (e : Fin (n + 1) → Fin s) : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject n).points) : SSet.{u + 1}) ⟶
    (Prestack.QCoh (labelsActionFibre L e).deRham : SSet.{u + 1}) :=
  ((sectionsInto _ _).ι ≫ colourSheaves hG n s) ≫
    Prestack.underlyingPullback (deRhamMap (labelsChainColour hG e))

end Colour

section Family

variable {K : SSet.{u + 1}}
  {a : K ⟶ vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
    (ComposableArrows.mk₀ (besideLabels.{u} n s))}
  {V : K ⟶ (Prestack.QCoh (labelsFibre hG n s).deRham : SSet.{u + 1})}
  (hV : a ≫ valueAt _ _ _ _ (colourPosition.{u} n s) = V ≫ labelsSections hG n s)
  {M : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})}
  (hM : a ≫ valueAt _ _ _ _ (modulePlace.{u} n s) =
    M ≫ (halfTwistedProd L _).ι ≫ moduleSections hG (besideLabels.{u} n s))

/-- The values at the colour and at the module. -/
def placeValue (i : Fin 2) : PositionValue (ω := globalOperations χ hχ)
    (β := globalAlgebras χ hχ) (p := moduleFamilyProj k) a
      (![colourPosition.{u} n s, modulePlace.{u} n s] i) :=
  match i with
  | 0 => ⟨_, Prestack.dgPoints.algebra _, (labelsSpaceIso hG n s).inv,
      labelsSpaceIso_inv_algebra hG n s, V, hV⟩
  | 1 => besideValue hG hM

/-- The chains over an action, with their colour and with their first bundle. -/
def placeMap (i : Fin 2) : (Prestack.dgPoints (labelsActionFibre L e).deRham : SSet.{u + 1}) ⟶
    (placeValue hG hV hM i).space :=
  match i with
  | 0 => Prestack.dgPointsMap (deRhamMap (labelsChainColour hG e))
  | 1 => Prestack.dgPointsMap (deRhamMap (labelsFirst L e))

/-- They lie over the algebras. -/
theorem placeMap_base (i : Fin 2) : placeMap (e := e) hG hV hM i ≫
    (placeValue hG hV hM i).base = Prestack.dgPoints.algebra _ :=
  match i with
  | 0 => Prestack.dgPointsMap_algebra _
  | 1 => Prestack.dgPointsMap_algebra _

variable (V M) in
/-- The sheaves on the chains over an action whose tensor product is pushed to the last bundle. -/
abbrev chainFactors :
    Fin 2 → (K ⟶ (Prestack.QCoh (labelsActionFibre L e).deRham : SSet.{u + 1})) :=
  ![V ≫ Prestack.underlyingPullback (deRhamMap (labelsChainColour hG e)),
    (M ≫ (halfTwistedProd L _).ι) ≫ Prestack.underlyingPullback (deRhamMap (labelsFirst L e))]

/-- These are the pullbacks of the values at the colour and at the module. -/
theorem sections_placeValue (i : Fin 2) :
    ((placeValue hG hV hM i).sections ≫ (underlying _).ι) ≫
        sectionsPullback (moduleFamilyProj k) (placeMap (e := e) hG hV hM i)
          (placeMap_base hG hV hM i) =
    chainFactors hG V M i ≫ (Prestack.QCoh _).ι :=
  match i with
  | 0 => (underlyingPullback_ι (deRhamMap (labelsChainColour hG e)) _).symm
  | 1 => (underlyingPullback_ι (deRhamMap (labelsFirst L e)) _).symm

variable (L) (e) in
/-- The dg points over an action as those of the chains with roots on the curve. -/
abbrev actionMap : operationPoints (globalOperations χ hχ)
      (ModuleOperation.toOperation.obj (mapOperation (colourAction.{u + 1} n e))) ⟶
    (Prestack.dgPoints (labelsActionFibre L e).deRham : SSet.{u + 1}) :=
  operationMap hG (BasedFunctor.id (labelsActionFibre L e).toBasedCategory)

/-- The colour and the first bundle of the chains over an action are those of the transports to the
colour and to the module. -/
theorem isTransportedMap_placeMap (i : Fin 2) : IsTransportedMap (π := toFinPtd.{u + 1})
    (σ := labelsChain.{u} e) (ω := globalOperations χ hχ) (globalAlgebras χ hχ)
    (x := labelsStart.{u} e) (toPlace.{u} e i) (placeValue hG hV hM i).base
    (actionMap L hG e ≫ placeMap (e := e) hG hV hM i)
    (placeValue hG hV hM i).map :=
  match i with
  | 0 => by
    have h := LocalHecke.isTransportedMap_fibreMap
      (hfac := existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
      (leftFibrations_globalPoints hG) (toPlace.{u} e 0)
      (Ψ := (chainProjection hG _).comp (labelsChainColour hG e)) (Φ := BasedFunctor.id _)
      (eqToHom (congrArg (BasedFunctor.comp · (labelsTransport hG e))
        (projection_comp_inclusion hG (mapOperation (colourAction n e)))))
    have h₁ := operationMap_comp hG
      (Ψ := BasedFunctor.id (labelsActionFibre L e).toBasedCategory) (labelsChainColour hG e)
    have h₂ : (labelsSpaceIso hG n s).inv ≫ Prestack.dgPointsMap (deRhamMap (BasedFunctor.id _)) =
        (labelsSpaceIso hG n s).inv :=
      (congrArg (_ ≫ ·) (Prestack.dgPointsMap_id _)).trans (Category.comp_id _)
    exact (congrArg₂ (fun g j => IsTransportedMap _ (toPlace.{u} e 0) _ g j) h₁ h₂).mp h
  | 1 => by
    have h := cutTupleTransport L (toStart (colourAction n e)) (GlobalCut.start _)
    rw [start_lift_toStart, show relabel L (labels (toStart (colourAction n e))) =
      BasedFunctor.id _ from relabel_id L _] at h
    have h' := isTransportedMap_toStart hG h
    have h₁ := operationMap_comp hG
      (Ψ := BasedFunctor.id (labelsActionFibre L e).toBasedCategory) (labelsFirst L e)
    exact (congrArg (fun g => IsTransportedMap _ (toPlace.{u} e 1) _ g _) h₁).mp h'

omit [CharZero k] in
variable (L) (e) in
/-- The last bundle of the chains over an action is that of the transport to the end. -/
theorem isTransportedMap_labelsLast : IsTransportedMap (π := toFinPtd.{u + 1})
    (σ := labelsChain.{u} e) (ω := globalOperations χ hχ) (globalAlgebras χ hχ)
    (x := labelsStart.{u} e) (pushHom (π := toFinPtd.{u + 1}) (σ := labelsChain.{u} e)
      (ModuleOperation.modulePosition (moduleObject.{u + 1} s)))
    (Prestack.dgPoints.algebra (rootedTuples L s).deRham)
    (actionMap L hG e ≫ Prestack.dgPointsMap (deRhamMap (labelsLast L e)))
    (operationMap hG (startFunctor L (identityOperation (moduleObject.{u + 1} s)))) := by
  have h := cutTupleTransport L (toEnd (colourAction n e)) (GlobalCut.start _)
  rw [start_lift_toEnd, show relabel L (labels (toEnd (colourAction n e))) =
    BasedFunctor.id _ from relabel_id L _] at h
  have h' := isTransportedMap_toEnd hG h
  have h₁ := operationMap_comp hG
    (Ψ := BasedFunctor.id (labelsActionFibre L e).toBasedCategory) (labelsLast L e)
  exact (congrArg (fun g => IsTransportedMap _ (pushHom (π := toFinPtd.{u + 1})
    (σ := labelsChain.{u} e) (ModuleOperation.modulePosition (moduleObject.{u + 1} s))) _ g _)
      h₁).mp h'

variable {N₀ : K ⟶ (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1})}
  {x : K ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra _)}
  {pr : Fin 2 → (K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra _))}
  {w : K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra _)}

include hV hM in
/-- **Universal edges of an action of colours** from a universal transformation on the chains. -/
theorem exists_family_of_isUniversalTransformation
    (hw : IsUniversalTransformation (fun i => chainFactors (e := e) hG V M i ≫ (Prestack.QCoh _).ι)
      (N₀ ≫ (Prestack.QCoh _).ι) (Prestack.dgPointsMap (deRhamMap (labelsLast L e)))
      (Prestack.dgPointsMap_algebra _) x pr w) :
    ∃ F : K ⊗ Δ[1] ⟶ globalHeckeSheaves χ hχ,
      F ≫ correspondenceFamily.proj (globalOperations χ hχ) (globalAlgebras χ hχ)
          (moduleFamilyProj k) =
        snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (colourAction n e)) ∧
      ι₀ ≫ F = a ≫ toFamily _ _ _ _ ∧ ι₁ ≫ F = (N₀ ≫ tupleSections hG s) ≫ toFamily _ _ _ _ ∧
      ∀ l : K _⦋0⦌, IsUniversalGlobalEdge χ hχ
        (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ F)) :=
  exists_family_of_spaces (f := colourAction.{u + 1} n e)
    (leftFibrations_globalOperations χ hχ hG) (c := tuplePosition.{u} s)
    (fun c' => (eq_tuplePosition c').symm) (card_leaves_labelsStart.{u} e)
    (strictMono_places.{u} n s) (toPlace.{u} e) (a' := a) (placeValue hG hV hM)
    (b' := N₀ ≫ tupleSections hG s) (tupleValue hG N₀)
    (descends_operationMap hG _ fun R _ => isEquivalence_fibre_startFunctor
      (isIdle_identityOperation (HeckeActionOperad.moduleObject.{u + 1} s)) L R)
    (J := actionMap L hG e) (operationMap_algebra hG _)
    (descends_operationMap hG _ fun _ _ => inferInstanceAs (𝟭 _).IsEquivalence)
    (g := placeMap (e := e) hG hV hM) (placeMap_base hG hV hM)
    (isTransportedMap_placeMap hG hV hM)
    (g' := Prestack.dgPointsMap (deRhamMap (labelsLast L e))) (Prestack.dgPointsMap_algebra _)
    (isTransportedMap_labelsLast L hG e) (x := x) (pr := pr) (u := w)
    ((congrArg (fun V => IsUniversalTransformation V _ _ _ _ _ _)
      (funext (sections_placeValue hG hV hM))).mpr hw)

/-- **The action of colours as a pushed tensor product.**  Let the tensor products of the D-modules
of some colours with the pullbacks of half-twisted crystals from the first bundle have a universal
transformation to the pullbacks of some crystals from the last one.  The latter are half-twisted and
the values of the action. -/
theorem exists_isAction_of_isUniversalTransformation
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (C : K ⟶ (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject n).points) : SSet.{u + 1}))
    (hw : IsUniversalTransformation (fun i => chainFactors (e := e) hG
        ((C ≫ (sectionsInto _ _).ι) ≫ colourSheaves hG n s) M i ≫ (Prestack.QCoh _).ι)
      (N₀ ≫ (Prestack.QCoh _).ι) (Prestack.dgPointsMap (deRhamMap (labelsLast L e)))
      (Prestack.dgPointsMap_algebra _) x pr w) :
    ∃ N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}),
      N ≫ (halfTwistedProd L _).ι = N₀ ∧
      IsAction χ hχ e (C ≫ toFullFibre _ _) (M ≫ crystalsToFibre hG s)
        (N ≫ crystalsToFibre hG s) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨a, g, haC, haM, hg, hcol⟩ := exists_isColoured_crystals hG hA hL C M
  have hV : a ≫ valueAt _ _ _ _ (colourPosition.{u} n s) =
      ((C ≫ (sectionsInto _ _).ι) ≫ colourSheaves hG n s) ≫ labelsSections hG n s :=
    (a ≫= valueAt_colourPosition hG n s).trans ((Category.assoc _ _ _).symm.trans
      (((Category.assoc _ _ _).symm.trans (haC =≫ _)) =≫ _))
  obtain ⟨F, hF, h₀, h₁, hFu⟩ := exists_family_of_isUniversalTransformation hG hV haM hw
  have hN (l : K _⦋0⦌) := (toFamily_tupleSections_mem_iff hG s (N₀.app _ l)).1 (by
    have h := isHalfTwisted_end_of_isUniversalGlobalEdge χ hχ hG _ (hFu l) (by
      rw [δ_one_component, h₀, ← hg]
      exact (vertex_mem_fullSubcomplex_iff _).1 (g.app _ l).1.2)
    rwa [δ_zero_component, h₁] at h)
  let N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) :=
    Subcomplex.lift N₀ (range_le_fullSubcomplex _ hN)
  refine ⟨N, rfl, g, hcol,
    carries_of_isUniversalEdge (leftFibrations_globalOperations χ hχ hG)
      (P := automorphicObjects χ hχ) rfl hA hF (h₀.trans hg.symm) (h₁.trans ?_) hFu⟩
  exact ((Category.assoc _ _ _).trans ((N ≫= crystalsToFibre_ι hG s).trans
    ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm))).symm

end Family

end SatakeTheory.MainEquivalence

end
