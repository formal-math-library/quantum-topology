import Canon.Lemmas.SatakeTheory.ChangedSheaf.Section
import Canon.Lemmas.SatakeTheory.Tori.Fibres.KeptSpaceValues
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ActionEdge

/-!
# The values at the positions of an action

Let a Hecke colour with one label act on a module.  The chains with roots on the curve over the
action map to the chains over the identity of the colour and, by their bundles at the two ends, to
bundles with a root and a tuple of points.  These maps are those of the parts at the colour, at the
module and at the module after the action.  A family of sections over the colour and the module
whose colour is constant has the D-module of the colour as its value there.

## Main definitions and results

* `SatakeTheory.Tori.chainPoints`: the points of what acts, as points of the chains.
* `SatakeTheory.Tori.isTransportedMap_chainColour`, `SatakeTheory.Tori.isTransportedMap_firstTuple`,
  `SatakeTheory.Tori.isTransportedMap_lastTuple`: the maps of the parts.
* `SatakeTheory.Tori.actingColourValue`: the value at the colour.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsTheory LanglandsTheory.Hecke
  LanglandsStatement.HeckeActionOperad
open LanglandsSpectral hiding localOperations localAlgebras
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open SatakeTheory.LocalHecke (localAlgebras)

noncomputable section

namespace SatakeTheory.Tori

/-- The colour and the module are parts of the action. -/
abbrev toActionInput {s : ℕ} (e : Fin 1 → Fin s) (j : Fin 2) : actionStart.{u} e ⟶
    inputPart (π := toFinPtd.{u + 1}) (![actingPosition.{u} s, besidePosition.{u} s] j) :=
  toInput (f := colourAction.{u + 1} 0 e) (positionsMap_colourAction.{u} e _)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ}

section Maps

variable (e : Fin 1 → Fin s)

/-- The points of what acts on the module lead to the chains over the action. -/
def chainPoints : partSpace (globalOperations χ hχ) (actionStart.{u} e) ⟶
    Prestack.dgPoints (actionFibre L e).deRham :=
  operationMap (ρ := mapOperation (colourAction.{u + 1} 0 e)) hG (BasedFunctor.id _)

/-- The maps from the chains on these points. -/
theorem chainPoints_map {V : ClassicalPrestack k}
    (F : (actionFibre L e).toBasedCategory ⥤ᵇ V.toBasedCategory) :
    chainPoints hG e ≫ Prestack.dgPointsMap (deRhamMap F) =
      operationMap (ρ := mapOperation (colourAction.{u + 1} 0 e)) hG F :=
  (operationMap_comp hG F).symm

/-- The first bundle of a chain and the tuple of points are those of the part at the module. -/
theorem isTransportedMap_firstTuple :
    IsTransportedMap (globalAlgebras χ hχ) (toActionInput.{u} e 1)
      (Prestack.dgPoints.algebra (rootedTuples L s).deRham)
      (chainPoints hG e ≫ Prestack.dgPointsMap (deRhamMap (firstTuple L e)))
      (operationMap (ρ := identityOperation (besideColour.{u} s)) hG (startFunctor L _)) := by
  have h := cutTupleTransport L (toStart (colourAction.{u + 1} 0 e)) (GlobalCut.start _)
  rw [start_lift_toStart, show relabel L (labels (toStart (colourAction.{u + 1} 0 e))) =
    BasedFunctor.id _ from relabel_id L _] at h
  rw [chainPoints_map]
  exact isTransportedMap_toStart hG h

/-- The last bundle of a chain and the tuple of points are those of the module after the action. -/
theorem isTransportedMap_lastTuple :
    IsTransportedMap (globalAlgebras χ hχ)
      (pushHom (π := toFinPtd.{u + 1}) (σ := actionChain.{u} e) (tuplePosition.{u} s))
      (Prestack.dgPoints.algebra (rootedTuples L s).deRham)
      (chainPoints hG e ≫ Prestack.dgPointsMap (deRhamMap (lastTuple L e)))
      (operationMap (ρ := identityOperation (moduleObject.{u + 1} s)) hG (startFunctor L _)) := by
  have h := cutTupleTransport L (toEnd (colourAction.{u + 1} 0 e)) (GlobalCut.start _)
  rw [start_lift_toEnd, show relabel L (labels (toEnd (colourAction.{u + 1} 0 e))) =
    BasedFunctor.id _ from relabel_id L _] at h
  rw [chainPoints_map]
  exact isTransportedMap_toEnd hG h

/-- The colour of a chain is that of the part at the colour. -/
theorem isTransportedMap_chainColour :
    IsTransportedMap (globalAlgebras χ hχ) (toActionInput.{u} e 0)
      (Prestack.dgPoints.algebra (colourFibre hG s).deRham)
      (chainPoints hG e ≫ Prestack.dgPointsMap (deRhamMap (chainColour hG e)))
      (colourSpaceIso hG s).inv := by
  have h := LocalHecke.isTransportedMap_fibreMap (hfac := existsUnique_factor_of_leftFibrations hG)
    (isPullback_globalChains χ hχ) (leftFibrations_globalPoints hG) (toActionInput.{u} e 0)
    (Φ := BasedFunctor.id (colourFibre hG s).toBasedCategory) (𝟙 (colourTransport hG e))
  have e₁ : operationMap (ρ := mapOperation (colourAction.{u + 1} 0 e)) hG (chainColour hG e) =
      (chainSpaceIso hG _).inv ≫ Prestack.dgPointsMap (deRhamMap (colourTransport hG e)) := by
    rw [operationMap, Hecke.deRhamMap_comp, Hecke.deRhamMap_comp, ← Category.assoc (deRhamMap _),
      ← Hecke.deRhamMap_comp, projection_comp_inclusion]
    exact congrArg (fun f => _ ≫ Prestack.dgPointsMap f) (Category.id_comp _)
  have e₂ : (colourSpaceIso hG s).inv ≫ Prestack.dgPointsMap (deRhamMap
      (BasedFunctor.id (colourFibre hG s).toBasedCategory)) = (colourSpaceIso hG s).inv :=
    (_ ≫= Prestack.dgPointsMap_id _).trans (Category.comp_id _)
  rw [chainPoints_map, e₁, ← e₂]
  exact h

end Maps

section Colour

/-- The points at the colour lie over the dg algebras. -/
theorem colourSpaceIso_inv_algebra : (colourSpaceIso hG s).inv ≫ Prestack.dgPoints.algebra _ =
    pullback.snd _ _ ≫ globalAlgebras χ hχ := by
  rw [Iso.inv_comp_eq]
  exact (fibreSpaceIso_hom_base _ (existsUnique_factor_of_leftFibrations hG) _ _ _).symm

variable [CharZero k]
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀) {K : SSet.{u + 1}}
  {a : K ⟶ vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
    (ComposableArrows.mk₀ (besideColour.{u} s))}
  {C : (vertexSections (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
    (ComposableArrows.mk₀ (heckeObject.{u + 1} 0).points)) _⦋0⦌}
  (ha : a ≫ colourRestriction χ hχ (besideColour.{u} s) = SSet.const C)
  (hC : (toFamily (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
    (ComposableArrows.mk₀ (heckeObject.{u + 1} 0).points)).app _ C = ⟨_, v₀, hv₀⟩)

include ha hC

/-- **Sections with a constant colour** have its D-module as their value there. -/
theorem comp_valueAt_acting : a ≫ valueAt _ _ _ _ (actingPosition.{u} s) =
    SSet.const (colourSheaf hG hv₀ s) ≫ positionSections (ω := globalOperations χ hχ)
      (β := globalAlgebras χ hχ) (σ₀ := ComposableArrows.mk₀ (besideColour.{u} s))
      (r := actingPosition.{u} s) (moduleFamilyProj k) (colourSpaceIso hG s).inv
        (colourSpaceIso_inv_algebra hG) := by
  let κ := keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (actingColour.{u} s)
  have hκ : IsIso κ := isIso_keptPointsAt_keptColourDgPoints χ hχ (actingColour.{u} s)
  have : IsIso (keptPositionPoints algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (ComposableArrows.mk₀ (besideColour.{u} s))
      (0 : Fin 1)) := hκ
  refine comp_valueAt_of_keepSections algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
    (σ₀ := ComposableArrows.mk₀ (besideColour.{u} s)) (r := (0 : Fin 1))
    (j' := κ ≫ (colourSpaceIso hG s).inv) ?_ ?_ _ rfl
  · refine (Category.assoc _ _ _).trans ((_ ≫= colourSpaceIso_inv_algebra hG).trans ?_)
    exact keptPointsAt_base algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) (actingColour.{u} s)
  · refine (ha =≫ _).trans ((SSet.const_comp _ _).trans (Eq.trans (congrArg SSet.const ?_)
      (SSet.const_comp _ _).symm))
    refine MarkedPair.sectionValues_injective ((sectionValue_restriction _ rfl C).trans
      (Eq.trans ?_ (sectionValue_positionSections _ _ _).symm))
    let w := partOfOperation algebraEmbedding (moduleFamilyProj k) (actingColour.{u} s)
      (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex _ _ _ _) (colourPart 0) rfl ≫ v₀
    have h₁ : Sections.toParts _ _ (0 : Fin 1) ≫ sectionValue C = w := by
      obtain ⟨s₀, hs₀, h, hv⟩ := exists_toFamily_app_eq C
      obtain rfl : s₀ = v₀ :=
        congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 (h.symm.trans hC)).2)
      exact (hv (0 : Fin 1)).symm
    have h₂ : (κ ≫ (colourSpaceIso hG s).inv) ≫ Prestack.sectionMap _ (colourSheaf hG hv₀ s) = w :=
      (Category.assoc _ _ _).trans ((_ ≫= ((_ ≫= sectionMap_colourSheaf hG hv₀ s).trans
        (Iso.inv_hom_id_assoc _ _))).trans (IsIso.hom_inv_id_assoc κ _))
    exact h₁.trans (h₂.symm.trans (_ ≫= Prestack.sectionMap_eq_qcohFamily _))

/-- **The value at the colour** of sections with a constant colour. -/
def actingColourValue : PositionValue a (![actingPosition.{u} s, besidePosition.{u} s] 0) where
  space := Prestack.dgPoints (colourFibre hG s).deRham
  base := Prestack.dgPoints.algebra _
  map := (colourSpaceIso hG s).inv
  map_base := colourSpaceIso_inv_algebra hG
  sections := SSet.const (colourSheaf hG hv₀ s)
  valueAt_eq := comp_valueAt_acting hG hv₀ ha hC

end Colour

end SatakeTheory.Tori

end
