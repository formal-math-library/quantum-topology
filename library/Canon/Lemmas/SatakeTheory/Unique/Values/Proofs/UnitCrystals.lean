import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ChainUnits
import Canon.Lemmas.SatakeTheory.Existence.Spinor.TwoCoordinates
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.SeparateClasses
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.UnitRestriction
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.PerverseUnits
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.UnitPullback
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.GluedIsomorphisms
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenPerverse

/-!
# Units on the chains of one step are isomorphic

A unit on the chains of one step that the sign of the root negates restricts to a crystal on the
Grassmannian that is known from its values at the tuples of points and is perverse up to shift.
Over an affine open of the curve with a coordinate maps of such crystals on the chains are maps on
the Grassmannian.  So two units are isomorphic over two opens that cover the curve, and these
isomorphisms are glued.

## Main definitions and results

* `SatakeTheory.LocalHecke.negatedSteps`: the crystals that the sign of the root negates.
* `SatakeTheory.LocalHecke.negatedSteps_stepCrystals`: half-twisted sheaves give such crystals.
* `SatakeTheory.LocalHecke.nonempty_iso_of_isChainUnit`: units are isomorphic.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory HopfAlgebra
open DerivedGeometry.Prestack hiding deRhamMap dmodPullback
open DerivedGeometry.ClassicalPrestack (dmodPullback elementsProj restrictPointsLift)
open LanglandsTheory.Kashiwara (avoiding zeroCrystals)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsTheory.UnitLocus (unitLocus)
open LanglandsTheory.UnitSection (unitSection)
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory.OneLabel (mem_zeroCrystals_iff)
open SatakeTheory.OpenWindow
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.LocalHecke

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup
  preadditiveCrystals

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {V V' : X.left.Opens}

/-- The crystals on the chains of one step that the sign of the root negates. -/
@[reducible]
def negatedSteps : ObjectProperty (HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))) :=
  negatedCrystals ((localFibre hL (identity (heckeColour.{u} 0))).hoCentre (colourCentre hL
    (Y := FactorisationOperad.single (heckeColour.{u} 0)) (r := alone (heckeColour.{u} 0)) rfl))

variable (V) in
/-- The points of the Grassmannian over an open as chains over it. -/
@[reducible]
def pointsIn : (openGrassmannian H V).toBasedCategory ⥤ᵇ (chainsIn hL V).toBasedCategory :=
  (openFrames hL V).comp (elementsProj (chainsIn hL V) (framesIn hL V))

theorem dmodPullback_pointsIn
    (M : (QCoh (localFibre hL (identity (heckeColour.{u} 0))).deRham : SSet.{u + 1}) _⦋0⦌) :
    (dmodPullback (pointsIn hL V)).app _ ((dmodPullback (chainsInι hL V)).app _ M) =
      (dmodPullback (openGrassmannianι H V)).app _
        ((dmodPullback (grassmannianChains hL 0)).app _ M) := by
  have h₁ := dmodPullback_comp_eq (pointsIn hL V) (chainsInι hL V)
  have h₂ := dmodPullback_comp_eq (openGrassmannianι H V) (grassmannianChains hL 0)
  have h : (pointsIn hL V).comp (chainsInι hL V) =
    (openGrassmannianι H V).comp (grassmannianChains hL 0) := rfl
  rw [h, h₂] at h₁
  exact (congrArg (fun f => f.app _ M) h₁).symm

/-- Maps of crystals on the Grassmannian that agree over an open agree over a smaller one. -/
theorem map_openGrassmannian_eq (h : V' ≤ V) {J K : HoCrystals (grassmannianGerbe k H X 0)}
    {x y : J ⟶ K} (e : (hoPullback (openGrassmannianι H V)).map x =
      (hoPullback (openGrassmannianι H V)).map y) :
    (hoPullback (openGrassmannianι H V')).map x = (hoPullback (openGrassmannianι H V')).map y := by
  let t : (openGrassmannian H V').toBasedCategory ⥤ᵇ (openGrassmannian H V).toBasedCategory :=
    restrictPointsLift (hP := fun f h => h.of_hom f.hom) (openGrassmannianι H V') fun a i =>
      (a.property i).trans fun _ hx => h hx
  have key : ∀ T, hoPullback (openGrassmannianι H V) ⋙ hoPullback t = T → T.map x = T.map y := by
    rintro _ rfl
    exact congrArg (hoPullback t).map e
  have ht : t.comp (openGrassmannianι H V) = openGrassmannianι H V' := rfl
  exact key _ ((hoPullback_comp t (openGrassmannianι H V)).trans (congrArg hoPullback ht))

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **The crystals of half-twisted sheaves over one step** are negated by the sign of the root. -/
theorem negatedSteps_stepCrystals [InnerFibration (automorphicFamily.proj k H X)]
    (y : (twistedIndex k H X).Fiber (steps 1)) : negatedSteps hL ((stepCrystals hL).obj y) := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨M, rfl⟩ := HomotopyCategory.mk_surjective y
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  let Y := FactorisationOperad.single (heckeColour.{u} 0)
  let x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨M.1, (vertex_mem_fibre_iff _ _ _).2
      (nerveEquiv.injective (hy.trans (Equiv.apply_symm_apply _ _).symm))⟩
  obtain ⟨e⟩ : Nonempty (hoObj ((colourCrystal hL hH Y (alone (heckeColour.{u} 0))).app _ x) ≅
      (stepCrystals hL).obj ⟨_, hy⟩) :=
    sheafClass_eq_iff.1 ((sheafClass_colourCrystal_eq hL hH (M := M) (x := x) rfl hy
      (alone (heckeColour.{u} 0))).trans (sheafClass_stepCrystals hL ⟨_, hy⟩).symm)
  exact (negatedCrystals _).prop_of_iso e ((ClassicalPrestack.hoCentre_app_eq_neg_iff _ _
    (colourCentre_mul_self hL rfl) _).2 ((isHalfTwisted_iff_colourCrystal hL hH Y x).1
      ((vertex_mem_fullSubcomplex_iff _).1 M.2) _ rfl))

variable {hL hH} {M : (QCoh (localFibre hL (identity (heckeColour.{u} 0))).deRham : SSet) _⦋0⦌}

/-- A unit restricts to the unit locus of the Grassmannian. -/
theorem _root_.SatakeTheory.IsChainUnit.mem_zeroCrystals (h : IsChainUnit hL hH M) :
    (dmodPullback (grassmannianChains hL 0)).app _ M ∈
      zeroCrystals _ (avoiding _ (unitLocus k H X 0)) := by
  refine mem_zeroCrystals_of_hoPullback_iso (G := grassmannianChains hL 0) (M := M) (Iso.refl _)
    (S := agreeing hL Set.univ) (fun φ ha => mem_agreeing_of_hom hL φ ha) (fun A hA => ?_)
      ((mem_zeroCrystals_iff (M := hoObj M)).2 h.zeroOver)
  have hn := LoopFamilies.nodeAt_endNodes A.obj.operation_eq.symm rfl A.obj.isHecke
  have h := hA (ChainPoint.startNode rfl, ChainPoint.endNode rfl) trivial
  exact UnitLocus.isTrivialModification_of_cutsExtend (hn.1 ▸ hn.2 ▸ h)

/-- A unit restricts to the structure sheaf along the unit section. -/
theorem _root_.SatakeTheory.IsChainUnit.nonempty_unitSection_iso (h : IsChainUnit hL hH M) :
    Nonempty ((hoPullback (unitSection hH)).obj
      (hoObj ((dmodPullback (grassmannianChains hL 0)).app _ M)) ≅
        hoObj (structureSheaf (pointsStack X (ULift.{u} (Fin (0 + 1)))).deRham)) := by
  obtain ⟨α⟩ := nonempty_unitSection_chains hL hH (n := 0) (X := X)
  exact nonempty_structureSheaf_iso_of_square (G := grassmannianChains hL 0) (M := M) (Iso.refl _) α
    (sheafClass_eq_iff.1 ((pullbackClass_sheafClass _ M).symm.trans
      (h.pullbackClass_eq.trans (sheafClass_structureSheaf _).symm)))

/-- **A unit is perverse up to shift** on the Grassmannian over an affine open. -/
theorem _root_.SatakeTheory.IsChainUnit.hasChartBound (h : IsChainUnit hL hH M)
    (hV : IsAffineOpen V) :
    HasChartBound _ 1 ((dmodPullback (pointsIn hL V)).app _
        ((dmodPullback (chainsInι hL V)).app _ M)) ∧
      (dmodPullback (pointsIn hL V)).app _ ((dmodPullback (chainsInι hL V)).app _ M) ∈
        leftOrthogonal _ {N | HasChartBound _ 1 N} := by
  rw [dmodPullback_pointsIn]
  obtain ⟨h₁, h₂⟩ := exists_isShift_isPerverse_iff.1 (exists_isPerverse_openGrassmannian hV
    (exists_isPerverse_unit hH (J := hoObj ((dmodPullback (grassmannianChains hL 0)).app _ M))
      h.mem_zeroCrystals h.nonempty_unitSection_iso))
  exact ⟨h₁, fun K hK K' hK' =>
    h₂ K' ((hasChartBound_iff_of_isSuspension hK').1 (by simpa using hK))⟩

variable (hH) in
include hH in
/-- **Maps of crystals on the chains over an open** are those on the Grassmannian over it. -/
theorem bijective_hoPullback_pointsIn {s : Γ(X.left, V)} (hV : IsAffineOpen V)
    (hs : IsCoordinate X.hom s) {b : ℤ} {M N : (QCoh (chainsIn hL V).deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : (dmodPullback (pointsIn hL V)).app _ M ∈ leftOrthogonal _ {N | HasChartBound _ b N})
    (hN : HasChartBound _ b ((dmodPullback (pointsIn hL V)).app _ N)) :
    Function.Bijective ((hoPullback (pointsIn hL V)).map : (hoObj M ⟶ hoObj N) → _) := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨B, hB, _, act, hact, hnat⟩ := exists_framesAction (hL := hL) (V := V) hV hs
  have := isEquivalence_openFrames (V := V) hL hH
  exact bijective_hoPullback_comp_elementsProj (framesIn hL V)
    (fun x _ p => exists_smooth_framesIn hL x p) B hB act hact hnat (r := openFrames hL V)
    (isEquivalence_dmodPullback_of_isEquivalence _)
    (fun J N N' hN ⟨c, ⟨hc⟩⟩ => hasChartBound_of_isColimit hN hc)
    (fun N N' (hN : HasChartBound _ b N) hN' => hN.of_isSuspension hN') hM hN

/-- Units are isomorphic on the Grassmannian. -/
theorem nonempty_iso_grassmannianChains
    {M N : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hM : IsChainUnit hL hH M.as.as) (hN : IsChainUnit hL hH N.as.as) (hM' : negatedSteps hL M)
    (hN' : negatedSteps hL N) : Nonempty ((hoPullback (grassmannianChains hL 0)).obj M ≅
      (hoPullback (grassmannianChains hL 0)).obj N) := by
  have := quasicategory_qcoh (grassmannianGerbe k H X 0).deRham
  have := (isStableCategory_qcoh (localFibre hL (identity (heckeColour 0))).deRham).quasicategory
  let P : ObjectProperty (HoCrystals (grassmannianGerbe k H X 0)) := fun J =>
    J.as.as ∈ zeroCrystals _ (avoiding _ (unitLocus k H X 0)) ∧
      negatedCrystals ((grassmannianGerbe k H X 0).hoCentre (grassmannianSign k H X 0)) J
  have hP {K : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
      (hK : IsChainUnit hL hH K.as.as) (hK' : negatedSteps hL K) :
      P ((hoPullback (grassmannianChains hL 0)).obj K) :=
    ⟨hK.mem_zeroCrystals, negatedCrystals_hoPullback (grassmannianChains hL 0)
      (β := grassmannianSign k H X 0) (fun A => Functor.Fiber.hom_ext rfl) hK'⟩
  obtain ⟨a⟩ := hM.nonempty_unitSection_iso
  obtain ⟨b⟩ := hN.nonempty_unitSection_iso
  obtain ⟨i, -⟩ := (hoPullback (unitSection hH)).exists_mapIso_eq (P := P)
    (fun hA hB => bijective_hoPullback_unitSection hH hA.1 hA.2 hB.2) (hP hM hM') (hP hN hN')
      (a ≪≫ b.symm)
  exact ⟨i⟩

/-- **Units are isomorphic**, if the sign of the root negates them. -/
theorem nonempty_iso_of_isChainUnit
    {M N : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hM : IsChainUnit hL hH M.as.as) (hN : IsChainUnit hL hH N.as.as) (hM' : negatedSteps hL M)
    (hN' : negatedSteps hL N) : Nonempty (M ≅ N) := by
  obtain ⟨ψ⟩ := nonempty_iso_grassmannianChains hM hN hM' hN'
  obtain ⟨V₁, V₂, s₁, s₂, s, -, hV, h₁, h₂, h, hs₁, hs₂, hs, -⟩ := exists_two_isCoordinate X
  let G := hoPullback (grassmannianChains hL 0)
  have hE (V : X.left.Opens) : hoPullback (chainsInι hL V) ⋙ hoPullback (pointsIn hL V) =
      G ⋙ hoPullback (openGrassmannianι H V) :=
    (hoPullback_comp (pointsIn hL V) (chainsInι hL V)).trans
      (hoPullback_comp (openGrassmannianι H V) (grassmannianChains hL 0)).symm
  have key {V : X.left.Opens} (hV : IsAffineOpen V) {s : Γ(X.left, V)}
      (hs : IsCoordinate X.hom s) := exists_iso_of_square (eqToIso (hE V))
    (P := fun K : HoCrystals (chainsIn hL V) =>
      HasChartBound _ 1 ((dmodPullback (pointsIn hL V)).app _ K.as.as) ∧
        (dmodPullback (pointsIn hL V)).app _ K.as.as ∈ leftOrthogonal _ {N | HasChartBound _ 1 N})
    (fun hA hB => bijective_hoPullback_pointsIn hH hV hs hA.2 hB.1) (hM.hasChartBound hV)
    (hN.hasChartBound hV) ψ
  obtain ⟨i₁, hi₁⟩ := key h₁ hs₁
  obtain ⟨i₂, hi₂⟩ := key h₂ hs₂
  refine nonempty_iso_of_chainsIn hL hV h₁ h₂ i₁ i₂ fun L ⟨e⟩ f g b hf hg => ?_
  have hT : ∀ T, G ⋙ hoPullback (openGrassmannianι H (V₁ ⊓ V₂)) = T → T.map f = T.map g := by
    rintro _ rfl
    exact (map_openGrassmannian_eq inf_le_left (hi₁ f b hf)).trans
      (map_openGrassmannian_eq inf_le_right (hi₂ g b hg)).symm
  rw [← cancel_mono e.hom]
  refine (bijective_hoPullback_pointsIn hH h hs (hM.hasChartBound h).2 (hN.hasChartBound h).1).1 ?_
  exact ((hoPullback (pointsIn hL (V₁ ⊓ V₂))).map_comp _ _).trans ((congrArg (· ≫ _)
    (hT _ (hE _).symm)).trans ((hoPullback (pointsIn hL (V₁ ⊓ V₂))).map_comp _ _).symm)

end SatakeTheory.LocalHecke
