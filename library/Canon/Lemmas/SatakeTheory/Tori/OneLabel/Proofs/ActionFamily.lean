import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TensorPush
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ActionPositions

/-!
# Universal edges over an action from products pushed forward

Let a Hecke colour with one label act on a family of crystals on bundles with a root and a tuple of
points.  On the chains of the action take the product of the D-module of the colour and of the
pullback of the crystals from the first bundle, and push it forward to the last bundle.  The colour
and the crystals are connected to the result by a family of universal edges over the action, so the
result is half-twisted and the value of the action.

## Main results

* `SatakeTheory.Tori.exists_family_of_action`: the family of universal edges.
* `SatakeTheory.Tori.exists_carries_of_family`: transports from families of universal edges.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open LanglandsSpectral hiding localOperations localAlgebras
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (underlyingPullback)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open SatakeTheory.LocalHecke (localAlgebras)

noncomputable section

namespace InfinityCat

/-- The ends of a family of edges that keep a property of objects and start at objects with it. -/
theorem target_mem_of_edges {X K Z : SSet.{u}} {P : Set (X _⦋0⦌)} {U : Set (X _⦋1⦌)}
    (hU : ∀ e ∈ U, X.δ 1 e ∈ P → X.δ 0 e ∈ P) {F : K ⊗ Δ[1] ⟶ X} {a : K ⟶ Z}
    {i : Z ⟶ (fullSubcomplex X P : SSet.{u})} {b : K ⟶ X}
    (h₀ : ι₀ ≫ F = a ≫ i ≫ (fullSubcomplex X P).ι) (h₁ : ι₁ ≫ F = b)
    (hF : ∀ v : K _⦋0⦌, SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ F) ∈ U) (v : K _⦋0⦌) :
    b.app _ v ∈ P :=
  Set.mem_of_eq_of_mem (MapEdge.component F h₀ h₁ v).tgt_eq.symm (hU _ (hF v)
    (Set.mem_of_eq_of_mem (MapEdge.component F h₀ h₁ v).src_eq
      ((vertex_mem_fullSubcomplex_iff _).1 ((a ≫ i).app _ v).2)))

end InfinityCat

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {K : SSet.{u + 1}}

/-- **Families of universal edges** that start in the automorphic family and end at crystals on
bundles with a root and a tuple of points are transports to half-twisted crystals. -/
theorem exists_carries_of_family (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {Y : HeckeActionOperad.{u + 1}} {f : Y ⟶ moduleObject s}
    {g : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Y) : SSet.{u + 1})}
    {S : K ⟶ (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1})}
    {F : K ⊗ Δ[1] ⟶ correspondenceFamily (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k)}
    (hF : F ≫ correspondenceFamily.proj _ _ _ =
      snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f))
    (hF₀ : ι₀ ≫ F = g ≫ (fibre _ _).ι ≫ (globalAutomorphicFamily χ hχ).ι)
    (hF₁ : ι₁ ≫ F = (S ≫ tupleSections hG s) ≫ toFamily _ _ _ _)
    (hu : ∀ v : K _⦋0⦌, IsUniversalEdge (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ F))) :
    ∃ N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}),
      N ≫ (halfTwistedProd L _).ι = S ∧
        Carries (globalAutomorphicFamily.proj χ hχ) f g (N ≫ crystalsToFibre hG s) := by
  have hN (v : K _⦋0⦌) : ∀ e ∈ automorphismLoops (prodNeg L (pointsStack X (ULift.{u} (Fin s)))),
      Prestack.IsNegatedBy _ (S.app _ v) e :=
    (toFamily_tupleSections_mem_iff hG s _).1 (target_mem_of_edges (P := automorphicObjects χ hχ)
      (U := {e | IsUniversalGlobalEdge χ hχ e})
      (isHalfTwisted_end_of_isUniversalGlobalEdge χ hχ hG) hF₀ hF₁ hu v)
  exact ⟨Subcomplex.lift S (range_le_fullSubcomplex _ hN), Subcomplex.lift_ι _ _,
    carries_of_isUniversalEdge (leftFibrations_globalOperations χ hχ hG)
      (P := automorphicObjects χ hχ) rfl hA hF hF₀ (hF₁.trans rfl) hu⟩

variable {e : Fin 1 → Fin s}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)
  {a : K ⟶ vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
    (ComposableArrows.mk₀ (besideColour.{u} s))}
  {C : (vertexSections (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
    (ComposableArrows.mk₀ (heckeObject.{u + 1} 0).points)) _⦋0⦌}
  (ha : a ≫ colourRestriction χ hχ (besideColour.{u} s) = SSet.const C)
  (hC : (toFamily (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
    (ComposableArrows.mk₀ (heckeObject.{u + 1} 0).points)).app _ C = ⟨_, v₀, hv₀⟩)
  {M : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})}
  (hM : a ≫ valueAt (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
      (ComposableArrows.mk₀ (besideColour.{u} s)) (besidePosition.{u} s) =
    M ≫ (halfTwistedProd L _).ι ≫ moduleSections hG (besideColour.{u} s))

/-- The values at the colour and at the module. -/
def inputValue (i : Fin 2) : PositionValue a (![actingPosition.{u} s, besidePosition.{u} s] i) :=
  Fin.cons (α := fun i => PositionValue a (![actingPosition.{u} s, besidePosition.{u} s] i))
    (actingColourValue hG hv₀ ha hC) (Fin.cons (besideValue hG hM) finZeroElim) i

/-- The maps from the chains to the colour and to the first bundle. -/
def inputMap (e : Fin 1 → Fin s) (i : Fin 2) :
    (Prestack.dgPoints (actionFibre L e).deRham : SSet.{u + 1}) ⟶
      (inputValue hG hv₀ ha hC hM i).space :=
  Fin.cons (α := fun i => (Prestack.dgPoints (actionFibre L e).deRham : SSet.{u + 1}) ⟶
      (inputValue hG hv₀ ha hC hM i).space)
    (Prestack.dgPointsMap (deRhamMap (chainColour hG e)))
    (Fin.cons (Prestack.dgPointsMap (deRhamMap (firstTuple L e))) finZeroElim) i

/-- They lie over the dg algebras. -/
theorem inputMap_base (i : Fin 2) :
    inputMap hG hv₀ ha hC hM e i ≫ (inputValue hG hv₀ ha hC hM i).base =
      Prestack.dgPoints.algebra (actionFibre L e).deRham := by
  revert i
  exact Fin.forall_fin_two.2 ⟨Prestack.dgPointsMap_algebra _, Prestack.dgPointsMap_algebra _⟩

/-- They are the maps of the parts. -/
theorem isTransportedMap_inputMap (i : Fin 2) : IsTransportedMap (globalAlgebras χ hχ)
    (toActionInput.{u} e i) (inputValue hG hv₀ ha hC hM i).base
    (chainPoints hG e ≫ inputMap hG hv₀ ha hC hM e i) (inputValue hG hv₀ ha hC hM i).map := by
  revert i
  exact Fin.forall_fin_two.2 ⟨isTransportedMap_chainColour hG e, isTransportedMap_firstTuple hG e⟩

/-- The values at the colour and at the module, pulled back to the chains. -/
theorem inputValue_pullback (i : Fin 2) :
    ![SSet.const (chainSheaf hG hv₀ (e := e)), (M ≫ (halfTwistedProd L _).ι) ≫
      underlyingPullback (deRhamMap (firstTuple L e))] i ≫
        (Prestack.QCoh (actionFibre L e).deRham).ι =
      ((inputValue hG hv₀ ha hC hM i).sections ≫ (underlying _).ι) ≫
        sectionsPullback (moduleFamilyProj k) (inputMap hG hv₀ ha hC hM e i)
          (inputMap_base hG hv₀ ha hC hM i) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · refine Eq.trans (congrArg (· ≫ (Prestack.QCoh (actionFibre L e).deRham).ι) ?_)
      (underlyingPullback_ι (deRhamMap (chainColour hG e)) (SSet.const (colourSheaf hG hv₀ s)))
    exact (SSet.const_comp _ _).symm
  · exact underlyingPullback_ι (deRhamMap (firstTuple L e)) (M ≫ (halfTwistedProd L _).ι)

include ha hC hM

/-- **The product of a colour and of crystals, pushed forward,** comes with a family of universal
edges over the action. -/
theorem exists_family_of_action
    {P : K ⟶ (Prestack.QCoh (actionFibre L e).deRham : SSet.{u + 1})} {x pr t}
    (ht : IsPointwiseTensorOf (Prestack.qcohProj (actionFibre L e).deRham)
      ![SSet.const (chainSheaf hG hv₀ (e := e)), (M ≫ (halfTwistedProd L _).ι) ≫
        underlyingPullback (deRhamMap (firstTuple L e))] x pr P t)
    {l : (Prestack.QCoh (actionFibre L e).deRham : SSet.{u + 1}) ⟶
      (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1})}
    (hl : IsSheafPush (deRhamMap (lastTuple L e)) l) :
    ∃ F : K ⊗ Δ[1] ⟶ correspondenceFamily (globalOperations χ hχ) (globalAlgebras χ hχ)
        (moduleFamilyProj k),
      F ≫ correspondenceFamily.proj _ _ _ =
        snd _ _ ≫ SSet.yonedaEquiv.symm (actionChain.{u} e) ∧
      ι₀ ≫ F = a ≫ toFamily _ _ _ _ ∧ ι₁ ≫ F = ((P ≫ l) ≫ tupleSections hG s) ≫ toFamily _ _ _ _ ∧
      ∀ v : K _⦋0⦌, IsUniversalEdge (globalOperations χ hχ) (globalAlgebras χ hχ)
        (moduleFamilyProj k) (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ F)) := by
  obtain ⟨u, hu⟩ := hl.exists_universal ht
  refine exists_family_of_spaces (leftFibrations_globalOperations χ hχ hG)
    (c := tuplePosition.{u} s) (fun i => (eq_tuplePosition i).symm) (card_leaves_actionStart.{u} e)
    (strictMono_positions.{u} s) (toActionInput.{u} e) (inputValue hG hv₀ ha hC hM)
    (b' := (P ≫ l) ≫ tupleSections hG s) (tupleValue hG _)
    (descends_operationMap hG _ fun R _ => isEquivalence_fibre_startFunctor
      (isIdle_identityOperation (moduleObject.{u + 1} s)) L R)
    (J := chainPoints hG e) (operationMap_algebra hG _)
    (descends_operationMap hG _ fun R _ => inferInstanceAs (𝟭 _).IsEquivalence)
    (g := inputMap hG hv₀ ha hC hM e) (inputMap_base hG hv₀ ha hC hM)
    (isTransportedMap_inputMap hG hv₀ ha hC hM)
    (g' := Prestack.dgPointsMap (deRhamMap (lastTuple L e))) (Prestack.dgPointsMap_algebra _)
    (isTransportedMap_lastTuple hG e) (x := x) (pr := pr) (u := u) ?_
  exact (congrArg (fun s => IsUniversalTransformation (p := moduleFamilyProj k)
    (k := Prestack.dgPoints.algebra (actionFibre L e).deRham)
    (y := Prestack.dgPoints.algebra (rootedTuples L _).deRham) s
    ((P ≫ l) ≫ (Prestack.QCoh (rootedTuples L _).deRham).ι)
    (Prestack.dgPointsMap (deRhamMap (lastTuple L e))) (Prestack.dgPointsMap_algebra _) x pr u)
    (funext (inputValue_pullback hG hv₀ ha hC hM))).mp hu

end SatakeTheory.Tori

end
