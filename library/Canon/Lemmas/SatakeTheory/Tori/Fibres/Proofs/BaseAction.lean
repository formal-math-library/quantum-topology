import Canon.Lemmas.SatakeTheory.ModuleFibre.BaseActions
import Canon.Lemmas.SatakeTheory.Tori.Fibres.FullFibreSections
import Canon.Lemmas.SatakeTheory.Tori.Fibres.KeptSpaceValues
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ActingTuples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.IdleAction
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColouredPair

/-!
# Base colours acting on the module in the automorphic family

A base colour is a crystal on a power of the curve.  It acts on half-twisted crystals on the bundles
with a tuple of points by the tensor product with its pullback along the tuple.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.ModuleFibre.carries_baseAction_of_tensor`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsTheory LanglandsTheory.Hecke
open LanglandsSpectral hiding localOperations localAlgebras
open LanglandsStatement.HeckeActionOperad (positionsMap)
open SatakeTheory.LocalHecke (localAlgebras)

noncomputable section

namespace SatakeTheory.ModuleFibre

/-- The identity operation at the base colour. -/
abbrev basePosition (n s : ℕ) : ColourOperation.{u + 1} :=
  colourIdentity (withModule (baseColour.{u + 1} n) s) (0 : Fin 1)

/-- It is that of the colour in the factorisation operad. -/
theorem basePosition_kept (n s : ℕ) : (basePosition.{u} n s).kept = oneOperation n false :=
  rfl

/-- No Hecke colour acts. -/
theorem isIdle_baseAction {n s : ℕ} (e : Fin (n + 1) → Fin s) :
    IsIdle (mapOperation (baseAction.{u + 1} n e)) :=
  Set.eq_empty_of_forall_notMem fun _ hi => Bool.false_ne_true hi.2

/-- Its labels are in one cluster. -/
theorem sameCluster_basePosition (n s : ℕ)
    (i j : Fin (outputSlot (ColourOperation.whole' (basePosition.{u} n s))).labels) :
    (outputSlot (ColourOperation.whole' (basePosition.{u} n s))).SameCluster i j :=
  (ColourOperation.sameCluster_iff _ i j).2 trivial

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {n s : ℕ} {K : SSet.{u + 1}}

/-- The tuples of the points at the base colour. -/
abbrev basePoints (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (n s : ℕ) :=
  tuplePoint (automorphicDgTuples_operations χ hχ) (automorphicDgTuples_toAlgebras χ hχ)
    (sameCluster_basePosition.{u} n s) (oneColourLabels (basePosition_kept.{u} n s))

/-- The value at the base colour of sections that are there given by crystals on a power of the
curve. -/
def baseValue {V : K ⟶ (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1})}
    {R : (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) ⟶
      vertexSections (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
        (ComposableArrows.mk₀ (baseColour.{u + 1} n))}
    (hR : R ≫ valueAt _ _ _ (ComposableArrows.mk₀ (baseColour.{u + 1} n)) (0 : Fin 1) =
      positionSections (ω := localOperations k H X) (β := localAlgebras k H X)
        (σ₀ := ComposableArrows.mk₀ (baseColour.{u + 1} n)) (r := (0 : Fin 1))
        (moduleFamilyProj k) (localTuples k H X n) (localTuples_algebra X n))
    {a : K ⟶ vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
      (ComposableArrows.mk₀ (withModule (baseColour.{u + 1} n) s))}
    (ha : a ≫ colourRestriction χ hχ _ = V ≫ R) :
    PositionValue (ω := globalOperations χ hχ) (β := globalAlgebras χ hχ)
      (p := moduleFamilyProj k) a (HeckeActionOperad.algebraEmbedding.toFun
        (withModule (baseColour.{u + 1} n) s) (0 : Fin 1)) where
  space := Prestack.dgPoints (tuplesDeRham X (ULift.{u} (Fin (n + 1))))
  base := Prestack.dgPoints.algebra _
  map := basePoints χ hχ n s
  map_base := tuplePoint_algebra _ _ _ _
  sections := V
  valueAt_eq := by
    have : IsIso (keptPositionPoints HeckeActionOperad.algebraEmbedding (keptColourDgPoints χ hχ)
        (keptColourDgPoints_operations χ hχ)
        (ComposableArrows.mk₀ (withModule (baseColour.{u + 1} n) s)) (0 : Fin 1)) :=
      isIso_keptPointsAt_keptColourDgPoints χ hχ (basePosition.{u} n s)
    refine comp_valueAt_of_keepSections HeckeActionOperad.algebraEmbedding
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
      (σ₀ := ComposableArrows.mk₀ (withModule (baseColour.{u + 1} n) s)) (r := (0 : Fin 1))
      (localTuples_algebra X n) ?_ _ ?_
    · have e : (a ≫ colourRestriction χ hχ (withModule (baseColour.{u + 1} n) s)) ≫
          valueAt (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
            (ComposableArrows.mk₀ (baseColour.{u + 1} n)) (0 : Fin 1) =
          V ≫ positionSections (ω := localOperations k H X) (β := localAlgebras k H X)
            (σ₀ := ComposableArrows.mk₀ (baseColour.{u + 1} n)) (r := (0 : Fin 1))
            (moduleFamilyProj k) (localTuples k H X n) (localTuples_algebra X n) := by
        rw [ha, Category.assoc, hR]
      exact e
    · exact keptPointsAt_tuplePoint (basePosition_kept.{u} n s) (sameCluster_basePosition n s)
        (localTuples_points X n) (localTuples_algebra X n)

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (e : Fin (n + 1) → Fin s)

/-- The position of the base colour is sent to the module. -/
theorem positionMap_baseAction :
    positionMap HeckeActionOperad.toFinPtd (baseAction.{u + 1} n e)
      (HeckeActionOperad.algebraEmbedding.toFun (withModule (baseColour.{u + 1} n) s) (0 : Fin 1)) =
        some (tuplePosition.{u} s) := by
  change positionsMap (baseAction.{u + 1} n e) (Fin.castAdd _ (0 : Fin 1)) = _
  exact (Fin.addCases_left _).trans (if_pos rfl)

/-- The position of the module is sent to the module. -/
theorem positionMap_baseAction_module :
    positionMap HeckeActionOperad.toFinPtd (baseAction.{u + 1} n e)
      (ModuleOperation.modulePosition (withModule (baseColour.{u + 1} n) s)) =
        some (tuplePosition.{u} s) :=
  ModuleOperation.positionsMap_modulePosition (baseAction.{u + 1} n e)

omit [CharZero k] in
/-- The tuple at the labels of the base colour is that of the part at it. -/
theorem isTransportedMap_basePoints : IsTransportedMap (globalAlgebras χ hχ)
    (toInput (positionMap_baseAction.{u} e))
    (Prestack.dgPoints.algebra (tuplesDeRham X (ULift.{u} (Fin (n + 1)))))
    (operationMap hG (startFunctor L (mapOperation (baseAction.{u + 1} n e))) ≫
      Prestack.dgPointsMap (actingTuple L e)) (basePoints χ hχ n s) :=
  isTransportedMap_colourPoints hG (positionMap_baseAction.{u} e) (basePosition_kept n s)
    (sameCluster_basePosition n s) fun _ hl i => congrFun (Option.some_injective _ hl).symm i

/-- The positions of the base colour and of the module. -/
def basePositions (n s : ℕ) (j : Fin 2) :
    Fin (HeckeActionOperad.toFinPtd.obj (withModule (baseColour.{u + 1} n) s)).card :=
  Fin.cases (HeckeActionOperad.algebraEmbedding.toFun (withModule (baseColour.{u + 1} n) s)
    (0 : Fin 1)) (fun _ => ModuleOperation.modulePosition (withModule (baseColour.{u + 1} n) s)) j

/-- The module comes last. -/
theorem strictMono_basePositions (n s : ℕ) : StrictMono (basePositions.{u} n s) :=
  Fin.strictMono_iff_lt_succ.2 fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Nat.zero_lt_one

/-- Both are sent to the module. -/
theorem positionMap_baseAction_iff
    (i : Fin (HeckeActionOperad.toFinPtd.obj (withModule (baseColour.{u + 1} n) s)).card) :
    positionMap HeckeActionOperad.toFinPtd (baseAction.{u + 1} n e) i =
      some (tuplePosition.{u} s) ↔ i ∈ Set.range (basePositions.{u} n s) := by
  refine ⟨fun _ => ?_, ?_⟩
  · by_cases hi : i = ModuleOperation.modulePosition (withModule (baseColour.{u + 1} n) s)
    · exact ⟨1, hi.symm⟩
    · obtain ⟨a, ha⟩ := exists_keptPosition_eq i hi
      exact ⟨0, (congrArg _ (Subsingleton.elim (α := Fin 1) 0 a)).trans ha⟩
  · rintro ⟨j, rfl⟩
    revert j
    exact Fin.forall_fin_two.2 ⟨positionMap_baseAction.{u} e, positionMap_baseAction_module.{u} e⟩

/-- **A base colour acts on half-twisted crystals with a tuple of points** by the tensor product
with the pullback of its crystal along the tuple. -/
theorem carries_baseAction_of_tensor
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {V : K ⟶ (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1})}
    {c : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (baseColour.{u + 1} n)) :
      SSet.{u + 1})}
    (hc : c ≫ (fibre _ _).ι ≫ (automorphicFamily k H X).ι =
      V ≫ crystalTuples X n ≫ automorphicPullback H X)
    {M N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})}
    {g : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (withModule (baseColour.{u + 1} n) s)) : SSet.{u + 1})}
    (hg : IsColoured χ hχ c (M ≫ crystalsToFibre hG s) g) {x pr t}
    (h : IsPointwiseTensorOf (Prestack.qcohProj (rootedTuples L s).deRham)
      ![V ≫ Prestack.underlyingPullback (actingTuple L e), M ≫ (halfTwistedProd L _).ι] x pr
        (N ≫ (halfTwistedProd L _).ι) t) :
    Carries (globalAutomorphicFamily.proj χ hχ) (baseAction n e) g (N ≫ crystalsToFibre hG s) := by
  obtain ⟨R, hR, hR'⟩ := exists_baseColourSections (k := k) (H := H) X n
  obtain ⟨C, hC, rfl⟩ := exists_toFullFibre_eq (ω := localOperations k H X)
    (β := localAlgebras k H X) (p := moduleFamilyProj k) (P := LocalHecke.halfTwistedObjects k H X)
    (F := V ≫ R) (c := c) ((Category.assoc _ _ _).trans ((congrArg (V ≫ ·) hR).trans hc.symm))
  obtain ⟨a, g', hC', hM, hg', hcol⟩ := exists_isColoured_crystals hG hA hL C M
  have := hA.1
  refine Carries.of_source ?_ (hg.unique hG hL hA hcol)
  refine carries_crystalsToFibre_of_tensor hG hA (isIdle_baseAction e) hg'
    (strictMono_basePositions n s) (positionMap_baseAction_iff e)
    (fun j => Fin.cases (baseValue hR' (hC'.trans hC)) (fun _ => besideValue hG hM) j)
    (g := fun j => Fin.cases (Prestack.dgPointsMap (actingTuple L e))
      (fun _ => relabelPoints L id) j) ?_ ?_
    (V := ![V ≫ Prestack.underlyingPullback (actingTuple L e), M ≫ (halfTwistedProd L _).ι]) ?_ h
  · exact Fin.forall_fin_two.2 ⟨Prestack.dgPointsMap_algebra _, relabelPoints_algebra L _⟩
  · exact Fin.forall_fin_two.2 ⟨isTransportedMap_basePoints hG e,
      isTransportedMap_start hG (isIdle_baseAction e)⟩
  · have h₁ : ∀ (φ : (Prestack.dgPoints (rootedTuples L s).deRham : SSet.{u + 1}) ⟶ _)
        (hφ : φ ≫ Prestack.dgPoints.algebra _ = Prestack.dgPoints.algebra _), φ = 𝟙 _ →
          sectionsPullback (moduleFamilyProj k) φ hφ = 𝟙 _ := by
      rintro _ _ rfl
      exact sectionsPullback_id (moduleFamilyProj k)
    exact Fin.forall_fin_two.2 ⟨congrArg ((V ≫ (Prestack.QCoh _).ι) ≫ ·)
        (LanglandsTheory.sectionsPullback_dgPointsMap (actingTuple L e)).symm,
      ((congrArg (((M ≫ (halfTwistedProd L _).ι) ≫ (Prestack.QCoh _).ι) ≫ ·)
        (h₁ _ _ (relabelPoints_id L s))).trans (Category.comp_id _)).symm⟩

end SatakeTheory.ModuleFibre

end
