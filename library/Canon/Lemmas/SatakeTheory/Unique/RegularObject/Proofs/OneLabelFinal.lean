import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.ObjectClasses
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.StructureClasses
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.InducedUnits
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.TorsorValues
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.TrivialValues
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.SectionPush

/-!
# Final arrows over one label

Over one label the restriction of representations to tuples is a pullback of sheaves.  So universal
arrows from pullbacks to the structure sheaf are final arrows.

## Main results

* `SatakeTheory.exists_isFinalFrom_colourFiber`: the final arrows.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)
open DerivedGeometry.Prestack (Hom.points sheafPullback toPoint sheafClass structureSheaf qcohHo)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {s : Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W}
  {i : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card} (hi : ∀ j, j = i)

/-- The structure sheaf on the tuples over one label. -/
theorem exists_iso_unitTuples :
    ∃ hy, Nonempty (hoObj ((colourObjects (OneLabel.leftFibrations_lift_tuples X) hi).app (op ⦋0⦌)
      (structureSheaf _)) ≅ hoObj (X := (fibre (tupleFamily.proj X)
        (nerveEquiv.symm (steps.{u + 1} 1)) : SSet.{u + 1}))
          ⟨(unitTuples X).app (op ⦋0⦌) (nerveEquiv.symm (steps 1)), hy⟩) := by
  have := (isCoCartesianFibration_tupleFamily X).1
  have hV := OneLabel.leftFibrations_lift_tuples X
  have hy : (unitTuples X).app (op ⦋0⦌) (nerveEquiv.symm (steps 1)) ∈ (fibre (tupleFamily.proj X)
      (nerveEquiv.symm (steps.{u + 1} 1))).obj (op ⦋0⦌) := (vertex_mem_fibre_iff _ _ _).2
    (ConcreteCategory.congr_hom (NatTrans.congr_app (unitTuples_proj X) (op ⦋0⦌)) _)
  refine ⟨hy, nonempty_iso_of_colourClass hV fun j => ?_⟩
  obtain rfl := hi j
  exact (colourClass_colourObjects hV hi _).trans
    (IsStructureSheaf.colourClass_eq hV (x := ⟨_, hy⟩) (isStructureSheaf_unitTuples X _) _).symm

variable {A : qcohHo.obj (op (operationPrestack _ _ (leftFibrations_representationPoints X W)
    (Operation.identity (steps 1) i)))}
  {β : (sheafPullback (sectionAt s _)).obj A ⟶ Tori.unitSheaf _}
  (hβ : ∀ M, Function.Bijective fun f : M ⟶ A => (sheafPullback (sectionAt s _)).map f ≫ β)

include hβ in
/-- **Universal arrows of sheaves are final arrows over one label.** -/
theorem exists_isFinalFrom_colourFiber :
    ∃ c : (mapHo (restrictToTuples s)).obj
        ((colourFiber (leftFibrations_representationPoints X W) hi).obj A).1 ⟶
          (nerveHoFunctor (unitTuples X)).obj (steps 1),
      IsFinalFrom (indexFunctor (representationFamily.proj X W)) (indexFunctor (tupleFamily.proj X))
        (mapHo (restrictToTuples s)) (steps 1) c := by
  have := (isCoCartesianFibration_tupleFamily X).1
  have := (isCoCartesianFibration_representationFamily X W).1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have := quasicategory_of_innerFibration (tupleFamily.proj X)
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective A
  let v := nerveEquiv.symm (steps.{u + 1} 1)
  have hV := leftFibrations_representationPoints X W
  have hT := OneLabel.leftFibrations_lift_tuples X
  let r := fibreMap (restrictToTuples s) (restrictToTuples_proj s) v
  have : Quasicategory (fibre (representationFamily.proj X W) v : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have : Quasicategory (fibre (tupleFamily.proj X) v : SSet.{u + 1}) := quasicategory_fibre _ _
  obtain ⟨hy, ⟨e⟩⟩ := exists_iso_unitTuples (X := X) hi
  have w : colourObjects hV hi ≫ r = Prestack.underlyingPullback (sectionAt s _) ≫
      colourObjects hT hi :=
    colourObjects_fibreMap (section_toOperation s) (section_toAlgebras s) hV hT hi
      (G := dgPointsOverMap s.left (section_toAlgebras s)) _ (pullback.lift_snd _ _ _)
      (pullback.lift_fst _ _ _)
  let F := mapHomotopyCategory ((truncation 2).map (colourObjects hV hi))
  let L := mapHomotopyCategory ((truncation 2).map r)
  let T := mapHomotopyCategory ((truncation 2).map (colourObjects hT hi))
  have : F.IsEquivalence := isEquivalence_hoFunctor_map
    (@isEquivalence_colourObjects _ _ _ _ _ _ _ _ _ hV _ _ hi ‹_›)
  have : T.IsEquivalence := isEquivalence_hoFunctor_map
    (@isEquivalence_colourObjects _ _ _ _ _ _ _ _ _ hT _ _ hi ‹_›)
  have w' : F ⋙ L = sheafPullback (sectionAt s _) ⋙ T :=
    (mapHomotopyCategory_comp _ _).symm.trans ((congrArg (fun f => mapHomotopyCategory
      ((truncation 2).map f)) w).trans (mapHomotopyCategory_comp _ _))
  have hT' : ∀ M, Function.Bijective fun f : M ⟶ HomotopyCategory.mk x =>
      (sheafPullback (sectionAt s _) ⋙ T).map f ≫ T.map β := fun M =>
    (congrArg Function.Bijective (funext fun f => T.map_comp _ β)).mp
      ((Functor.FullyFaithful.ofFullyFaithful T).homEquiv.bijective.comp (hβ M))
  obtain ⟨α, hα⟩ := exists_universal_of_value (F := F) (L := L) (E := 𝟭 _) (eqToIso w')
    (T.map β) hT' e
  obtain ⟨c, rfl⟩ := TwoCells.exists_homMk_eq (E := (fibre (tupleFamily.proj X) v : SSet.{u + 1}))
    α
  refine ⟨_, (isFinalFrom_iff_isHomUniversal (restrictToTuples_proj s) c).2 fun z => ?_⟩
  exact hα (HomotopyCategory.mk z)

end SatakeTheory
