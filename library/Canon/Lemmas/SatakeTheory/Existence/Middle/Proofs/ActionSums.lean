import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.FibreTensor
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SheafTuples
import Canon.Lemmas.SatakeTheory.Existence.SpaceAction

/-!
# The action on the middle spaces keeps coproducts

The action of sheaves on a space over the tuples on sheaves on the middle spaces keeps small
colimits over a tuple of colours in both variables, so on homotopy categories it keeps coproducts.

## Main results

* `SatakeTheory.isFiberSum_spaceAction_of_fst`, `SatakeTheory.isFiberSum_spaceAction_of_snd`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement LanglandsTheory SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {V : Over (operationTuples X).left} (τ : PointwiseTensor (moduleFamilyProj k))

/-- The action on pairs of maps to fibres is the tensor product with the pullback. -/
theorem lift_fibrePairMap_spaceAction {L : SSet.{u + 1}}
    {s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌}
    (f : L ⟶ (fibre (spaceSheaves.proj V) s : SSet.{u + 1}))
    (g : L ⟶ (fibre (middleSheaves.proj k H V) s : SSet.{u + 1})) :
    (lift f g ≫ fibrePairMap (spaceAction_proj V H τ) s) ≫ Subcomplex.ι _ =
      lift (f ≫ fibreMap (middleSheaves.fromSpace k H V) (middleSheaves.fromSpace_proj k H V) s) g ≫
        fibrePair _ _ s ≫ sheafTensor _ _ τ := by
  have e : lift f g ≫ fibrePair _ _ s ≫ actionPair V H = lift (f ≫ fibreMap
      (middleSheaves.fromSpace k H V) (middleSheaves.fromSpace_proj k H V) s) g ≫
        fibrePair _ _ s := by
    refine pullback.hom_ext ?_ ?_
    · rw [actionPair, fibrePair, fibrePair]
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, lift_fst_assoc]
      rfl
    · rw [actionPair, fibrePair, fibrePair]
      simp only [Category.assoc, pullback.lift_snd, lift_snd_assoc]
  rw [Category.assoc, fibrePairMap_ι, spaceAction, ← Category.assoc (lift _ _) (fibrePair _ _ s)
    (sheafTensor _ _ τ), ← e]
  simp only [Category.assoc]

variable [hR : InnerFibration (spaceSheaves.proj V)]
  [hN : InnerFibration (middleSheaves.proj k H V)]

/-- Pullback of sheaves on the space over the tuples preserves small colimits. -/
theorem preservesSmallColimits_fibreMap_fromSpace (s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{u} (fibreMap (middleSheaves.fromSpace k H V)
      (middleSheaves.fromSpace_proj k H V) s) :=
  @preservesSmallColimits_fibreMap_pullback _ _ _ _ _ _ _ _ _ _ _ _ hR hN _ _
    (pullback.lift_snd _ _ _) s

variable
  (hV : leftFibrations (lift (V.hom ≫ operationTuples.toOperation X)
    (V.hom ≫ operationTuples.toAlgebras X)))
  (hM : leftFibrations (lift (middleSpace.toOperation k H V) (middleSpace.toAlgebras k H V)))
  (Y : FactorisationOperad.{u + 1}) {Λ : Type u}
  {z : Λ → ((truncation 2).obj (Limits.pullback (spaceSheaves.proj V)
    (middleSheaves.proj k H V))).HomotopyCategory}
  {z' : ((truncation 2).obj (Limits.pullback (spaceSheaves.proj V)
    (middleSheaves.proj k H V))).HomotopyCategory}
  (hz : (indexFunctor (pullback.snd (spaceSheaves.proj V) (middleSheaves.proj k H V) ≫
    middleSheaves.proj k H V)).obj z' = Y) {u : ∀ l, z l ⟶ z'}
  (hu : ∀ l, (indexFunctor (pullback.snd (spaceSheaves.proj V) (middleSheaves.proj k H V) ≫
    middleSheaves.proj k H V)).IsHomLift (𝟙 Y) (u l))

include hM hz hu

include hV in
/-- **The action keeps coproducts** of the sheaves that act. -/
theorem isFiberSum_spaceAction_of_fst
    (hs : IsFiberSum (indexFunctor (spaceSheaves.proj V)) Y fun l =>
      (mapHomotopyCategory ((truncation 2).map (pullback.fst _ _))).map (u l))
    [∀ l, IsIso ((mapHomotopyCategory ((truncation 2).map (pullback.snd _ _))).map (u l))] :
    IsFiberSum (indexFunctor (middleSheaves.proj k H V)) Y fun l =>
      (mapHomotopyCategory ((truncation 2).map (spaceAction V H τ))).map (u l) := by
  have := quasicategory_of_innerFibration (spaceSheaves.proj V)
  have := quasicategory_of_innerFibration (middleSheaves.proj k H V)
  have : InnerFibration (pullback.snd (spaceSheaves.proj V) (middleSheaves.proj k H V)) :=
    Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback _ _) inferInstance
  have := quasicategory_of_innerFibration
    (pullback.snd (spaceSheaves.proj V) (middleSheaves.proj k H V))
  let s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌ := nerveEquiv.symm Y
  have := quasicategory_fibre (spaceSheaves.proj V) s
  have := quasicategory_fibre (middleSheaves.proj k H V) s
  refine isFiberSum_map_of_fst (spaceAction_proj V H τ) s hz hu (fun b => ?_) hs
  refine DiscreteDiagram.preservesCoproducts _ (isCocomplete_fibre_sheafFamily hV s)
    (fun S hS D d hD => ?_) Λ
  refine isColimitCocone_sheafTensor hM τ (lift_fibrePairMap_spaceAction τ _ _) (fun _ => hS) hD.1 0
    ?_ fun j hj => ?_
  · exact (preservesSmallColimits_iff.{u} _).1 (preservesSmallColimits_fibreMap_fromSpace s) _
      (fun _ => hS) D d hD
  · obtain rfl : j = 1 := by omega
    exact (congrArg HasInvertibleLegs (SSet.comp_const D b)).mpr (HasInvertibleLegs.const _)

/-- **The action keeps coproducts** of the sheaves on the middle spaces. -/
theorem isFiberSum_spaceAction_of_snd
    (hs : IsFiberSum (indexFunctor (middleSheaves.proj k H V)) Y fun l =>
      (mapHomotopyCategory ((truncation 2).map (pullback.snd _ _))).map (u l))
    [∀ l, IsIso ((mapHomotopyCategory ((truncation 2).map (pullback.fst _ _))).map (u l))] :
    IsFiberSum (indexFunctor (middleSheaves.proj k H V)) Y fun l =>
      (mapHomotopyCategory ((truncation 2).map (spaceAction V H τ))).map (u l) := by
  have := quasicategory_of_innerFibration (spaceSheaves.proj V)
  have := quasicategory_of_innerFibration (middleSheaves.proj k H V)
  have : InnerFibration (pullback.snd (spaceSheaves.proj V) (middleSheaves.proj k H V)) :=
    Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback _ _) inferInstance
  have := quasicategory_of_innerFibration
    (pullback.snd (spaceSheaves.proj V) (middleSheaves.proj k H V))
  let s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌ := nerveEquiv.symm Y
  have := quasicategory_fibre (middleSheaves.proj k H V) s
  refine isFiberSum_map_of_snd (spaceAction_proj V H τ) s hz hu (fun a => ?_) hs
  refine DiscreteDiagram.preservesCoproducts _ (isCocomplete_fibre_sheafFamily hM s)
    (fun S hS D d hD => ?_) Λ
  refine isColimitCocone_sheafTensor hM τ (lift_fibrePairMap_spaceAction τ _ _) (fun _ => hS) hD.1 1
    hD fun j hj => ?_
  obtain rfl : j = 0 := by omega
  exact (congrArg HasInvertibleLegs ((congrArg (D ≫ ·) (SSet.const_comp a _)).trans
    (SSet.comp_const D _))).mpr (HasInvertibleLegs.const _)

end SatakeTheory

end
