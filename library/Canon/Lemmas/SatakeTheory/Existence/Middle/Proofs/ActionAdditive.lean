import Canon.Lemmas.SatakeTheory.Existence.FiniteFiberSums
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ActionFunctor
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ActionSums
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddlePushes
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.KeptPoints
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique

/-!
# Products by the action keep finite coproducts

The product by the action of two monoidal functors keeps finite coproducts in each variable when
the functors do.

## Main results

* `SatakeTheory.preservesFiniteCoproducts_actionFunctor_left`,
  `SatakeTheory.preservesFiniteCoproducts_actionFunctor_right`
-/

universe u v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open scoped CategoryTheory.Prod

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k) (τ : PointwiseTensor (moduleFamilyProj k))
  {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B]
  (F : OneLabelFunctor A (indexFunctor (spaceSheaves.proj (spectralSpace X W))))
  (G : OneLabelFunctor B (indexFunctor (middleSheaves.proj k H (spectralSpace X W))))

section PairOver

variable {𝒮 𝒳 𝒜 ℬ : Type*} [Category* 𝒮] [Category* 𝒳] [Category* 𝒜] [Category* ℬ] {Φ : 𝒳 ⥤ 𝒜}
  {Ψ : 𝒳 ⥤ ℬ} {A : 𝒜 ⥤ 𝒮} {B : ℬ ⥤ 𝒮} {R S : 𝒮} {a a' : 𝒜} {b b' : ℬ}
  (h : IsPullbackFunctor Φ Ψ B A) (x : PairOver Φ Ψ A B R a b) (y : PairOver Φ Ψ A B S a' b')
  (f : R ⟶ S) {u₁ : a ⟶ a'} {u₂ : b ⟶ b'} (h₁ : A.IsHomLift f u₁) (h₂ : B.IsHomLift f u₂)

/-- The first member of the arrow with given members. -/
theorem PairOver.map_map_fst :
    Φ.map (PairOver.map h x y f h₁ h₂) = x.fst.hom ≫ u₁ ≫ y.fst.inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, ← Iso.inv_comp_eq]
  exact PairOver.fstMap_map h f h₁ h₂

/-- The second member of the arrow with given members. -/
theorem PairOver.map_map_snd :
    Ψ.map (PairOver.map h x y f h₁ h₂) = x.snd.hom ≫ u₂ ≫ y.snd.inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, ← Iso.inv_comp_eq]
  exact PairOver.sndMap_map h f h₁ h₂

/-- The first member of an arrow with an invertible one. -/
theorem PairOver.isIso_map_fst [IsIso u₁] : IsIso (Φ.map (PairOver.map h x y f h₁ h₂)) := by
  rw [PairOver.map_map_fst]
  infer_instance

/-- The second member of an arrow with an invertible one. -/
theorem PairOver.isIso_map_snd [IsIso u₂] : IsIso (Ψ.map (PairOver.map h x y f h₁ h₂)) := by
  rw [PairOver.map_map_snd]
  infer_instance

end PairOver

/-- **Products by the action keep finite coproducts** in the first variable. -/
theorem preservesFiniteCoproducts_actionFunctor_left (hF : PreservesFiniteCoproducts F.toFiber)
    (b : B) :
    PreservesFiniteCoproducts (Prod.sectL A b ⋙ (actionFunctor hH W τ F G).toFiber) := by
  have : InnerFibration (spaceSheaves.proj (spectralSpace X W)) :=
    (isCoCartesianFibration_spectralSheaves X W).1
  have : InnerFibration (middleSheaves.proj k H (spectralSpace X W)) :=
    (isCoCartesianFibration_middleSheaves (X := X) hH W).1
  have := quasicategory_middleSheaves (X := X) hH W
  have := quasicategory_actionPairs (X := X) hH W
  have h := isPullbackFunctor_fibreProduct (spaceSheaves.proj (spectralSpace X W))
    (middleSheaves.proj k H (spectralSpace X W))
  refine preservesFiniteCoproducts_of_isFiberSum fun {Λ : Type u} _ {V a} i hi => ?_
  have hs := isFiberSum_of_preservesFiniteCoproducts (F := F.toFiber) i hi.some
  let x := fun a => OneLabelFunctor.prodObj h F G (a, b)
  have hu₁ := fun l => PairOver.map_map_fst h (x (V l)) (x a) (𝟙 _) (F.isHomLift_map (i l))
    (G.isHomLift_map (𝟙 b))
  let E := OneLabelFunctor.prod h (mapHomotopyCategory_comp_indexFunctor
    (middleSheaves.proj k H (spectralSpace X W)) _) F G
  have hul := fun l => E.isHomLift_map ((Prod.sectL A b).map (i l))
  refine @isFiberSum_spaceAction_of_fst _ _ _ _ _ _ _ _ _ _ τ _ _
    (leftFibrations_lift_spectralSpace X W)
    (leftFibrations_middleSpace W (leftFibrations_chains hH).1) (steps 1) _ _ _
    (IsHomLift.domain_eq _ (𝟙 (steps 1)) (E.toFunctor.map (𝟙 (a, b)))) _ hul ?_ fun l =>
      PairOver.isIso_map_snd h (x (V l)) (x a) (𝟙 _) (F.isHomLift_map (i l)) (G.isHomLift_map (𝟙 b))
  have hx := fun a => (x a).isHomLift_fst
  exact hs.of_iso (fun l => (x (V l)).fst.symm) (x a).fst.symm
    (fun l => IsHomLift.lift_id_inv _ _ (x (V l)).fst) (IsHomLift.lift_id_inv _ _ (x a).fst)
    fun l => (Iso.inv_comp_eq _).2 (hu₁ l)

/-- **Products by the action keep finite coproducts** in the second variable, on any category where
the functor has this property. -/
theorem preservesFiniteCoproducts_actionFunctor_right {D : Type u₃} [Category.{v₃} D] (T : D ⥤ B)
    (hG : PreservesFiniteCoproducts (T ⋙ G.toFiber)) (a : A) :
    PreservesFiniteCoproducts (T ⋙ Prod.sectR a B ⋙ (actionFunctor hH W τ F G).toFiber) := by
  have : InnerFibration (spaceSheaves.proj (spectralSpace X W)) :=
    (isCoCartesianFibration_spectralSheaves X W).1
  have : InnerFibration (middleSheaves.proj k H (spectralSpace X W)) :=
    (isCoCartesianFibration_middleSheaves (X := X) hH W).1
  have := quasicategory_middleSheaves (X := X) hH W
  have := quasicategory_actionPairs (X := X) hH W
  have h := isPullbackFunctor_fibreProduct (spaceSheaves.proj (spectralSpace X W))
    (middleSheaves.proj k H (spectralSpace X W))
  refine preservesFiniteCoproducts_of_isFiberSum fun {Λ : Type u} _ {V b} i hi => ?_
  have hs := isFiberSum_of_preservesFiniteCoproducts (F := T ⋙ G.toFiber) i hi.some
  let x := fun b => OneLabelFunctor.prodObj h F G (a, T.obj b)
  have hu₂ := fun l => PairOver.map_map_snd h (x (V l)) (x b) (𝟙 _) (F.isHomLift_map (𝟙 a))
    (G.isHomLift_map (T.map (i l)))
  let E := OneLabelFunctor.prod h (mapHomotopyCategory_comp_indexFunctor
    (middleSheaves.proj k H (spectralSpace X W)) _) F G
  have hul := fun l => E.isHomLift_map ((Prod.sectR a B).map (T.map (i l)))
  refine @isFiberSum_spaceAction_of_snd _ _ _ _ _ _ _ _ _ _ τ _ _
    (leftFibrations_middleSpace W (leftFibrations_chains hH).1) (steps 1) _ _ _
    (IsHomLift.domain_eq _ (𝟙 (steps 1)) (E.toFunctor.map (𝟙 (a, T.obj b)))) _ hul ?_ fun l =>
      PairOver.isIso_map_fst h (x (V l)) (x b) (𝟙 _) (F.isHomLift_map (𝟙 a))
        (G.isHomLift_map (T.map (i l)))
  have hx := fun b => (x b).isHomLift_snd
  exact hs.of_iso (fun l => (x (V l)).snd.symm) (x b).snd.symm
    (fun l => IsHomLift.lift_id_inv _ _ (x (V l)).snd) (IsHomLift.lift_id_inv _ _ (x b).snd)
    fun l => (Iso.inv_comp_eq _).2 (hu₂ l)

end SatakeTheory

end
