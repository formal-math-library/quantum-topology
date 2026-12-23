import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ActionAdditive
import Canon.Lemmas.SatakeTheory.Existence.Scalars.PulledScalars
import Canon.Lemmas.SatakeTheory.Existence.Scalars.TensorScalars
import Canon.Lemmas.SatakeTheory.Unique.Scalars.ScalarUnits

/-!
# Products by the action keep multiplication by scalars

The action of sheaves on a space over the tuples on those on the middle spaces multiplies scalars.
So the product by the action of two monoidal functors that keep multiplication by scalars keeps it
in both variables.

## Main results

* `SatakeTheory.map_spaceAction_scalarMap`: the action on multiplications by scalars.
* `SatakeTheory.actionFunctor_map_scalarMap`: products by the action.
-/

universe u v₁ u₁ v₂ u₂

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open scoped CategoryTheory.Prod

noncomputable section

namespace SatakeTheory

section Tensor

variable {k : Type u} [Field k] [CharZero k] {W L : SSet.{u + 1}}
  {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {a : W ⟶ animatedAlgebras k}
  (τ : PointwiseTensor (moduleFamilyProj k)) {Y : FactorisationOperad.{u + 1}}
  {r : Fin (FactorisationOperad.toFinPtd.obj Y).card} (hr : ∀ s, s = r)

include hr in
/-- **The tensor product of sheaves multiplies scalars.** -/
theorem map_sheafTensor_scalarMap [ha : InnerFibration (sheafFamily.proj ω a)]
    (Φ : L ⟶ Limits.pullback (sheafFamily.proj ω a) (sheafFamily.proj ω a))
    {z : ((truncation 2).obj L).HomotopyCategory}
    (hz : (indexFunctor (Φ ≫ pullback.fst _ _ ≫ sheafFamily.proj ω a)).obj z = Y) {e : z ⟶ z}
    {c d : k} (h₁ : (mapHomotopyCategory ((truncation 2).map (Φ ≫ pullback.fst _ _))).map e =
      scalarMap _ fun _ => c)
    (h₂ : (mapHomotopyCategory ((truncation 2).map (Φ ≫ pullback.snd _ _))).map e =
      scalarMap _ fun _ => d) :
    (mapHomotopyCategory ((truncation 2).map (Φ ≫ sheafTensor ω a τ))).map e =
      scalarMap _ fun _ => c * d := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) := ha
  exact map_comp_tensor_scalarMap hr τ (isCoCartesianFibration_moduleFamilyProj k) Φ hz h₁ h₂

end Tensor

section Action

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {V : Over (operationTuples X).left} [InnerFibration (middleSheaves.proj k H V)]
  (τ : PointwiseTensor (moduleFamilyProj k)) {Y : FactorisationOperad.{u + 1}}
  {r : Fin (FactorisationOperad.toFinPtd.obj Y).card} (hr : ∀ s, s = r)
  {z : ((truncation 2).obj (pullback (spaceSheaves.proj V)
    (middleSheaves.proj k H V))).HomotopyCategory} {e : z ⟶ z} {c d : k}

include hr in
/-- **The action multiplies scalars.** -/
theorem map_spaceAction_scalarMap
    (hz : (indexFunctor (pullback.snd _ _ ≫ middleSheaves.proj k H V)).obj z = Y)
    (h₁ : (mapHomotopyCategory ((truncation 2).map (pullback.fst _ _))).map e =
      scalarMap _ fun _ => c)
    (h₂ : (mapHomotopyCategory ((truncation 2).map (pullback.snd _ _))).map e =
      scalarMap _ fun _ => d) :
    (mapHomotopyCategory ((truncation 2).map (spaceAction V H τ))).map e =
      scalarMap _ fun _ => c * d := by
  have k₁ : actionPair V H ≫ pullback.fst (middleSheaves.proj k H V) (middleSheaves.proj k H V) =
    pullback.fst _ _ ≫ middleSheaves.fromSpace k H V := pullback.lift_fst _ _ _
  have k₂ : actionPair V H ≫ pullback.snd (middleSheaves.proj k H V) (middleSheaves.proj k H V) =
    pullback.snd _ _ := pullback.lift_snd _ _ _
  refine map_sheafTensor_scalarMap τ hr (actionPair V H) ?_ ?_ ?_
  · refine (congrArg (fun f => (indexFunctor f).obj z) ?_).trans hz
    rw [pullback.condition, reassoc_of% k₂]
  · exact map_comp_pullback_scalarMap (hβ := pullback.lift_snd _ _ _) k₁.symm h₁
  · have key : ∀ {f : _ ⟶ middleSheaves k H V}, f = pullback.snd _ _ →
        (mapHomotopyCategory ((truncation 2).map f)).map e = scalarMap _ fun _ => d := by
      rintro _ rfl
      exact h₂
    exact key k₂

end Action

section Functors

/-- Maps over an identity keep multiplication by a scalar. -/
theorem hom_comp_scalarMap_comp_inv {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
    {k : Type u} [CommRing k] {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
    {β : W ⟶ DGAlgebra k} {x y : ((truncation 2).obj (correspondenceFamily ω β
      (moduleFamilyProj k))).HomotopyCategory} (θ : x ≅ y) (c : k) {R : O}
    (h : (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift (𝟙 R)
      θ.hom) :
    θ.hom ≫ scalarMap y (fun _ => c) ≫ θ.inv = scalarMap x fun _ => c := by
  rw [← Category.assoc, Iso.comp_inv_eq]
  refine (scalarMap_comp_of_isHomLift (𝟙 R) θ.hom (s := fun _ => c) (t := fun _ => c)
    fun j => ?_).symm
  rw [positionMap_id]
  exact congrFun (pushScalars_some fun _ => c) j

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k) (τ : PointwiseTensor (moduleFamilyProj k))
  {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B]
  (F : OneLabelFunctor A (indexFunctor (spaceSheaves.proj (spectralSpace X W))))
  (G : OneLabelFunctor B (indexFunctor (middleSheaves.proj k H (spectralSpace X W))))

/-- **Products by the action multiply scalars.** -/
theorem actionFunctor_map_scalarMap {U : A × B} {f : U ⟶ U} {c d : k}
    (h₁ : F.toFunctor.map f.1 = scalarMap _ fun _ => c)
    (h₂ : G.toFunctor.map f.2 = scalarMap _ fun _ => d) :
    (actionFunctor hH W τ F G).toFunctor.map f = scalarMap _ fun _ => c * d := by
  have : InnerFibration (middleSheaves.proj k H (spectralSpace X W)) :=
    (isCoCartesianFibration_middleSheaves (X := X) hH W).1
  have := quasicategory_middleSheaves (X := X) hH W
  have := quasicategory_actionPairs (X := X) hH W
  let h := isPullbackFunctor_fibreProduct (spaceSheaves.proj (spectralSpace X W))
    (middleSheaves.proj k H (spectralSpace X W))
  let x := OneLabelFunctor.prodObj h F G U
  have := x.isHomLift_snd
  refine map_spaceAction_scalarMap τ (Y := steps 1) (r := (0 : Fin 1))
    (fun s => Subsingleton.elim (α := Fin 1) s 0) ?_
    (e := PairOver.map h x x (𝟙 _) (F.isHomLift_map f.1) (G.isHomLift_map f.2)) ?_ ?_
  · exact (Functor.congr_obj (mapHomotopyCategory_comp_indexFunctor _ _).symm x.obj).trans
      (IsHomLift.domain_eq (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))
        (𝟙 (steps 1)) x.snd.hom)
  · rw [PairOver.map_map_fst, h₁]
    exact hom_comp_scalarMap_comp_inv x.fst c x.isHomLift_fst
  · rw [PairOver.map_map_snd, h₂]
    exact hom_comp_scalarMap_comp_inv x.snd d x.isHomLift_snd

end Functors

end SatakeTheory
