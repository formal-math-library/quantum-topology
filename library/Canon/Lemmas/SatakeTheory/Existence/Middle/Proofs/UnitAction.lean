import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ActionFunctor
import Canon.Lemmas.SatakeTheory.Existence.Pairs.ExternalValues
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StructureSheaves

/-!
# The structure sheaf acts as the identity

The structure sheaves on the tuples with a bundle for each class of labels act on the sheaves on the
middle spaces of kernels as the identity.

## Main results

* `SatakeTheory.IsStructureSheaf.exists_iso_spaceAction`
* `SatakeTheory.IsStructureSheaf.exists_iso_actionFunctor`: products of monoidal functors.
-/

universe u v₁ u₁ v₂ u₂

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {W : Prestack k} (τ : PointwiseTensor (moduleFamilyProj k))

include hH in
/-- **The structure sheaf acts as the identity** on the sheaves on the middle spaces. -/
theorem IsStructureSheaf.exists_iso_spaceAction
    [Quasicategory (middleSheaves k H (spectralSpace X W))]
    {z : (Limits.pullback (spaceSheaves.proj (spectralSpace X W))
      (middleSheaves.proj k H (spectralSpace X W))) _⦋0⦌}
    (hz : IsStructureSheaf ((pullback.fst (spaceSheaves.proj (spectralSpace X W))
      (middleSheaves.proj k H (spectralSpace X W))).app _ z))
    {y : (middleSheaves k H (spectralSpace X W)) _⦋0⦌}
    (hy : (pullback.snd (spaceSheaves.proj (spectralSpace X W))
      (middleSheaves.proj k H (spectralSpace X W))).app _ z = y) {c : FactorisationOperad.{u + 1}}
    (hc : (middleSheaves.proj k H (spectralSpace X W)).app _ y = nerveEquiv.symm c) :
    ∃ e : HomotopyCategory.mk ((spaceAction (spectralSpace X W) H τ).app _ z) ≅
      HomotopyCategory.mk y,
        (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 c) e.hom := by
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
    actionPair (spectralSpace X W) H ≫ pullback.fst _ _ = _) (op ⦋0⦌)) z
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
    actionPair (spectralSpace X W) H ≫ pullback.snd _ _ = _) (op ⦋0⦌)) z
  exact (hz.pullback _ (pullback.lift_snd _ _ _)).exists_iso_sheafTensor
    (leftFibrations_middleSpace W (leftFibrations_chains (X := X) hH).1) τ e₁ (e₂.trans hy) hc

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]
  {F : OneLabelFunctor C (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}
  {G : OneLabelFunctor D (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))}

/-- **Products of a functor with the structure sheaf** are its values. -/
theorem IsStructureSheaf.exists_iso_actionFunctor {x : (spaceSheaves (spectralSpace X W)) _⦋0⦌}
    (hx : IsStructureSheaf x) {V : C × D} (e : F.toFunctor.obj V.1 ≅ HomotopyCategory.mk x)
    (he : (indexFunctor (spaceSheaves.proj (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) e.hom) :
    ∃ θ : (actionFunctor hH W τ F G).toFunctor.obj V ≅ G.toFunctor.obj V.2,
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1))
        θ.hom := by
  have := quasicategory_middleSheaves (X := X) hH W
  have := quasicategory_actionPairs (X := X) hH W
  obtain ⟨y, hy⟩ : ∃ y : (middleSheaves k H (spectralSpace X W)) _⦋0⦌,
    HomotopyCategory.mk y = G.toFunctor.obj V.2 :=
    (HomotopyCategory.mk_surjective (G.toFunctor.obj V.2)).imp fun _ => id
  have hG := G.isHomLift_map (𝟙 V.2)
  have hc := IsHomLift.domain_eq (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))
    (𝟙 (steps 1)) (G.toFunctor.map (𝟙 V.2))
  obtain ⟨z, rfl, rfl, i, hi⟩ := OneLabelFunctor.exists_iso_external (spaceAction_proj _ H τ)
    (isCoCartesianFibration_actionPairs hH W) (fun _ => isCoCartesianEdge_spaceAction hH W τ)
    (hasTuples_spectralSheaves X W) (hasTuples_middleSheaves hH W) (hasTuples_middleSheaves hH W)
    (F := F) (G := G) (V := V) e he (eqToIso hy.symm)
    (IsHomLift.eqToHom_domain_lift_id hy.symm hc)
  rw [← hy] at hc
  obtain ⟨j, hj⟩ := hx.exists_iso_spaceAction hH τ rfl (nerveEquiv.eq_symm_apply.2 hc)
  have hj' := IsHomLift.eqToHom_domain_lift_id hy hc
  have key : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift
    (𝟙 (steps 1) ≫ 𝟙 (steps 1) ≫ 𝟙 (steps 1)) (i.hom ≫ j.hom ≫ eqToHom hy) := inferInstance
  rw [Category.comp_id, Category.comp_id] at key
  exact ⟨i ≪≫ j ≪≫ eqToIso hy, key⟩

end SatakeTheory

end
