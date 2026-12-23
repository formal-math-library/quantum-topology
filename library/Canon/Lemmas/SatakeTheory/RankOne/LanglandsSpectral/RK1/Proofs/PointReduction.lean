import Canon.Lemmas.LanglandsSpectral.RK1.ApexComponents
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.SplitConeLocality

/-!
# Deformations of rigidified local systems reduced to the ground field

The square with corners `k ⊕ N[m]`, `T ⊕ N[m]`, `k` and `T` is that of a split sequence, so a left
fibration local along it with discrete loops over ordinary algebras has as components over
`k ⊕ N[m]` the components over `T ⊕ N[m]` whose image over `T` comes from `k`.  So a map from a
fibration connected over ordinary algebras is bijective onto these components for all `T` as soon
as it is so for `T = k`.

## Main definitions

* `LanglandsSpectral.pointSequence`: the split sequence `N → N → 0` over `k → T`.

## Main results

* `LanglandsSpectral.components_of_groundField`: the reduction.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat DerivedGeometry
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap)
open CommDGAlgCat
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

/-- The module zero has one action. -/
instance isCentralScalar_punit (T : Type u) [CommRing T] : IsCentralScalar T PUnit.{u + 1} :=
  ⟨fun _ _ => rfl⟩

variable (k : Type u) [Field k] (T : Type u) [CommRing T] [Algebra k T]
  (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [IsScalarTower k T N]

/-- The sequence `N → N → 0` over `k → T`. -/
def pointSequence : SplitSemilinearSequence (Algebra.ofId k T) N N PUnit.{u + 1} where
  incl := AddMonoidHom.id N
  incl_smul r x := (algebraMap_smul T r x).symm
  proj := 0
  proj_smul _ _ := rfl
  retraction := AddMonoidHom.id N
  retraction_smul r x := algebraMap_smul T r x
  lift := 0
  lift_smul _ _ := (smul_zero _).symm
  retraction_incl _ := rfl
  proj_lift _ := rfl
  incl_retraction_add_lift_proj x := add_zero x

variable [Module Tᵐᵒᵖ N] [IsCentralScalar T N] (j : ℤ)

/-- The projection followed by the zero section keeps the base. -/
theorem commQuotientMap_splitSection_apply (x : (squareZeroShift k T N j).obj.carrier) :
    (splitSection k T N j).hom.toAlgHom
        ((commQuotientMap (splitSquareZero k T N j).isDGIdeal_ann).hom.toAlgHom x) =
      (TrivSqZeroExt.inl (TrivSqZeroExt.fst (x : TrivSqZeroExt T N)) : TrivSqZeroExt T N) :=
  (DerivedGeometry.DGQuotient.desc_commQuotientMap _ _ _).trans
    (squareZeroShiftBase_apply k T N j x)

/-- The leg to `T` factors through the projection. -/
theorem commQuotientMap_comp_leftLeg :
    commQuotientMap (splitSquareZero k T N j).isDGIdeal_ann ≫ splitSection k T N j ≫
        (pointSequence k T N).leftLeg j = (pointSequence k T N).leftLeg j := by
  refine hom_ext_apply fun (x : TrivSqZeroExt T N) => ?_
  show extensionMap (AlgHom.id k T) _ (pointSequence k T N).proj_smul
      ((splitSection k T N j).hom.toAlgHom
      ((commQuotientMap (splitSquareZero k T N j).isDGIdeal_ann).hom.toAlgHom x)) =
    extensionMap (AlgHom.id k T) _ (pointSequence k T N).proj_smul x
  refine (congrArg (extensionMap (AlgHom.id k T) _ (pointSequence k T N).proj_smul)
    (commQuotientMap_splitSection_apply k T N j x)).trans ?_
  exact TrivSqZeroExt.ext (by simp) (Subsingleton.elim _ _)

variable [Module kᵐᵒᵖ N] [IsCentralScalar k N]

/-- Over the ground field the projection factors through the augmentation. -/
theorem apexFst_comp_rightLeg :
    SplitSemilinearSequence.apexFst k N j ≫ SplitSemilinearSequence.rightLeg (AlgHom.id k k) N j ≫
        commQuotientMap (splitSquareZero k k N j).isDGIdeal_ann =
      commQuotientMap (splitSquareZero k k N j).isDGIdeal_ann := by
  have h : SplitSemilinearSequence.apexFst k N j ≫
      SplitSemilinearSequence.rightLeg (AlgHom.id k k) N j =
        commQuotientMap (splitSquareZero k k N j).isDGIdeal_ann ≫ splitSection k k N j :=
    hom_ext_apply fun x => (commQuotientMap_splitSection_apply k k N j x).symm
  rw [← Category.assoc, h, Category.assoc, splitSection_commQuotientMap, Category.comp_id]

variable [CharZero k] {k}

attribute [local instance] DivisionRing.toRatAlgebra

omit [CharZero k] [Module kᵐᵒᵖ N] [IsCentralScalar k N] in
/-- The corner `T ⊕ 0` is discrete. -/
theorem deg_squareZeroShift_punit (m : ℤ) (i : ℤ) (hi : i ≠ 0) :
    (squareZeroShift k T PUnit.{u + 1} m).obj.deg i = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx => TrivSqZeroExt.ext (hx.1 hi) (Subsingleton.elim _ _)

variable {W O : Over (animatedAlgebras k : SSet.{u + 1})}

/-- **Reduction of the components of deformations to the ground field.** -/
theorem components_of_groundField (hW : leftFibrations W.hom) (hO : leftFibrations O.hom)
    (b : O ⟶ W) {m : ℕ} (hloc : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u)
      [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
      [IsScalarTower k T N] [Module kᵐᵒᵖ N] [IsCentralScalar k N],
      SSet.IsLocalAlong (coneInclusion ((pointSequence k T N).cone (m : ℤ))) W)
    (hd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) → ∀ z : Δ[0] ⟶ algebraFibre W B,
      Subsingleton (SSet.π₀ (HigherCat.hoPullback z z)))
    (hOd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      Nonempty (Unique (SSet.π₀ (algebraFibre O B))))
    (hOlift : ∀ (o : (algebraFibre O (squareZeroShift k T N m)) _⦋0⦌), ∃ o₁,
      Transports (resolvedClass (shiftNat (Algebra.ofId k T) (pointSequence k T N).incl
        (pointSequence k T N).incl_smul (m : ℤ))) o₁ o)
    (hk : Function.Injective (SSet.mapπ₀
        (overFibreMap b (resolvedPoint (squareZeroShift k k N m)))) ∧
      ∀ r o, Transports (resolvedClass (commQuotientMap (splitSquareZero k k N m).isDGIdeal_ann)) r
          ((overFibreMap b _).app _ o) →
        ∃ o', SSet.π₀.mk ((overFibreMap b (resolvedPoint (squareZeroShift k k N m))).app _ o') =
          SSet.π₀.mk r) :
    Function.Injective (SSet.mapπ₀
        (overFibreMap b (resolvedPoint (squareZeroShift k T N m)))) ∧
      ∀ r o, Transports (resolvedClass (commQuotientMap (splitSquareZero k T N m).isDGIdeal_ann)) r
          ((overFibreMap b _).app _ o) →
        ∃ o', SSet.π₀.mk ((overFibreMap b (resolvedPoint (squareZeroShift k T N m))).app _ o') =
          SSet.π₀.mk r := by
  have := animatedAlgebras.quasicategory k
  let Q := pointSequence k T N
  let c := Q.cone (m : ℤ)
  obtain ⟨hex, huniq⟩ := transports_cone c hW (hloc T N)
  have hR : ∀ i ≠ 0, (CommDGAlgCat.ofAlgebra k k).obj.deg i = ⊥ := fun i hi =>
    (Submodule.eq_bot_iff _).2 fun _ hx => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi hx
  obtain ⟨uk⟩ := hOd _ hR
  obtain ⟨uT⟩ := hOd _ (deg_squareZeroShift_punit T (m : ℤ))
  obtain ⟨o₀, -⟩ := SSet.π₀.mk_surjective (uk.default)
  constructor
  · intro t t' h
    obtain ⟨o, rfl⟩ := SSet.π₀.mk_surjective t
    obtain ⟨o', rfl⟩ := SSet.π₀.mk_surjective t'
    simp only [SSet.mapπ₀_mk] at h
    obtain ⟨o₁, h₁⟩ := hOlift o
    obtain ⟨o₁', h₁'⟩ := hOlift o'
    obtain ⟨p, hp⟩ := Transports.exists_right hO (resolvedClass c.snd) o₁
    obtain ⟨p', hp'⟩ := Transports.exists_right hO (resolvedClass c.snd) o₁'
    have e₁ : SSet.π₀.mk o₁ = SSet.π₀.mk o₁' := by
      apply hk.1
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      refine huniq (hd _ (deg_squareZeroShift_punit T (m : ℤ))) _ _ _ _ (h₁.map b) (hp.map b)
        ((h₁'.map b).congr hW rfl h.symm) ((hp'.map b).congr hW rfl ?_)
      exact congrArg (SSet.mapπ₀ (overFibreMap b _))
        ((uk.uniq (SSet.π₀.mk p')).trans (uk.uniq (SSet.π₀.mk p)).symm)
    exact (h₁.congr hO e₁ rfl).π₀_mk_eq hO h₁'
  · intro r o hr
    obtain ⟨z, hz⟩ := Transports.exists_right hO
      (resolvedClass (splitSection k T N m ≫ Q.leftLeg (m : ℤ))) o
    obtain ⟨z₀, hz₀⟩ := Transports.exists_right hO
      (resolvedClass (SplitSemilinearSequence.rightLeg (Algebra.ofId k T) PUnit.{u + 1} (m : ℤ))) o₀
    have hl : Transports (resolvedClass (Q.leftLeg (m : ℤ))) r ((overFibreMap b _).app _ z) := by
      rw [← commQuotientMap_comp_leftLeg k T N, resolvedClass_comp]
      exact hr.trans hW (hz.map b)
    obtain ⟨x, hxl, hxr⟩ := hex r _ _ hl ((hz₀.map b).congr hW rfl
      (congrArg (SSet.mapπ₀ (overFibreMap b _))
        ((uT.uniq (SSet.π₀.mk z₀)).trans (uT.uniq (SSet.π₀.mk z)).symm)))
    obtain ⟨w, hw⟩ := Transports.exists_right hO (resolvedClass
      (SplitSemilinearSequence.rightLeg (AlgHom.id k k) N (m : ℤ) ≫
        commQuotientMap (splitSquareZero k k N m).isDGIdeal_ann)) o₀
    have hxk : Transports (resolvedClass (commQuotientMap (splitSquareZero k k N m).isDGIdeal_ann))
        x ((overFibreMap b _).app _ w) := by
      rw [← apexFst_comp_rightLeg k N, resolvedClass_comp]
      exact hxr.trans hW (hw.map b)
    obtain ⟨ok, hok⟩ := hk.2 x w hxk
    obtain ⟨o', ho'⟩ := Transports.exists_right hO (resolvedClass c.fst) ok
    exact ⟨o', ((ho'.map b).congr hW hok rfl).π₀_mk_eq hW hxl⟩

end SatakeTheory.RankOne.LanglandsSpectral

end
