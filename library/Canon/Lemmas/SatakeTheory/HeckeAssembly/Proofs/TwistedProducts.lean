import Canon.LanglandsStatement.Hecke.Twist
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.LanglandsTheory.Hecke.CentrePoints
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.SignPush

/-!
# The sign of an involution on a tensor product of crystals

Let an involution of a classical prestack over the identities of algebras act by minus one on one
crystal, and let the other members of a tuple be pulled back along maps that kill the involution.
Then it acts by minus one on their tensor product.

## Main results

* `SatakeTheory.exists_eq_pointLoop`: loops of an involution are its loops at dg points.
* `SatakeTheory.isNegatedBy_tensor`: the sign of a tensor product.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral LanglandsStatement
  LanglandsTheory.Hecke
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry.Prestack (qcohMonoidal)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (Y : ClassicalPrestack k) (β : Y.baseCenter) (hβ : β * β = 1)

/-- The element of order two of the monoid of powers of an involution. -/
abbrev involution : ULift.{u + 1} ℤˣ := ⟨-1⟩

theorem involution_mul_self : (involution : ULift.{u + 1} ℤˣ) * involution = 1 :=
  ULift.ext _ _ (by simp [involution])

/-- A loop of an involution at a dg point is one of its loops. -/
theorem pointLoop_mem_automorphismLoops (v : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌) :
    pointLoop Y.deRham (centrePoints (involutionHom.{u} β hβ)) involution v ∈
      automorphismLoops β.1.app := by
  refine ⟨v.1.1.1.1.obj 0, v.1.1.1.2, v.1.2, Prod.ext ?_ rfl, rfl⟩
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (involutionHom.{u} β hβ ⟨-1⟩).1.app (v.1.1.1.1.obj 0) ≫ v.1.1.1.1.map (𝟙 0) = _
  rw [involutionHom_neg_one]
  exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

/-- **The loops of an involution** are its loops at dg points. -/
theorem exists_eq_pointLoop {e : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋1⦌}
    (he : e ∈ automorphismLoops β.1.app) :
    e = pointLoop Y.deRham (centrePoints (involutionHom.{u} β hβ)) involution
      ((Prestack.dgPoints Y.deRham : SSet.{u + 1}).δ 1 e) := by
  obtain ⟨P, a, R, h₁, h₂⟩ := he
  obtain ⟨⟨⟨⟨p, b⟩, hpb⟩, S⟩, hS⟩ := e
  obtain ⟨rfl, rfl⟩ : p = ComposableArrows.mk₁ (β.1.app P) ∧ b = (animatedAlgebras k).σ 0 a :=
    Prod.ext_iff.1 h₁
  obtain rfl : S = (DGAlgebra k).σ 0 R := h₂
  refine (centrePoints_loop _ _ _ _ ?_ ?_ ?_).symm
  · exact congrArg (fun γ : Y.baseCenter => ComposableArrows.mk₁ (γ.1.app P))
      (involutionHom_neg_one.{u} β hβ).symm
  · exact congrArg ((animatedAlgebras k).σ 0) (δ_comp_σ_succ_apply (0 : Fin 1) a).symm
  · exact congrArg ((DGAlgebra k).σ 0) (δ_comp_σ_succ_apply (0 : Fin 1) R).symm

variable [CharZero k]

attribute [local instance] quasicategory_sheaves preadditiveSheaves preadditiveSheafColours
  monoidalPreadditive_sheafColours

/-- The loops of an involution negate a crystal exactly when its element of order two does. -/
theorem forall_isNegatedBy_iff (F : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌) :
    (∀ e ∈ automorphismLoops β.1.app, Prestack.IsNegatedBy Y.deRham F e) ↔
      ∀ v, Prestack.IsNegationEdge ((Prestack.dgPoints.algebra Y.deRham).app _ v)
        ((Prestack.sectionMap Y.deRham F).app _ v)
        ((Prestack.sectionMap Y.deRham F).app _
          (pointLoop Y.deRham (centrePoints (involutionHom.{u} β hβ)) involution v)) := by
  constructor
  · intro h v
    have h' := h _ (pointLoop_mem_automorphismLoops Y β hβ v)
    dsimp only [Prestack.IsNegatedBy] at h'
    have e : (Prestack.dgPoints Y.deRham : SSet.{u + 1}).δ 1
        (pointLoop Y.deRham (centrePoints (involutionHom.{u} β hβ)) involution v) = v :=
      (MonoidAction.actEdge _ (lift_basePoint_centrePoints _) involution v).src_eq
    rwa [e] at h'
  · intro h e he
    have := h ((Prestack.dgPoints Y.deRham : SSet.{u + 1}).δ 1 e)
    rwa [← exists_eq_pointLoop Y β hβ he] at this

include hβ in
/-- **The sign of a tensor product**: if an involution acts by minus one on one member of a tuple
and the others are pulled back along maps that kill it, it acts by minus one on the product. -/
theorem isNegatedBy_tensor {n : ℕ}
    {s : (Prestack.QCohTensor Y.deRham : SSet.{u + 1}) _⦋0⦌}
    {A : Fin n → (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    {B : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} (π : ∀ i, SSet.Edge s (A i).1)
    (hπ : ∀ i, IsCoCartesianEdge (Prestack.qcohProj Y.deRham) (π i).edge ∧
      (Prestack.qcohProj Y.deRham).app _ (π i).edge = (NFin.rho.{u + 1} n i).edge)
    (θ : SSet.Edge s B.1)
    (hθ : IsCoCartesianEdge (Prestack.qcohProj Y.deRham) θ.edge ∧
      (Prestack.qcohProj Y.deRham).app _ θ.edge = (NFin.fold.{u + 1} n).edge)
    (j : Fin n) (hj : ∀ e ∈ automorphismLoops β.1.app, Prestack.IsNegatedBy Y.deRham (A j) e)
    (hne : ∀ i, i ≠ j → ∃ (W : ClassicalPrestack k) (F : Y.toBasedCategory ⥤ᵇ W.toBasedCategory)
      (C : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌), (∀ P, F.map (β.1.app P) = 𝟙 _) ∧
        (ClassicalPrestack.dmodPullback F).app _ C = A i) :
    ∀ e ∈ automorphismLoops β.1.app, Prestack.IsNegatedBy Y.deRham B e := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let Z := Y.deRham
  let G := centrePoints (involutionHom.{u} β hβ)
  have hG := lift_basePoint_centrePoints (involutionHom.{u} β hβ)
  have hGa := centrePoints_algebra (involutionHom.{u} β hβ)
  have hP := isOperatorCategory_homotopyIndex (qcohMonoidal hm Z)
  rw [forall_isNegatedBy_iff Y β hβ] at hj ⊢
  refine (transHom_eq_neg_iff Z G hG hGa hm involution_mul_self B).1 ?_
  have hj' := (transHom_eq_neg_iff Z G hG hGa hm involution_mul_self (A j)).2 hj
  have hC := monoidalPreadditive_sheafColours hm Z
  have hlift : (homotopyIndex (qcohMonoidal hm Z).proj).IsHomLift (FinPtd.fold.{u + 1} n)
      (edgeClass (qcohMonoidal hm Z) θ) :=
    isHomLift_homMk (projNerve (qcohMonoidal hm Z)) _ _ hθ.2
  have hs := IsHomLift.domain_eq (homotopyIndex (qcohMonoidal hm Z).proj) (FinPtd.fold.{u + 1} n)
    (edgeClass (qcohMonoidal hm Z) θ)
  refine transHom_eq_neg_of_tuple hP
    (sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra Z) G hG hGa involution)
    (sectionsIndex_map_centre _ _ G hG hGa involution)
    (z := fun i => (sheafToColours hm Z).obj (SSet.hoObj (A i)))
    (π := fun i => edgeClass (qcohMonoidal hm Z) (π i)) ?_ ?_
    (m := edgeClass (qcohMonoidal hm Z) θ) ?_ ?_ j hj' ?_
  · exact fun i => (isUniversalArrow_edgeClass (qcohMonoidal hm Z) (hπ i).1).isStronglyCocartesian
      (isHomLift_homMk (projNerve (qcohMonoidal hm Z)) _ _ (hπ i).2)
  · exact hs
  · exact isUniversalArrow_edgeClass (qcohMonoidal hm Z) hθ.1
  · intro i
    have e : eqToHom hs.symm ≫ (homotopyIndex (qcohMonoidal hm Z).proj).map
        (edgeClass (qcohMonoidal hm Z) θ) ≫ eqToHom ((sheafToColours hm Z).obj (SSet.hoObj B)).2 =
          FinPtd.fold.{u + 1} n := by
      rw [IsHomLift.fac' (homotopyIndex (qcohMonoidal hm Z).proj) (FinPtd.fold.{u + 1} n)
        (edgeClass (qcohMonoidal hm Z) θ)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)
    exact congrFun e i
  · intro i hi
    obtain ⟨W, F, C, hF, hC⟩ := hne i hi
    have hfix : G ≫ Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F) =
        fst _ _ ≫ Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F) := by
      refine (centrePoints_natural (involutionHom.{u} β hβ) 1 F fun m a => ?_).symm.trans ?_
      · obtain ⟨m⟩ := m
        rcases Int.units_eq_one_or m with rfl | rfl
        · exact (congrArg (fun z : Y.baseCenter => F.map (z.1.app a))
            (map_one (involutionHom.{u} β hβ))).trans (F.map_id _)
        · exact (congrArg (fun z : Y.baseCenter => F.map (z.1.app a))
            (involutionHom_neg_one.{u} β hβ)).trans (hF a)
      · rw [centrePoints_one, whiskerRight_fst]
    have key := sectionsCentre_app_eq_id (moduleFamilyProj k) (Prestack.dgPoints.algebra W.deRham)
      (Prestack.dgPoints.algebra Z) G hG hGa
      (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F)) (Prestack.dgPointsMap_algebra _) hfix
      involution (HomotopyCategory.mk C.1)
    have e : (sectionsPullback (moduleFamilyProj k)
        (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F))
          (Prestack.dgPointsMap_algebra _)).app (op ⦋0⦌) C.1 = (A i).1 := by
      rw [sectionsPullback_dgPointsMap]
      exact congrArg Subtype.val hC
    have gen : ∀ x : (sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra Z)) _⦋0⦌,
        x = (A i).1 →
        (sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra Z) G hG hGa involution).app
            (HomotopyCategory.mk x) = 𝟙 _ →
          (sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra Z) G hG hGa
            involution).app (HomotopyCategory.mk (A i).1) = 𝟙 _ := by
      rintro x rfl h
      exact h
    exact gen _ e key

end SatakeTheory
