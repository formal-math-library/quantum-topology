import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.DerivedGeometry.BaseChange.Extensions
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.DerivedGeometry.SmoothDescent.IdempotentCovers
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.UnitLocus
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCoproduct
import Canon.Lemmas.InfinityCat.MarkedDescent.BaseChange
import Canon.Lemmas.InfinityCat.ProductHoEquivalence

/-!
# Sheaves on prestacks with disjoint pieces

Let maps `σ i` to a prestack `T` reach every dg point of `T` over a non-zero algebra exactly once.
Then a morphism of sheaves on `T` is determined by its pullbacks along the `σ i`.

## Main results

* `InfinityCat.MarkedPair.isIso_piLift_restriction`: sections over a disjoint union.
* `DerivedGeometry.Prestack.eq_of_forall_sheafPullback_eq`: morphisms of sheaves.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
  InfinityCat

noncomputable section

namespace InfinityCat.MarkedPair

variable {K S X : SSet.{u}} (q : X ⟶ S) {ι : Type} {C : ι → SSet.{u}} (a : ∀ i, C i ⟶ K)

/-- **Sections over a disjoint union** are the families of sections over the pieces. -/
theorem isIso_piLift_restriction (v : K ⟶ S)
    (ha : ∀ n, Function.Bijective fun p : Σ i, (C i).obj n => (a p.1).app n p.2) :
    IsIso (Pi.lift fun i => restriction q (a i) (rfl : a i ≫ v = a i ≫ v)) := by
  have ha' : ∀ n, Function.Bijective fun p : Σ i : ULift.{u} ι, (C i.down).obj n =>
      (a p.1.down).app n p.2 := fun n => by
    refine ⟨?_, fun z => ?_⟩
    · rintro ⟨⟨i⟩, x⟩ ⟨⟨j⟩, y⟩ h
      cases (ha n).1 (a₁ := ⟨i, x⟩) (a₂ := ⟨j, y⟩) h
      rfl
    · obtain ⟨⟨i, x⟩, h⟩ := (ha n).2 z
      exact ⟨⟨⟨i⟩, x⟩, h⟩
  let P := ∏ᶜ fun i => (sectionsOver q (a i ≫ v) : SSet.{u})
  let F : ∀ i, C i ⊗ P ⟶ X := fun i => C i ◁ Pi.π _ i ≫
    sectionFamily q (fst (C i) Δ[0] ≫ a i ≫ v) (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨l, hl⟩ := exists_whiskerRight_comp_eq (fun i : ULift.{u} ι => a i.down) ha'
    fun i => F i.down
  obtain ⟨G, hG⟩ := exists_hom_sectionsAt (q := q) (g := fst K Δ[0] ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) l
    (whiskerRight_comp_jointly_injective (fun i : ULift.{u} ι => a i.down) ha' fun i => by
      rw [reassoc_of% (hl i), Category.assoc, sectionFamily_comp, baseAt_fst, baseAt_fst,
        whiskerLeft_fst_assoc, whiskerRight_fst_assoc]) fun e y => by
      obtain ⟨⟨i, e⟩, rfl⟩ := (ha _).2 e
      let π := Pi.π (fun i => (sectionsOver q (a i ≫ v) : SSet.{u})) i
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hl ⟨i⟩) (op ⦋1⦌))
        (show (C i ⊗ P) _⦋1⦌ from (e, P.σ 0 y))
      refine (congrArg (IsCoCartesianEdge q) (h.trans ?_)).mpr
        (isCoCartesianEdge_sectionFamily (q := q) (g := fst (C i) Δ[0] ≫ a i ≫ v)
          (t := stdSimplex.obj₀Equiv.symm 0) e (π.app _ y))
      exact congrArg (fun w => (sectionFamily q (fst (C i) Δ[0] ≫ a i ≫ v)
        (stdSimplex.obj₀Equiv.symm 0)).app _ (e, w)) (SSet.σ_naturality_apply π 0 y)
  have hlift : ∀ i, C i ◁ G ≫ C i ◁ restriction q (a i) (rfl : a i ≫ v = a i ≫ v) ≫
      sectionFamily q (fst (C i) Δ[0] ≫ a i ≫ v) (stdSimplex.obj₀Equiv.symm 0) = F i := fun i => by
    rw [restriction_family, whisker_exchange_assoc, hG]
    exact hl ⟨i⟩
  refine ⟨G, sectionsAt_hom_ext (whiskerRight_comp_jointly_injective
    (fun i : ULift.{u} ι => a i.down) ha' fun i => ?_), Pi.hom_ext _ _ fun i =>
      sectionsAt_hom_ext ?_⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hG, ← whisker_exchange_assoc]
    refine (congrArg (C i.down ◁ _ ≫ ·) (hl i)).trans ?_
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Pi.lift_π, restriction_family,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [Category.assoc, Pi.lift_π, MonoidalCategory.whiskerLeft_comp, Category.assoc, hlift,
      Category.id_comp]

end InfinityCat.MarkedPair

namespace DerivedGeometry.Prestack

open InfinityCat.MarkedPair

variable {k : Type u} [Field k] [CharZero k] {T : Prestack k} {ι : Type} {U : ι → Prestack k}
  (σ : ∀ i, U i ⟶ T)

/-- **Morphisms of sheaves are determined on disjoint pieces** that together have all dg points
over non-zero algebras. -/
theorem eq_of_forall_sheafPullback_eq
    (hσ : ∀ (n : SimplexCategoryᵒᵖ), ∀ x ∈ (InfinityCat.fullSubcomplex (dgPoints T : SSet.{u + 1})
      (nontrivialObjects (dgPoints.algebra T))).obj n,
        ∃! p : Σ i, (dgPoints (U i) : SSet.{u + 1}).obj n, (dgPointsMap (σ p.1)).app n p.2 = x)
    {M N : qcohHo.obj (op T)} {φ ψ : M ⟶ N}
    (h : ∀ i, (sheafPullback (σ i)).map φ = (sheafPullback (σ i)).map ψ) : φ = ψ := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have hL : SSet.leftFibrations (dgPoints.algebra T) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints T) T.2
  let B := nontrivialObjects (dgPoints.algebra T)
  let j := (InfinityCat.fullSubcomplex (dgPoints T : SSet.{u + 1}) B).ι
  choose a ha sq using fun i => exists_isPullback_fullSubcomplex_preimage (dgPointsMap (σ i)) B
  have hj : IsEquivalence (restriction (moduleOneProj k) j (rfl : j ≫ dgPoints.algebra T = _)) :=
    Descends.of_isPullback isPullback_moduleOneProj hM (descends_nontrivialObjects hL)
  have hbij : ∀ n, Function.Bijective fun p : Σ i, (InfinityCat.fullSubcomplex
      (dgPoints (U i) : SSet.{u + 1}) {x | (dgPointsMap (σ i)).app _ x ∈ B} : SSet.{u + 1}).obj n =>
        (a p.1).app n p.2 := fun n => by
    refine ⟨?_, fun z => ?_⟩
    · rintro ⟨i, x⟩ ⟨i', x'⟩ h
      have hx : ∀ (i) (x : (InfinityCat.fullSubcomplex (dgPoints (U i) : SSet.{u + 1})
          {x | (dgPointsMap (σ i)).app _ x ∈ B} : SSet.{u + 1}).obj n),
          (dgPointsMap (σ i)).app n x.1 = ((a i).app n x).1 := fun i x =>
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ha i) n) x).symm
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj ((hσ n _ ((a i).app n x).2).unique (y₁ := ⟨i, x.1⟩)
        (y₂ := ⟨i', x'.1⟩) (hx i x) ((hx i' x').trans (congrArg Subtype.val h.symm)))
      exact congrArg (Sigma.mk i) (Subtype.ext (eq_of_heq h'))
    · obtain ⟨⟨i, x⟩, hx, -⟩ := hσ n z.1 z.2
      obtain ⟨w, -, hw⟩ := Types.exists_of_isPullback
        ((sq i).map ((CategoryTheory.evaluation _ _).obj n)) x z hx
      exact ⟨⟨i, w⟩, hw⟩
  let F := fun i => (sectionsAlong hM T rfl ≫ restriction (moduleOneProj k) j rfl) ≫
    restriction (moduleOneProj k) (a i) (rfl : a i ≫ j ≫ dgPoints.algebra T = _)
  have := isIso_sectionsAlong hM (rfl : dgPoints.algebra T = _)
  have := isIso_piLift_restriction (moduleOneProj k) a (j ≫ dgPoints.algebra T) hbij
  have : ∀ i, Quasicategory (sectionsOver (moduleOneProj k) (a i ≫ j ≫ dgPoints.algebra T)) :=
    fun i => quasicategory_sectionsOver hq.1 _
  have := quasicategory_qcoh T
  have := quasicategory_sectionsOver hq.1 (j ≫ dgPoints.algebra T)
  have hF : IsEquivalence (Pi.lift F) := by
    have e : Pi.lift F = (sectionsAlong hM T rfl ≫ restriction (moduleOneProj k) j rfl) ≫
        Pi.lift fun i => restriction (moduleOneProj k) (a i) rfl := Pi.hom_ext _ _ fun i => by
      rw [Pi.lift_π, Category.assoc, Pi.lift_π]
    rw [e]
    exact ((isEquivalence_of_isIso _).comp hj).comp (isEquivalence_of_isIso _)
  have := isEquivalence_pi'_of_isEquivalence_pi_lift hF
  refine (Functor.pi' fun i => SSet.Truncated.mapHomotopyCategory
    ((truncation 2).map (F i))).map_injective (funext fun i => ?_)
  have hι : (InfinityCat.fullSubcomplex (dgPoints (U i) : SSet.{u + 1})
      {x | (dgPointsMap (σ i)).app _ x ∈ B}).ι ≫ dgPoints.algebra (U i) =
        a i ≫ j ≫ dgPoints.algebra T := by
    rw [← dgPointsMap_algebra (σ i), ← Category.assoc, ← ha i, Category.assoc]
  have e : F i = underlyingPullback (σ i) ≫ sectionsAlong hM (U i) rfl ≫
      restriction (moduleOneProj k) _ hι := by
    refine Eq.trans ?_ ((congrArg (· ≫ restriction (moduleOneProj k) _ hι)
      (sectionsAlong_comp_restriction hM (σ i) rfl rfl (dgPointsMap_algebra (σ i)))).trans
        (Category.assoc _ _ _))
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    rw [restriction_comp, restriction_comp]
    congr 2
    exact ha i
  have hcomp := congrArg Cat.Hom.toFunctor ((congrArg hoFunctor.map e).trans
    (hoFunctor.map_comp _ _))
  exact (CategoryTheory.Functor.congr_hom hcomp φ).trans ((congrArg (fun f => _ ≫
    (hoFunctor.map (sectionsAlong hM (U i) rfl ≫ restriction (moduleOneProj k) _
      hι)).toFunctor.map f ≫ _) (h i)).trans (CategoryTheory.Functor.congr_hom hcomp ψ).symm)

end DerivedGeometry.Prestack

end
