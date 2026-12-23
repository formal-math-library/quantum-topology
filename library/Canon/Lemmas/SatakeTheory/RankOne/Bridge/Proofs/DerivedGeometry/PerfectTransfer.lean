import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.VectRigid.Proofs.Rigid
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.PerfectFromProjections

/-!
# Perfection along equivalences of sheaves

An Artin stack is perfect when it has a map, along which pullback of sheaves is an equivalence, to
a prestack whose sheaves are compactly generated with the dualisable ones as compact objects.  So
the path replacement of a map of perfect stacks is perfect (Ben-Zvi, Francis and Nadler, Section
3).

## Main results

* `DerivedGeometry.Prestack.IsPerfectArtinStack.of_isEquivalence`: transfer.
* `DerivedGeometry.Prestack.pathReplacement.isPerfectArtinStack`: path replacements.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open scoped Cardinal

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (hsm : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    IsSymmetricMonoidal (modProj (algebraVertex R)))
  (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @InfinityCat.IsPresentable.{u} (moduleCategory R) h)
  (hst : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsStableCategory (moduleCategory R))
  (hmod : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (K : SSet.{u + 1}),
    (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (modProj (algebraVertex R)))
  (hadj : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
    ∃ (F : (DerivedGeometry.Mod (algebraVertex R) : SSet.{u + 1}) ⟶
      DerivedGeometry.Mod (algebraVertex S))
      (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
      IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
        F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
          (underlying (modProj (algebraVertex R))).ι ≫ F ∧
        ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
          Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
            (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
              (InducedCategory.homMk G)))

include hq hsm hmod hpres hst hadj in
/-- **Perfection passes along equivalences of sheaves.** -/
theorem IsPerfectArtinStack.of_isEquivalence {W A : Prestack k} (e : W ⟶ A) (hW : IsArtinStack W)
    (hA : InfinityCat.IsCompactlyGenerated.{u} (QCoh A : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ InfinityCat.IsDualisable (qcohProj A) x)
    (he : InfinityCat.IsEquivalence (underlyingPullback e)) : IsPerfectArtinStack W := by
  obtain ⟨hA₀, hW₀, G, hFG, hGF⟩ := id he
  have hG : InfinityCat.IsEquivalence G := ⟨hW₀, hA₀, underlyingPullback e, hGF.symm, hFG.symm⟩
  obtain ⟨hstW, hcol, -⟩ := qcoh_stable_cocomplete hq.1 hpres hst hadj W
  refine ⟨hW, ⟨hW₀, (hG.isPresentableRelativeTo_iff ℵ₀).2 hA.1.2⟩, fun x => ⟨fun hx => ?_,
    fun hx => isCardinalCompact_of_isDualisable_of_preservesColimits (C := qcohMonoidal hq W)
      (fun _ hT => preservesColimitsInEachVariable_qcoh hq hsm hpres hst hmod hadj W hT)
      (fun z hz => ?_) hx⟩⟩
  · obtain ⟨i⟩ := hGF.nonempty_iso_hoFunctor
    refine Operators.isDualisable_of_iso (C := qcohMonoidal hq W) ?_
      (Operators.isDualisable_map (C := qcohMonoidal hq A) (D := qcohMonoidal hq W)
        (isSymMonFunctor_pullback hq e) ((hA.2 _).1 ((hG.isCardinalCompact_iff ℵ₀ x).2 hx)))
    exact (i.app (Truncated.HomotopyCategory.mk x)).symm
  · obtain ⟨zA, hzA⟩ := exists_unitObject (qcohMonoidal hq A)
    obtain ⟨i⟩ := nonempty_iso_app_of_isUnitObject (C := qcohMonoidal hq A)
      (D := qcohMonoidal hq W) (isSymMonFunctor_pullback hq e) hzA hz
    exact isCardinalCompact_of_retract ⟨i.inv, i.hom, i.inv_hom_id⟩
      ((he.isCardinalCompact_iff ℵ₀ zA).2 ((hA.2 _).2 (Operators.isDualisable_of_isUnitObject hzA)))

include hq hsm hmod hpres hst hadj in
/-- **The path replacement of a map of perfect Artin stacks is perfect.** -/
theorem pathReplacement.isPerfectArtinStack {X Y : Prestack k} (g : X ⟶ Y)
    (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y) :
    IsPerfectArtinStack (pathReplacement g) := by
  have := hq.1.1
  have := quasicategory_moduleFamily k
  exact IsPerfectArtinStack.of_isEquivalence hq hsm hpres hst hmod hadj
    (fibreProduct.snd (𝟙 Y) g) (isArtinStack_fibreProduct (𝟙 Y) g hY.1 hX.1 hY.1) hX.2
    (pathReplacement.isEquivalence_underlyingPullback_snd g)

end SatakeTheory.RankOne.DerivedGeometry.Prestack
