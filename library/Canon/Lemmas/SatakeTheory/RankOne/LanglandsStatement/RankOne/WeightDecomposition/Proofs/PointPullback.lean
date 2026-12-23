import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.WeightDecomposition.Proofs.ClassifyingStackWeights
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.WeightDecomposition.Proofs.ForgetFaithful

/-!
# Pullback between the point and a classifying stack of a linearly reductive group

Pullback along the trivial torsor is faithful on homotopy categories of sheaves, so pullback from
the point to the classifying stack is fully faithful: its unit is invertible.

## Main results

* `DerivedGeometry.faithful_pullback_trivialTorsor`
* `DerivedGeometry.fullyFaithful_pullback_toPoint`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [SplitMonoCategory (Comod.{u, u, u} k H)] {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}

/-- **Pullback along the trivial torsor is faithful** on homotopy categories. -/
theorem faithful_pullback_trivialTorsor (hη : IsClassifyingStack k H η)
    {π : Prestack.point k ⟶ Z} (hπ : IsTrivialTorsorPoint k H η π) :
    (hoFunctor.map (Prestack.underlyingPullback π)).toFunctor.Faithful := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  obtain ⟨-, ⟨L, p, l, hp, hl, h⟩, ⟨L₀, p₀, l₀, hp₀, hl₀, h₀⟩, hall⟩ :=
    qcoh_classifyingStack_equiv_representations_proved k H
  obtain ⟨F, Φ, -, J, ⟨hΦ, he⟩, -, ⟨hJ, -, -⟩, ⟨hF, -⟩, hFe, hFΦ, -⟩ :=
    hall Z η π hη hπ L p l L₀ p₀ l₀ hp hl h hp₀ hl₀ h₀
  have hM := isCoCartesianFamily_moduleFamilyProj k
  let ev := Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k)
  have hev : (ev ≫ J) ≫ p₀ = Prestack.qcohProj (Prestack.point k) :=
    (Category.assoc ev J p₀).trans ((congrArg (ev ≫ ·) hJ.1).trans (Prestack.evaluation_proj _ _))
  have hFΦ' : (F ≫ Φ) ≫ p₀ = Prestack.qcohProj Z := by rw [Category.assoc, hΦ.1, hF.1]
  have hπE : (Prestack.pullback π ≫ ev ≫ J) ≫ p₀ = Prestack.qcohProj Z := by
    rw [Category.assoc, hev, Prestack.pullback_proj]
  have key := hFΦ.fibreMap (hF := hFΦ') (hG := hπE) (NFin.pt 1)
  have e₁ : InfinityCat.fibreMap (F ≫ Φ) hFΦ' (NFin.pt 1) =
      InfinityCat.underlyingMap F hF.1 ≫ InfinityCat.fibreMap Φ hΦ.1 (NFin.pt 1) := by
    rw [← cancel_mono (underlying p₀).ι]
    simp only [Category.assoc, InfinityCat.fibreMap, InfinityCat.underlyingMap,
      Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  have e₂ : InfinityCat.fibreMap (Prestack.pullback π ≫ ev ≫ J) hπE (NFin.pt 1) =
      Prestack.underlyingPullback π ≫ InfinityCat.underlyingMap (ev ≫ J) hev := by
    rw [← cancel_mono (underlying p₀).ι]
    simp only [Category.assoc, InfinityCat.fibreMap, InfinityCat.underlyingMap,
      Prestack.underlyingPullback, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  rw [e₁, e₂] at key
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hp₀.isCoCartesianFibration.1
  have : Quasicategory (underlying p₀ : SSet.{u + 1}) := quasicategory_fibre p₀ _
  have := (Prestack.isSymmetricMonoidal_qcohProj hM Z).isCoCartesianFibration.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) := quasicategory_fibre _ _
  have : Quasicategory (fibre (Prestack.qcohProj Z) (NFin.pt 1) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  obtain ⟨θ⟩ := key.nonempty_iso_hoFunctor
  have := isEquivalence_hoFunctor_map (isEquivalence_underlyingMap_of_isEquivalence
    (Prestack.isSymmetricMonoidal_qcohProj hM Z) hp hF.1 hFe)
  have : (hoFunctor.map (InfinityCat.fibreMap Φ hΦ.1 (NFin.pt 1))).toFunctor.Faithful :=
    h.faithful_fibreMap h₀ hl.1 hΦ.1 he
  have : (hoFunctor.map (InfinityCat.underlyingMap F hF.1) ≫
      hoFunctor.map (InfinityCat.fibreMap Φ hΦ.1 (NFin.pt 1))).toFunctor.Faithful :=
    inferInstanceAs ((hoFunctor.map (InfinityCat.underlyingMap F hF.1)).toFunctor ⋙
      (hoFunctor.map (InfinityCat.fibreMap Φ hΦ.1 (NFin.pt 1))).toFunctor).Faithful
  exact Functor.Faithful.of_comp_iso
    (eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm ≪≫ θ.symm ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))

/-- **Pullback from the point to the classifying stack is fully faithful** on homotopy
categories. -/
theorem fullyFaithful_pullback_toPoint (hη : IsClassifyingStack k H η) :
    (hoFunctor.map (Prestack.underlyingPullback (Prestack.toPoint Z))).toFunctor.Full ∧
      (hoFunctor.map (Prestack.underlyingPullback (Prestack.toPoint Z))).toFunctor.Faithful := by
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k H (isEquivalence_toAnimated (k := k)) η
  have := faithful_pullback_trivialTorsor hη hπ
  let P := (hoFunctor.map (Prestack.underlyingPullback (Prestack.toPoint Z))).toFunctor
  let Q := (hoFunctor.map (Prestack.underlyingPullback π)).toFunctor
  have e : P ⋙ Q = 𝟭 _ := by
    refine (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans ?_
    rw [← Prestack.underlyingPullback_comp,
      show π ≫ Prestack.toPoint Z = 𝟙 _ from ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        ((Category.comp_id _).symm.trans ((Over.w _).trans ((Over.w _).symm.trans
          (Category.comp_id _))))),
      Prestack.underlyingPullback_id, hoFunctor.map_id]
    rfl
  have : (P ⋙ Q).Full := e ▸ inferInstance
  have : (P ⋙ Q).Faithful := e ▸ inferInstance
  exact ⟨Functor.Full.of_comp_faithful P Q, Functor.Faithful.of_comp P Q⟩

end SatakeTheory.RankOne.DerivedGeometry

end
