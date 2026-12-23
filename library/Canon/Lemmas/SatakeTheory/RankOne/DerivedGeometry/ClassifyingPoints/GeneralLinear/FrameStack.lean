import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SectionsUniversal
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameFamilies
import Canon.Lemmas.InfinityCat.MarkedFamiliesTransport
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.FlatDescent.DescentCones

/-!
# The derived stack of single modules

Given flat descent over semifree algebras, the left fibration of single modules over semifree
algebras is equivalent, over the comparison with animated algebras, to a derived stack: the
families of single modules of a model over animated algebras of the family of modules.

## Main results

* `DerivedGeometry.Frame.exists_singleModuleStack`: the derived stack of single modules.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Frame

open _root_.DerivedGeometry _root_.DerivedGeometry.Frame

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The derived stack of single modules.** -/
theorem exists_singleModuleStack (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k,
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) augmentationIndex = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) cosimplicialInclusion)) :
    ∃ S : Over (animatedAlgebras k : SSet.{u + 1}), IsDerivedStack S ∧
      ∃ Φ : singleModuleFamilies k ⟶ S.left, InfinityCat.IsEquivalence Φ ∧
        Φ ≫ S.hom =
          markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0] ≫ toAnimated k := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory ((animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}) :=
    quasicategory_tensorObj _ _
  obtain ⟨XM, qM, j, hqM, hj, hw⟩ := (isCoCartesianFamily_moduleFamilyProj k).exists_replacement hT
  let χ : (animatedAlgebras k : SSet.{u + 1}) ⟶ _ := lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))
  obtain ⟨Φ, hΦ, -, hΦp⟩ := exists_isEquivalence_markedFamilies (χ := singlePosition k) (χ' := χ)
    (isCoCartesianFibration_moduleFamilyProj k) hqM.1 (hT.whiskerRight _) hj hw hT
    (by simp only [χ, singlePosition, comp_lift, lift_whiskerRight, Category.comp_id,
      Category.id_comp, SSet.comp_const]) Δ[0]
  refine ⟨Over.mk (markedFamiliesProj qM χ Δ[0]), ?_, Φ, hΦ, hΦp⟩
  refine isDerivedStack_markedFamilies hqM.1 χ (fun c => ?_) Δ[0]
  have e := isStablyExtendable_of_isEquivalence_restrict hqM.1 _ _
    (isEquivalence_restrict_descentCone hT hflat hqM.1 hj hw c) (NFin.pt.{u + 1} 1)
  rw [lift_whiskerRight, Category.id_comp] at e
  rw [comp_lift, Category.comp_id, SSet.comp_const]
  exact e

end SatakeTheory.RankOne.DerivedGeometry.Frame

end
