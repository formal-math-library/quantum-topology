import Canon.Lemmas.ComparisonTheorems.TCPresentation.FirstPower.TrivialFibrations
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.DeltaPowerEvaluation
import Canon.Lemmas.InfinityCat.Proofs.CompositeAlgebraColimits
import Canon.Lemmas.InfinityCat.Proofs.PowerColimits
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilySegal
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.LevelRealisations

/-!
# Geometric realisations of composite algebras

Let tensor products in a symmetric monoidal infinity-category keep geometric realisations. Then the
simplicial infinity-category of its composite algebras has geometric realisations of arrows, and
composition keeps them.

## Main results

* `Supplements.hasGoodRelativeTensorProducts_deltaPower`
* `Supplements.PointedMorita.hasRealisations`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Supplements

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V}

/-- The first power of a symmetric monoidal infinity-category, with any number of tensor products,
has good relative tensor products if the infinity-category itself has. -/
theorem hasGoodRelativeTensorProducts_deltaPower (hq : IsSymmetricMonoidal q)
    (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r) (n : ℕ) :
    IsDeltaMonoidal n (deltaPower.proj q n (1 : ℕ)) ∧
      ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
        IsUnderlyingMonoidal (deltaPower.proj q n (1 : ℕ)) k r →
          HasGoodRelativeTensorProducts r := by
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} n)
  have hC := isDeltaMonoidal_of_isPullback_cut sq hq
  obtain ⟨e, he, hr⟩ :=
    exists_trivialFibration_deltaPower_one q hq.isCoCartesianFibration ⟨_, sq⟩
  refine ⟨he ▸ ComparisonTheorems.TCPresentation.isDeltaMonoidal_comp_of_rlp hr hC, fun k D r hk => ?_⟩
  obtain ⟨-, t, sq'⟩ := hk
  rw [← he] at sq'
  have sq₁ := IsPullback.of_hasPullback (pullback.snd q (NDelta.cut.{u} n)) (NDelta.incl.{u} k)
  have w₁ : (t ≫ e) ≫ pullback.snd q (NDelta.cut.{u} n) = r ≫ NDelta.incl.{u} k := by
    rw [Category.assoc, sq'.w]
  have e₁ := sq₁.lift_snd _ _ w₁
  have top : IsPullback t (sq₁.lift _ _ w₁) e (pullback.fst _ _) :=
    IsPullback.of_bot (by rw [e₁]; exact sq') (sq₁.lift_fst _ _ w₁).symm sq₁
  exact e₁ ▸ ComparisonTheorems.TCPresentation.hasGoodRelativeTensorProducts_comp_of_rlp
    (MorphismProperty.of_isPullback top hr)
      (hg _ _ (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨_, sq⟩ ⟨hC, _, sq₁⟩))

namespace PointedMorita

variable {n : ℕ} (P : PointedMorita q w n) (h : IsPointing q w) (hn : 1 ≤ n)
include h hn

/-- **Geometric realisations of composite algebras**: the arrows between them have geometric
realisations and composition keeps these, if the tensor products of the symmetric monoidal
infinity-category do. -/
theorem hasRealisations (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q) :
    HasRealisations (lastFamily (P.plain.obj (1 : ℕ))) := by
  have hs := h.isSymmetricMonoidal
  obtain ⟨-, β, -⟩ := P.exists_family_iso h hn (1 : ℕ)
  obtain ⟨hp, hg⟩ :=
    hasGoodRelativeTensorProducts_deltaPower hs h.hasGoodRelativeTensorProducts n
  have hcol := hq.hasColimitsOfShape_fibre_deltaPower (n := n) (k := (1 : ℕ))
  have hF {s t : (NDelta.{u} n) _⦋0⦌} (f : SSet.Edge s t) :
      ∃ F, IsAssociatedFunctor (deltaPower.proj q n (1 : ℕ)) f F ∧
        PreservesColimitsOfShape (NDelta.{u} 1) F :=
    have ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp.isCoCartesianFibration f
    ⟨F, hF, hq.preservesColimitsOfShape_deltaPower isSifted_nDelta_one f hF⟩
  refine hasRealisations_of_levels (P.isSegalFamily h hn) (fun k => ?_) fun {k l} f => ?_
  · refine HasColimitsOfShape.of_iso (β.app (op ⦋k⦌)).symm fun d => ?_
    obtain ⟨c, x, hd, hc, -⟩ :=
      exists_isColimitCocone_composites hp hg isSifted_nDelta_one hcol hF d
    exact ⟨c, x, hd, hc⟩
  · have key := (preservesColimitsOfShape_restrAlg hp hg isSifted_nDelta_one hcol hF
      ((exists_predStable_deltaPower hs hn h.hasGoodRelativeTensorProducts).1 (1 : ℕ))
        ((lastShape n).map f)).iso_comp_iso (β.app (op l)) (β.app (op k)).symm
    have e := β.hom.naturality f.op
    refine (congrArg (PreservesColimitsOfShape (NDelta.{u} 1)) ?_).mp key
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ β.inv.app (op k)) e.symm)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (β.hom_inv_id_app (op k))).trans
        (Category.comp_id _)))

end PointedMorita

end Supplements

end
