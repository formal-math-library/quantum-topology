import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.LaumonTransform
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExteriorAdjoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.Detection

/-!
# Exterior products of sheaves

The exterior products of sheaves on a perfect Artin stack with sheaves on a prestack with a perfect
cover satisfy the Künneth formula and generate the sheaves on the product.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main definitions and results

* `MainEquivalence.exteriorSheaves`: the exterior products.
* `MainEquivalence.isExteriorProduct_sheaves`, `MainEquivalence.isGeneratingProduct_sheaves`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor CategoryTheory.Triangulated.CompactThick
open CartesianMonoidalCategory (fst snd lift lift_fst_comp_snd_comp)
open InfinityCat.SymmetricMonoidalInfinityCategory
open Limits (IsZero)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W T Y : Prestack k}

/-- Compact generators of the sheaves on a perfect Artin stack. -/
theorem hasCompactGenerators_of_isPerfectArtinStack (hW : IsPerfectArtinStack W) :
    HasCompactGenerators.{u} (StableHomotopy (isStableCategory_qcoh W)) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨_, h⟩ := exists_isPresentable_qcoh_of_isPerfectArtinStack hW
  let := preadditiveColours hm W
  let := hasShiftColours hm W
  obtain ⟨I, z, hz, hdet⟩ := exists_dualisable_generators hm hW
  refine .of_colours (hm := hm) ⟨locallySmallColours_of_isPresentable hm h, I, z, fun i => ?_, hdet⟩
  obtain ⟨P, ⟨_⟩⟩ := hz i 0
  exact (factorsFiniteSums _).prop_of_iso ((shiftFunctorZero _ ℤ).app _)
    (factorsFiniteSums_of_exactPairing hW ((z i)⟦(0 : ℤ)⟧) P)

/-- All sheaves are a part of the sheaves. -/
theorem isFullPart_id (W : Prestack k) : IsFullPart (isStableCategory_qcoh W) (𝟙 _) := by
  have h : StableHomotopy.map (isStableCategory_qcoh W) (isStableCategory_qcoh W) (𝟙 _) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
  exact ⟨isCocomplete_qcoh W, PresentableObj.preservesSmallColimits_id _, h ▸ inferInstance,
    h ▸ inferInstance⟩

/-- **The exterior product of sheaves**, for a tensor product of the sheaves on the product. -/
abbrev exteriorSheaves (m : (QCoh (prod W T) : SSet.{u + 1}) ⊗ (QCoh (prod W T) : SSet.{u + 1}) ⟶
    (QCoh (prod W T) : SSet.{u + 1})) : (QCoh T : SSet.{u + 1}) ⊗ (QCoh W : SSet.{u + 1}) ⟶
      (QCoh (prod W T) : SSet.{u + 1}) :=
  lift (fst _ _ ≫ underlyingPullback (prod.snd W T))
    (snd _ _ ≫ underlyingPullback (prod.fst W T)) ≫ m

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {m}
  (hm' : (qcohMonoidal hm (prod W T)).IsTensorProduct m)

include hm'

/-- The exterior products of sheaves are exterior products. -/
theorem isExteriorProduct_sheaves : IsExteriorProduct hm (prod.fst W T) (prod.snd W T)
    (isStableCategory_qcoh W) (isStableCategory_qcoh (prod W T)) (𝟙 _) (𝟙 _)
      (exteriorSheaves m) where
  isIso_lift := by
    have h : prod.lift (prod.fst W T) (prod.snd _ _) = 𝟙 _ := Prestack.prod.hom_ext
      (by rw [Prestack.prod.lift_fst, Category.id_comp])
      (by rw [Prestack.prod.lift_snd, Category.id_comp])
    exact h.symm ▸ (inferInstance : IsIso (𝟙 (prod W T)))
  comp_ι := ⟨m, hm', by rw [Category.comp_id, Category.id_comp]⟩
  left := isFullPart_id W
  right := isFullPart_id _
  preservesColimits := by
    rw [exteriorSheaves, lift_fst_comp_snd_comp]
    exact (preservesColimitsInEachVariable_qcoh_of_field hm _ hm').tensorHom_comp
      (preservesSmallColimits_underlyingPullback_field _)
      (preservesSmallColimits_underlyingPullback_field _)
  compact K hK := by
    have h : StableHomotopy.map (isStableCategory_qcoh W) (isStableCategory_qcoh W) (𝟙 _) = 𝟭 _ :=
      congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
    rwa [h]

variable {q : Y ⟶ T} (hq : IsPerfectCover q)

include hq

/-- **Exterior products of sheaves detect zero objects.** -/
theorem isZero_of_exteriorSheaves {F : StableHomotopy (isStableCategory_qcoh (prod W T))}
    (hF : ∀ M K (f : ((StableHomotopy.map₂ (isStableCategory_qcoh T) (isStableCategory_qcoh W)
      (isStableCategory_qcoh (prod W T)) (exteriorSheaves m)).obj M).obj K ⟶ F), f = 0) :
    IsZero F := by
  obtain ⟨L, K, h⟩ := hq.exists_detecting
  obtain ⟨F, rfl⟩ : ∃ y : (QCoh (prod W T) : SSet.{u + 1}) _⦋0⦌, hoObj y = F :=
    SSet.Truncated.HomotopyCategory.mk_surjective F
  refine h (t := prod.snd W T) (p := prod.fst W T) (prodSwap W T).isIso_hom F fun l N M hM => ?_
  have e : sheafClass M = sheafClass ((exteriorSheaves m).app (op ⦋0⦌) (K l, N)) :=
    hM.trans ((mul_comm _ _).trans ((congrArg₂ (· * ·) (pullbackClass_sheafClass _ _)
      (pullbackClass_sheafClass _ _)).trans
        (Prestack.sheafClass_tensorProduct hm hm' _ _).symm))
  obtain ⟨i⟩ := sheafClass_eq_iff.1 e
  exact ⟨fun f g => (cancel_epi i.inv).1 ((hF (hoObj (K l)) (hoObj N) (i.inv ≫ f)).trans
    (hF (hoObj (K l)) (hoObj N) (i.inv ≫ g)).symm)⟩

/-- **Exterior products of sheaves generate** the sheaves on the product with a perfect Artin
stack. -/
theorem isGeneratingProduct_sheaves (hW : IsPerfectArtinStack W)
    {hT₀ : Quasicategory (QCoh T : SSet.{u + 1})}
    (hT : InfinityCat.IsPresentable.{u} (QCoh T : SSet.{u + 1})) :
    IsGeneratingProduct hm (prod.fst W T) (prod.snd W T) (isStableCategory_qcoh W)
      (isStableCategory_qcoh (prod W T)) (𝟙 _) (𝟙 _) (exteriorSheaves m) where
  toIsExteriorProduct := isExteriorProduct_sheaves hm'
  locallySmall_sheaves := by
    obtain ⟨_, h⟩ := exists_isPresentable_qcoh_of_isPerfectArtinStack hW
    exact locallySmallColours_of_isPresentable hm h
  hasCompactGenerators := hasCompactGenerators_of_isPerfectArtinStack hW
  locallySmall := by
    obtain ⟨_, h⟩ := exists_isPresentable_qcoh_prod hW hT
    exact locallySmall_hoFunctor h.2.1
  isZero F hF := isZero_of_exteriorSheaves hm' hq hF

end MainEquivalence
