import Canon.Lemmas.CategoryTheory.Triangulated.IdempotentSplitting
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.HeckeTwistRestricts
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeInvolution
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.CentralSign
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ColourClasses

/-!
# Exterior products of half-twisted crystals detect half-twisted crystals

A crystal on a product that is half-twisted along the first factor and receives no maps from the
exterior products of half-twisted crystals with a given crystal on the second factor receives none
from the exterior products of any crystals with it: the sign of the square roots splits the first
factor into a half-twisted part and a part that it fixes.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.1.

## Main results

* `SatakeTheory.CoarseFunctor.subsingleton_hom_of_halfTwisted`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsStatement LanglandsTheory.Hecke
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

section Colours

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  (Y : Prestack k)

/-- Idempotents split in the monoidal homotopy category of sheaves. -/
theorem isIdempotentComplete_colours :
    IsIdempotentComplete (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))) := by
  have h : IsIdempotentComplete (hoFunctor.obj (Prestack.QCoh Y : SSet.{u + 1})) := by
    obtain ⟨_, _, _, _, _, _, -, -, hcop, -, -⟩ := Prestack.exists_triangulated_qcohHo (k := k)
    have : Limits.HasCoproductsOfShape (ULift.{u} ℕ) (Prestack.qcohHo.obj (op Y)) := hcop Y _
    have : Limits.HasCoproductsOfShape ℕ (Prestack.qcohHo.obj (op Y)) :=
      Limits.hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
    exact Triangulated.IdempotentSplitting.isIdempotentComplete_of_hasCoproducts
      (C := Prestack.qcohHo.obj (op Y))
  have : (sheafToColours hm Y).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hm Y)
  exact (Idempotents.isIdempotentComplete_iff_of_equivalence
    (sheafToColours hm Y).asEquivalence).1 h

end Colours

variable {W : ClassicalPrestack k} (L : StackLine W) (T : ClassicalPrestack k)

attribute [local instance] quasicategory_sheaves preadditiveSheaves preadditiveSheafColours
  monoidalPreadditive_sheafColours additive_sheafToColours

/-- **Exterior products of half-twisted crystals suffice** to test crystals that are half-twisted
along the first factor. -/
theorem subsingleton_hom_of_halfTwisted
    {Z : (QCoh ((squareRootGerbe L).prod T).deRham : SSet.{u + 1}) _⦋0⦌}
    (hZ : Z ∈ (halfTwistedProd L T).obj (op ⦋0⦌)) (K : (QCoh T.deRham : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ F ∈ (halfTwisted L).obj (op ⦋0⦌), ∀ M, sheafClass M =
      pullbackClass (ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductFst _ _))
          (sheafClass F) *
        pullbackClass (ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd _ _))
          (sheafClass K) → Subsingleton (hoObj M ⟶ hoObj Z))
    {F : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    {M : (QCoh ((squareRootGerbe L).prod T).deRham : SSet.{u + 1}) _⦋0⦌} (hM : sheafClass M =
      pullbackClass (ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductFst _ _))
          (sheafClass F) *
        pullbackClass (ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd _ _))
          (sheafClass K)) : Subsingleton (hoObj M ⟶ hoObj Z) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let Y := (squareRootGerbe L).prod T
  let p₁ : Y.deRham ⟶ (squareRootGerbe L).deRham :=
    ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductFst _ _)
  let p₂ : Y.deRham ⟶ T.deRham :=
    ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd _ _)
  have : (sheafToColours hm Y.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hm Y.deRham)
  let c (X : Prestack k) (x : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
      Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm X)) :=
    (sheafToColours hm X).obj (hoObj x)
  let K' := (pullbackColourMap hm p₂).obj (c _ K)
  let Φ := pullbackColourMap hm p₁ ⋙ tensorRight K'
  have hΦ : ∀ F M, sheafClass M =
      pullbackClass p₁ (sheafClass F) * pullbackClass p₂ (sheafClass K) →
        Nonempty (Φ.obj (c _ F) ≅ c _ M) := fun F M hM => by
    refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (Eq.trans ?_ hM.symm)
    refine (Skeleton.toSkeleton_tensorObj _ _).trans ?_
    rw [toSkeleton_pullbackColourMap hm, toSkeleton_pullbackColourMap hm]
  have hadd₁ : (pullbackColourMap hm p₁).Additive := additive_pullbackColours hm p₁
  have hadd : Φ.Additive := inferInstance
  let β := prodNegCentre (k := .of k) L T
  have hβ : β * β = 1 := prodNegCentre_mul_self (k := .of k) L T
  have hγ := gerbeCentre_mul_self L
  have := isIdempotentComplete_colours hm (squareRootGerbe L).deRham
  obtain ⟨e⟩ := hΦ F M hM
  have hsF : IsIso (𝟙 (c _ F) + 𝟙 (c _ F)) := by
    let x : hoFunctor.obj (underlyingSSet (qcohMonoidal hm (squareRootGerbe L).deRham)) := hoObj F
    have h₀ : IsIso (𝟙 x + 𝟙 x) := @Prestack.isIso_id_add_id k _ _ (squareRootGerbe L).deRham
      (preadditiveSheaves hm (squareRootGerbe L).deRham) (hoObj F)
    have h₁ : (sheafToColours hm (squareRootGerbe L).deRham).map (𝟙 x + 𝟙 x) =
        𝟙 (c _ F) + 𝟙 (c _ F) := by
      rw [Functor.map_add, CategoryTheory.Functor.map_id]
    rw [← h₁]
    infer_instance
  have hK' : centralSign hm Y β hβ K' = 𝟙 K' :=
    centralSign_eq_id hm β hβ (ClassicalPrestack.fiberProductSnd _ _) (fun _ => rfl) _
  have hZ' : centralSign hm Y β hβ (c _ Z) = -𝟙 _ :=
    (centralSign_eq_neg_iff hm β hβ Z).2 ((vertex_mem_fullSubcomplex_iff _).1 hZ)
  have key : ∀ f : Φ.obj (c _ F) ⟶ c _ Z, f = 0 := fun f => by
    refine eq_zero_of_involution Φ (centralSign_comp_self hm (squareRootGerbe L) (gerbeCentre L)
      hγ (c _ F)) ?_ fun {G} i r hir hi => ?_
    · have h₁ : Φ.map (centralSign hm (squareRootGerbe L) (gerbeCentre L) hγ (c _ F)) =
          centralSign hm Y β hβ (Φ.obj (c _ F)) := by
        refine Eq.trans ?_ (centralSign_tensor hm Y β hβ _ K').symm
        rw [hK', tensorHom_id]
        exact congrArg (· ▷ K') (map_centralSign hm β hβ (ClassicalPrestack.fiberProductFst _ _)
          (gerbeCentre L) hγ (fun _ => rfl) _)
      rw [h₁, ← centralSign_naturality, hZ', Preadditive.comp_neg, Category.comp_id]
    · obtain ⟨G₀, ⟨j⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hm (squareRootGerbe L).deRham) G
      have hG : j.hom ≫ centralSign hm (squareRootGerbe L) (gerbeCentre L) hγ G = -j.hom := by
        rw [← Category.comp_id (centralSign _ _ _ _ G), ← hir,
          ← reassoc_of% (centralSign_naturality hm (squareRootGerbe L) (gerbeCentre L) hγ i),
          reassoc_of% hi, Preadditive.neg_comp, hir, Preadditive.comp_neg, Category.comp_id]
      have hG₀ : G₀ ∈ (halfTwisted L).obj (op ⦋0⦌) := by
        refine (vertex_mem_fullSubcomplex_iff _).2 ((centralSign_eq_neg_iff hm (gerbeCentre L) hγ
        G₀).1 ?_)
        rw [← cancel_mono j.hom, ← centralSign_naturality]
        exact hG.trans (by rw [Preadditive.neg_comp, Category.id_comp])
      obtain ⟨M₀, hM₀⟩ := exists_sheafClass_eq
        (pullbackClass p₁ (sheafClass G₀) * pullbackClass p₂ (sheafClass K))
      obtain ⟨e₀⟩ := hΦ G₀ M₀ hM₀
      have := h G₀ hG₀ M₀ hM₀
      have h₂ : e₀.inv ≫ Φ.map j.hom ≫ Φ.map i ≫ f = 0 :=
        ((Functor.FullyFaithful.ofFullyFaithful (sheafToColours hm Y.deRham)).homEquiv
          (X := hoObj M₀) (Y := hoObj Z)).subsingleton_congr.1 this |>.elim _ _
      rwa [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_left_eq_zero] at h₂
  refine ⟨fun f g => (sheafToColours hm Y.deRham).map_injective ?_⟩
  rw [← cancel_epi e.hom]
  exact (key _).trans (key _).symm

end SatakeTheory.CoarseFunctor

end
