import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectsIso
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.Detection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.ProductPresentable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.TwistedDetection
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TwistedExterior
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.AdjointGeneration

/-!
# Exterior products generate half-twisted crystals with a parameter

Let `L` be a line on a prestack `W` and let the de Rham prestack of `T` have a perfect cover.  The
exterior products of crystals on `W` half-twisted by `L` with crystals on `T` generate the crystals
on `W × T` half-twisted along `W` under small colimits, as soon as these and the half-twisted
crystals on `W` form presentable infinity-categories.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.1.

## Main results

* `SatakeTheory.CoarseFunctor.exists_exteriorFunctor`: exterior products with a crystal on `T`.
* `SatakeTheory.CoarseFunctor.IsPerfectCover.generatesUnderColimits_twistedExteriorCrystals`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory DerivedGeometry
  DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack LanglandsStatement InfinityCat
  LanglandsTheory SatakeTheory.Tori
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open Limits (IsZero)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

/-- The de Rham prestack of a product is the product of those of its factors. -/
theorem isIso_lift_deRham_prod (W T : ClassicalPrestack k) :
    IsIso (prod.lift (ClassicalPrestack.deRhamMap (X := W.prod T) (fiberProductSnd _ _))
      (ClassicalPrestack.deRhamMap (fiberProductFst _ _))) := by
  have := isIso_deRhamProdComparison W T
  have : IsIso (prod.lift (prod.snd W.deRham T.deRham) (prod.fst W.deRham T.deRham)) :=
    (prodSwap W.deRham T.deRham).isIso_hom
  have h : prod.lift (ClassicalPrestack.deRhamMap (X := W.prod T) (fiberProductSnd _ _))
      (ClassicalPrestack.deRhamMap (fiberProductFst _ _)) =
        deRhamProdComparison W T ≫ prod.lift (prod.snd _ _) (prod.fst _ _) := prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst, prod.lift_fst, deRhamProdComparison_snd])
    (by rw [Category.assoc, prod.lift_snd, prod.lift_snd, deRhamProdComparison_fst])
  rw [h]
  infer_instance

variable [CharZero k] {W : ClassicalPrestack k} (L : StackLine W) {T : ClassicalPrestack k}

/-- **The exterior products of half-twisted crystals with a crystal** on another prestack form a
functor that preserves small colimits. -/
theorem exists_exteriorFunctor (K : (QCoh T.deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ f : (halfTwisted L : SSet.{u + 1}) ⟶ (halfTwistedProd L T : SSet.{u + 1}),
      PreservesSmallColimits.{u} f ∧ ∀ F, sheafClass (f.app _ F).1 =
        pullbackClass (ClassicalPrestack.deRhamMap (fiberProductFst _ _)) (sheafClass F.1) *
          pullbackClass (ClassicalPrestack.deRhamMap (fiberProductSnd _ _)) (sheafClass K) := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  let Z := ((squareRootGerbe L).prod T).deRham
  have hZ : Quasicategory (QCoh Z : SSet.{u + 1}) := quasicategory_qcoh _
  let p : Z ⟶ (squareRootGerbe L).deRham := ClassicalPrestack.deRhamMap (fiberProductFst _ _)
  let t : Z ⟶ T.deRham := ClassicalPrestack.deRhamMap (fiberProductSnd _ _)
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (pullbackClass t (sheafClass K))
  obtain ⟨P, hP⟩ := Operators.exists_tensorProduct (qcohMonoidal hm Z)
  let g : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1}) :=
    underlyingPullback p ≫ CartesianMonoidalCategory.lift (𝟙 _) (SSet.const O) ≫ P
  have hg F : sheafClass (g.app _ F) =
      pullbackClass p (sheafClass F) * pullbackClass t (sheafClass K) := by
    let N := (underlyingPullback p).app _ F
    rw [pullbackClass_sheafClass, ← hO, ← sheafClass_tensorProduct hm hP]
    exact congrArg (fun b => sheafClass (P.app _ (N, b))) (SSet.const_app_vertex O N)
  let f : (halfTwisted L : SSet.{u + 1}) ⟶ (halfTwistedProd L T : SSet.{u + 1}) :=
    Subcomplex.lift ((halfTwisted L).ι ≫ g) (range_le_fullSubcomplex _ fun F =>
      (vertex_mem_fullSubcomplex_iff _).1 (mem_halfTwistedProd_of_sheafClass L T F.2 K (hg F.1)))
  have hf : f ≫ (halfTwistedProd L T).ι = (halfTwisted L).ι ≫ g := Subcomplex.lift_ι _ _
  have h := PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_halfTwisted_ι L)
    (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_underlyingPullback_field p)
      ((preservesColimitsInEachVariable_qcoh_of_field hm Z hP).1 O))
  exact ⟨f, Generation.preservesSmallColimits_of_comp_ι _ f (Eq.mpr (congrArg _ hf) h),
    fun F => hg F.1⟩

/-- **Exterior products generate** the crystals half-twisted along the first factor if the second
factor has a perfect cover. -/
theorem IsPerfectCover.generatesUnderColimits_twistedExteriorCrystals {Y : Prestack k}
    {q : Y ⟶ T.deRham} (hq : IsPerfectCover q) {hL₀ : Quasicategory (halfTwisted L : SSet.{u + 1})}
    (hL : InfinityCat.IsPresentable.{u} (halfTwisted L : SSet.{u + 1}))
    {hT₀ : Quasicategory (halfTwistedProd L T : SSet.{u + 1})}
    (hT : InfinityCat.IsPresentable.{u} (halfTwistedProd L T : SSet.{u + 1})) :
    GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      (twistedExteriorCrystals L T) := by
  have := quasicategory_qcoh ((squareRootGerbe L).prod T).deRham
  obtain ⟨I, K, hK⟩ := hq.exists_detecting
  choose f hf hc using fun i => exists_exteriorFunctor L (K i)
  obtain ⟨E⟩ := nonempty_fullyFaithful_hoFunctor (F := (halfTwistedProd L T).ι)
    (isFullyFaithful_fullSubcomplex_ι _).toQuasicategory
  have := E.full
  have := E.faithful
  refine (generatesUnderColimits_of_preservesSmallColimits (isStableCategory_halfTwistedProd L T) hT
    (isStableCategory_halfTwisted L) hL hf fun N hN => ?_).mono ?_
  · obtain ⟨N, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
    refine IsZero.of_full_of_faithful_of_isZero (hoFunctor.map (halfTwistedProd L T).ι).toFunctor _
      (hK (isIso_lift_deRham_prod (squareRootGerbe L) T) N.1 fun i F M hM =>
        subsingleton_hom_of_halfTwisted L T N.2 (K i) (fun F hF M hM => ?_) hM)
    obtain ⟨e⟩ := sheafClass_eq_iff.1 (hM.trans (hc i ⟨F, hF⟩).symm)
    exact (E.homEquiv.trans (e.symm.homCongr (Iso.refl _))).subsingleton_congr.1
      (hN i (hoObj ⟨F, hF⟩))
  · rintro s ⟨i, F, ⟨e⟩⟩
    obtain ⟨F, rfl⟩ := Truncated.HomotopyCategory.mk_surjective F
    exact ⟨F, K i, (sheafClass_eq_iff.2
      ⟨(hoFunctor.map (halfTwistedProd L T).ι).toFunctor.mapIso e.symm⟩).trans (hc i F)⟩

end SatakeTheory.CoarseFunctor

end
