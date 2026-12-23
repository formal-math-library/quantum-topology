import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Products
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorGenerators
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TwistedExterior
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.UntwistProduct

/-!
# Exterior products of half-twisted crystals

If a line on a prestack is trivialised and exterior products generate the crystals on the product
with another prestack, then those of half-twisted crystals generate the half-twisted ones.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.1.

## Main results

* `SatakeTheory.Tori.generatesUnderColimits_halfTwistedProd`: exterior products generate.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack LanglandsStatement
  InfinityCat LanglandsTheory

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k]

/-- The crystals on a product that are exterior products. -/
def exteriorCrystals (W T : ClassicalPrestack k) :
    Set ((QCoh (W.prod T).deRham : SSet.{u + 1}) _⦋0⦌) :=
  {N | ∃ E G, sheafClass N =
    pullbackClass (ClassicalPrestack.deRhamMap (fiberProductFst _ _)) (sheafClass E) *
      pullbackClass (ClassicalPrestack.deRhamMap (fiberProductSnd _ _)) (sheafClass G)}

variable {W T : ClassicalPrestack k} {L : StackLine W}

/-- Exterior products in one order generate if those in the other do. -/
theorem generatesUnderColimits_deRham_prod
    (h : GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      {M : (QCoh (prod T.deRham W.deRham) : SSet.{u + 1}) _⦋0⦌ | ∃ E G, sheafClass M =
        pullbackClass (prod.fst T.deRham W.deRham) (sheafClass E) *
          pullbackClass (prod.snd T.deRham W.deRham) (sheafClass G)}) :
    GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      (exteriorCrystals W T) := by
  have := quasicategory_dgAlgebra k
  have := (isStableCategory_qcoh (prod T.deRham W.deRham)).quasicategory
  have := (isStableCategory_qcoh (W.prod T).deRham).quasicategory
  let s : (W.prod T).deRham ⟶ prod T.deRham W.deRham := deRhamProdComparison W T ≫
    prod.lift (prod.snd _ _) (prod.fst _ _)
  have h₁ : s ≫ prod.fst _ _ = ClassicalPrestack.deRhamMap (fiberProductSnd _ _) := by
    rw [Category.assoc, prod.lift_fst, deRhamProdComparison_snd]
  have h₂ : s ≫ prod.snd _ _ = ClassicalPrestack.deRhamMap (fiberProductFst _ _) := by
    rw [Category.assoc, prod.lift_snd, deRhamProdComparison_fst]
  have : IsIso s := by
    have := isIso_deRhamProdComparison W T
    have : IsIso (prod.lift (prod.snd W.deRham T.deRham) (prod.fst W.deRham T.deRham)) :=
      (prodSwap W.deRham T.deRham).isIso_hom
    infer_instance
  refine (generatesUnderColimits_image (CoarseFunctor.isEquivalence_underlyingPullback_of_isIso
    (isCoCartesianFamily_moduleFamilyProj k) s) h).mono ?_
  rintro _ ⟨M, ⟨E, G, hM⟩, rfl⟩
  refine ⟨G, E, ?_⟩
  rw [← pullbackClass_sheafClass, hM, map_mul, pullbackClass_pullbackClass,
    pullbackClass_pullbackClass, h₁, h₂, mul_comm]

variable (T)

/-- **Exterior products generate** the crystals half-twisted along the first factor, as soon as they
generate the crystals on the product, if the line is trivialised. -/
theorem generatesUnderColimits_halfTwistedProd (e : StackLine.Iso (StackLine.trivial W) L)
    (h : GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      (exteriorCrystals W T)) :
    GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      (twistedExteriorCrystals L T) := by
  have hΘ := isEquivalence_halfTwistedProd_prodSection T e
  obtain ⟨hq₁, hq₂, Ξ, hΞ, hΞ'⟩ := id hΘ
  refine (generatesUnderColimits_image (F := Ξ) ⟨hq₂, hq₁, _, hΞ'.symm, hΞ.symm⟩ h).mono ?_
  rintro _ ⟨N, ⟨E, G, hN⟩, rfl⟩
  obtain ⟨-, _, Γ, -, hΓ⟩ := isEquivalence_halfTwisted_sqrtSection e
  let F := Γ.app _ E
  have hF : pullbackClass (ClassicalPrestack.deRhamMap (sqrtSection e)) (sheafClass F.1) =
      sheafClass E := (pullbackClass_sheafClass _ _).trans
    (sheafClass_eq_iff.2 (nonempty_hoObj_iso_of_areNaturallyEquivalent hΓ E))
  obtain ⟨M, hM⟩ := exists_sheafClass_eq
    (pullbackClass (ClassicalPrestack.deRhamMap (fiberProductFst _ _)) (sheafClass F.1) *
      pullbackClass (ClassicalPrestack.deRhamMap (fiberProductSnd _ _)) (sheafClass G))
  let M' : (halfTwistedProd L T : SSet.{u + 1}) _⦋0⦌ :=
    ⟨M, mem_halfTwistedProd_of_sheafClass L T F.2 G hM⟩
  refine ⟨F, G, Eq.trans ?_ hM⟩
  have hN' : sheafClass (((halfTwistedProd L T).ι ≫
      ClassicalPrestack.dmodPullback (prodSection T e)).app _ M') = sheafClass N := by
    refine (pullbackClass_sheafClass
      (ClassicalPrestack.deRhamMap (prodSection T e)) M).symm.trans ?_
    rw [hM, map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass, deRhamMap_comp_eq,
      deRhamMap_comp_eq, prodSection_comp_fst, prodSection_comp_snd, ← deRhamMap_comp_eq,
      ← pullbackClass_pullbackClass, hF, hN]
  obtain ⟨i⟩ := ZeroOnPoint.map_iso Ξ (sheafClass_eq_iff.1 hN')
  obtain ⟨j⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hΞ M'
  exact sheafClass_eq_iff.2 (ZeroOnPoint.map_iso (halfTwistedProd L T).ι ⟨i.symm ≪≫ j.symm⟩)

end SatakeTheory.Tori
