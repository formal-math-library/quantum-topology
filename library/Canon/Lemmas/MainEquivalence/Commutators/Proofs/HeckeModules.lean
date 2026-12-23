import Canon.Lemmas.InfinityCat.RelativeLocalization.CartesianCounit
import Canon.Lemmas.MainEquivalence.Commutators.ModuleImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HomotopyColours
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions
import Canon.Lemmas.SatakeTheory.Tori.Fibres.SatakeFibre
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.PlainFibreMaps
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances

/-!
# Hecke colours and representations acting on modules

The objects of the automorphic family without scalars are pairs of Hecke colours and a module.  Over
the sources of a Satake map they are pairs of representations and a module.  The Satake map keeps
what acts, and the modules without colours are the same on both sides.

## Main definitions and results

* `SatakeTheory.MainEquivalence.plainSource`: representations as Hecke colours.
* `SatakeTheory.MainEquivalence.isColouring_satakeFamily`,
  `SatakeTheory.MainEquivalence.isColouring_globalAutomorphicFamily`: the pairs.
* `SatakeTheory.MainEquivalence.keepsActions_plainSource`,
  `SatakeTheory.MainEquivalence.identifiesModules_plainSource`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsTheory LanglandsSpectral SatakeTheory.ModuleFibre
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
  {BG : Prestack k} (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))

/-- The colours over the sources of a Satake map, as Hecke colours. -/
def plainSource : plainPart (satakeFamily.proj hχ S) ⟶
    plainPart (globalAutomorphicFamily.proj χ hχ) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ S) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

variable {S} (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hS hG hL hA

/-- Representations acting on modules. -/
theorem isColouring_satakeFamily : IsColouring (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S)) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  exact isColouring_mapHo (.of_isPullback (.of_hasPullback _ _) hQ)
    (isCoCartesianFibration_representationFamily X BG)
    (plainPart_colours (satakeFamily_colours_proj hχ hS))
    (isCoCartesianEdge_plainPart_colours hQ
      (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hA))
    fun X => exists_value_satakeFamily hχ hS hG hL hA X.toModule (fun _ => rfl)
      Function.bijective_id _

omit hS in
/-- Hecke colours acting on modules. -/
theorem isColouring_globalAutomorphicFamily :
    IsColouring (indexFunctor (automorphicFamily.proj k H X))
      (indexFunctor (plainProj (globalAutomorphicFamily.proj χ hχ)))
      (mapHo (pullback.fst _ _ ≫ globalAutomorphicFamily.keepColours χ hχ)) := by
  exact isColouring_mapHo (.of_isPullback (.of_hasPullback _ _) hA)
    (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA)
    (plainPart_colours (globalAutomorphicFamily.keepColours_proj χ hχ))
    (isCoCartesianEdge_plainPart_colours hA (isCoCartesianEdge_keepColours hL hA))
    fun X => exists_value_of_identifiesFibre X.toModule (identifiesFibre_forgetting hχ hG hL hA
      (PlainOperator.toHecke.map X.toModule) rfl (fun _ => rfl) Function.bijective_id) _

/-- The Satake map keeps what acts. -/
theorem keepsActions_plainSource : KeepsActions (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
    (indexFunctor (automorphicFamily.proj k H X))
    (indexFunctor (plainProj (globalAutomorphicFamily.proj χ hχ)))
    (mapHo (pullback.fst _ _ ≫ globalAutomorphicFamily.keepColours χ hχ)) (mapHo S)
    (mapHo (plainSource hχ S)) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hr := isCoCartesianFibration_representationFamily X BG
  have hr' := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have sQ := IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke)
  have sA := IsPullback.of_hasPullback (globalAutomorphicFamily.proj χ hχ)
    (nerveMap PlainOperator.toHecke)
  have hq : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) := .of_isPullback sQ hQ
  have hq' : IsCoCartesianFibration (plainProj (globalAutomorphicFamily.proj χ hχ)) :=
    .of_isPullback sA hA
  have := hr.1
  have := hr'.1
  have := hq.1
  have := hq'.1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have := quasicategory_of_innerFibration (plainProj (satakeFamily.proj hχ S))
  have := quasicategory_of_innerFibration (plainProj (globalAutomorphicFamily.proj χ hχ))
  refine ⟨keepsLifts_mapHo hr hS.choose fun {e} he =>
      (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hr' _).2 (hS.choose_spec.1 e
        ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hr e).1 he)),
    keepsLifts_mapHo hq (pullback.lift_snd _ _ _) fun {e} he => .of_isPullback sA ?_, ?_⟩
  · have h := isCoCartesianEdge_fst_satakeFamily hS hG hL hA _
      (hQ.isCoCartesianEdge_app_of_isPullback sQ he)
    have e₁ : plainSource hχ S ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ S :=
      pullback.lift_fst _ _ _
    exact (congrArg (IsCoCartesianEdge _) (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ _)
      e)).mpr h
  · have e₁ : plainSource hχ S ≫ pullback.fst _ _ ≫ globalAutomorphicFamily.keepColours χ hχ =
        (pullback.fst _ _ ≫ pullback.snd _ S) ≫ S := by
      rw [plainSource, pullback.lift_fst_assoc, Category.assoc, Category.assoc, pullback.condition]
    exact (SegalFibration.mapHo_comp _ _).symm.trans
      ((congrArg mapHo e₁).trans (SegalFibration.mapHo_comp _ _))

/-- Modules without colours over the sources of a Satake map are modules. -/
theorem identifiesModules_plainSource :
    IdentifiesModules (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (indexFunctor (plainProj (globalAutomorphicFamily.proj χ hχ)))
        (mapHo (plainSource hχ S)) := by
  intro t M M' hM hM' f hf
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hq : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hQ
  have hq' : IsCoCartesianFibration (plainProj (globalAutomorphicFamily.proj χ hχ)) :=
    .of_isPullback (.of_hasPullback _ _) hA
  have := hq.1
  have := hq'.1
  have := quasicategory_of_innerFibration (plainProj (satakeFamily.proj hχ S))
  have := quasicategory_of_innerFibration (plainProj (globalAutomorphicFamily.proj χ hχ))
  have hs : plainSource hχ S ≫ plainProj (globalAutomorphicFamily.proj χ hχ) =
    plainProj (satakeFamily.proj hχ S) := pullback.lift_snd _ _ _
  -- the fibres agree
  let s := nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} t)
  have h₁ : IsIso (InfinityCat.fibreMap (plainSource hχ S) hs s) := by
    have h₀ := isIso_fibreMap_of_card_eq_zero (hχ := hχ) (S := S) hS.choose
      (Y := (PlainOperator.moduleObject.{u + 1} t).operator) rfl
    have e : InfinityCat.fibreMap (plainSource hχ S) hs s ≫
        (plainFibreIso (globalAutomorphicFamily.proj χ hχ) (PlainOperator.moduleObject t)).hom =
        (plainFibreIso (satakeFamily.proj hχ S) (PlainOperator.moduleObject t)).hom ≫
          InfinityCat.fibreMap (p := satakeFamily.proj hχ S)
            (q := globalAutomorphicFamily.proj χ hχ) (pullback.fst _ S) rfl _ := by
      refine (cancel_mono (fibre _ _).ι).1 ?_
      have e₁ : InfinityCat.fibreMap (plainSource hχ S) hs s ≫ (fibre _ _).ι =
        (fibre _ _).ι ≫ plainSource hχ S := Subcomplex.lift_ι _ _
      have e₂ : InfinityCat.fibreMap (p := satakeFamily.proj hχ S)
          (q := globalAutomorphicFamily.proj χ hχ) (pullback.fst _ S) rfl
            (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} t).operator) ≫ (fibre _ _).ι =
        (fibre _ _).ι ≫ pullback.fst _ S := Subcomplex.lift_ι _ _
      rw [Category.assoc, Category.assoc, plainFibreIso_hom_ι, reassoc_of% e₁, e₂,
        plainFibreIso_hom_ι_assoc, plainSource, pullback.lift_fst]
    have : IsIso (InfinityCat.fibreMap (plainSource hχ S) hs s ≫ (plainFibreIso
        (globalAutomorphicFamily.proj χ hχ) (PlainOperator.moduleObject t)).hom) := by
      rw [e]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      (plainFibreIso (globalAutomorphicFamily.proj χ hχ) (PlainOperator.moduleObject t)).hom
  let L : (indexFunctor (plainProj (satakeFamily.proj hχ S))).Fiber
      (PlainOperator.moduleObject.{u + 1} t) ⥤
      (indexFunctor (plainProj (globalAutomorphicFamily.proj χ hχ))).Fiber
        (PlainOperator.moduleObject.{u + 1} t) :=
    Functor.Fiber.inducedFunctor (F := Functor.Fiber.fiberInclusion ⋙ mapHo (plainSource hχ S))
      ((congrArg (Functor.Fiber.fiberInclusion ⋙ ·)
        ((SegalFibration.mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor hs))).trans
          Functor.Fiber.fiberInclusion_comp_eq_const)
  have h₂ : fibreToFiber (plainProj (satakeFamily.proj hχ S)) s ⋙ L =
      mapHo (InfinityCat.fibreMap (plainSource hχ S) hs s) ⋙
        fibreToFiber (plainProj (globalAutomorphicFamily.proj χ hχ)) s := by
    refine fiber_functor_ext ?_
    have e₁ : InfinityCat.fibreMap (plainSource hχ S) hs s ≫ (fibre _ _).ι =
        (fibre _ _).ι ≫ plainSource hχ S := Subcomplex.lift_ι _ _
    exact (SegalFibration.mapHo_comp _ _).symm.trans
      ((congrArg mapHo e₁.symm).trans (SegalFibration.mapHo_comp _ _))
  have : L.IsEquivalence := by
    have := quasicategory_fibre (plainProj (satakeFamily.proj hχ S)) s
    have := quasicategory_fibre (plainProj (globalAutomorphicFamily.proj χ hχ)) s
    have hS := isEquivalence_fibreToFiber (plainProj (satakeFamily.proj hχ S)) s
    have hA := isEquivalence_fibreToFiber (plainProj (globalAutomorphicFamily.proj χ hχ)) s
    have h₃ : (mapHo (InfinityCat.fibreMap (plainSource hχ S) hs s)).IsEquivalence :=
      isEquivalence_hoFunctor_map (isEquivalence_of_isIso _)
    have h₄ := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₃ hA
    rw [← h₂] at h₄
    exact @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ (fibreToFiber _ s) L hS h₄
  let a : (indexFunctor (plainProj (satakeFamily.proj hχ S))).Fiber
      (PlainOperator.moduleObject.{u + 1} t) := ⟨M, hM⟩
  let b : (indexFunctor (plainProj (satakeFamily.proj hχ S))).Fiber
      (PlainOperator.moduleObject.{u + 1} t) := ⟨M', hM'⟩
  let F : L.obj a ⟶ L.obj b := ⟨f, hf⟩
  refine ⟨(L.preimage F).1, ⟨(L.preimage F).2, congrArg Subtype.val (L.map_preimage F)⟩,
    fun g ⟨hg, hg'⟩ => ?_⟩
  exact congrArg Subtype.val (L.map_injective (a₁ := (⟨g, hg⟩ : a ⟶ b)) (a₂ := L.preimage F)
    (Subtype.ext (hg'.trans (congrArg Subtype.val (L.map_preimage F)).symm)))

end SatakeTheory.MainEquivalence

end
