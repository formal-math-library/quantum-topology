import Canon.Lemmas.InfinityCat.RelativeLocalization.CartesianCounit
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.AutomorphicCrystals
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.KeptCrystals

/-!
# Colours of crystals at the sources of a Satake map

The objects over the sources of a Satake map, without scalars, and the half-twisted crystals with
modules that they are sent to, have the same colours of crystals.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_plainMap`: maps over an operator without scalars.
* `SatakeTheory.MainEquivalence.satakeCrystalFunctor`: the functor of crystals.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SSet InfinityCat ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsTheory LanglandsTheory.Hecke SatakeTheory.CoarseFunctor
  SatakeTheory.ModuleFibre LanglandsSpectral
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Plain

variable {A : SSet.{u + 1}} {q : A ⟶ nerve HeckeActionOperad.{u + 1}} (hq : IsCoCartesianFibration q)

include hq

/-- The objects without scalars, on homotopy categories. -/
theorem keepsLifts_plainPart : KeepsLifts (indexFunctor (plainProj q)) (indexFunctor q)
    PlainOperator.toHecke (mapHo (pullback.fst _ _)) := by
  have s := IsPullback.of_hasPullback q (nerveMap PlainOperator.toHecke)
  have hp : IsCoCartesianFibration (plainProj q) := .of_isPullback s hq
  have := hq.1
  have := hp.1
  have := quasicategory_of_innerFibration (plainProj q)
  have := quasicategory_of_innerFibration q
  exact keepsLifts_mapHo hp pullback.condition fun he => hq.isCoCartesianEdge_app_of_isPullback s he

/-- Maps over an operator do not see whether there are scalars. -/
theorem existsUnique_plainMap {Y : PlainOperator.{u + 1}} {a b : hoFunctor.obj (plainPart q)}
    (ha : (indexFunctor (plainProj q)).obj a = Y) (hb : (indexFunctor (plainProj q)).obj b = Y)
    {f : (mapHo (pullback.fst _ _)).obj a ⟶ (mapHo (pullback.fst q _)).obj b}
    (hf : (indexFunctor q).IsHomLift (𝟙 (PlainOperator.toHecke.obj Y)) f) :
    ∃! g : a ⟶ b, (indexFunctor (plainProj q)).IsHomLift (𝟙 Y) g ∧
      (mapHo (pullback.fst _ _)).map g = f := by
  have hp : IsCoCartesianFibration (plainProj q) := .of_isPullback (.of_hasPullback _ _) hq
  have := hq.1
  have := hp.1
  have := quasicategory_of_innerFibration (plainProj q)
  have := quasicategory_of_innerFibration q
  have hc : Functor.Fiber.fiberInclusion (p := indexFunctor (plainProj q)) (S := Y) ⋙
      mapHo (pullback.fst q _) ⋙ indexFunctor q =
        (CategoryTheory.Functor.const _).obj (PlainOperator.toHecke.obj Y) :=
    (congrArg (Functor.Fiber.fiberInclusion ⋙ ·)
      (mapHo_comp_indexFunctor_eq pullback.condition)).trans
        ((congrArg (· ⋙ PlainOperator.toHecke) Functor.Fiber.fiberInclusion_comp_eq_const).trans
          (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp))
  let L : (indexFunctor (plainProj q)).Fiber Y ⥤
      (indexFunctor q).Fiber (PlainOperator.toHecke.obj Y) :=
    Functor.Fiber.inducedFunctor (F := Functor.Fiber.fiberInclusion ⋙ mapHo (pullback.fst _ _)) hc
  have h₂ : fibreToFiber (plainProj q) (nerveEquiv.symm Y) ⋙ L =
      mapHo (plainFibreIso q Y).hom ⋙
        fibreToFiber q (nerveEquiv.symm (PlainOperator.toHecke.obj Y)) :=
    fiber_functor_ext ((mapHo_comp _ _).symm.trans
      ((congrArg mapHo (plainFibreIso_hom_ι q Y).symm).trans (mapHo_comp _ _)))
  have : L.IsEquivalence := by
    have h₀ := isEquivalence_fibreToFiber (plainProj q) (nerveEquiv.symm Y)
    have h₁ := isEquivalence_fibreToFiber q (nerveEquiv.symm (PlainOperator.toHecke.obj Y))
    have := quasicategory_fibre (plainProj q) (nerveEquiv.symm Y)
    have := quasicategory_fibre q (nerveEquiv.symm (PlainOperator.toHecke.obj Y))
    have := (plainFibreIso q Y).isIso_hom
    have h₃ : (mapHo (plainFibreIso q Y).hom).IsEquivalence :=
      isEquivalence_hoFunctor_map (isEquivalence_of_isIso _)
    have h₄ := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₃ h₁
    rw [← h₂] at h₄
    exact @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ _ L h₀ h₄
  let x : (indexFunctor (plainProj q)).Fiber Y := ⟨a, ha⟩
  let y : (indexFunctor (plainProj q)).Fiber Y := ⟨b, hb⟩
  let F : L.obj x ⟶ L.obj y := ⟨f, hf⟩
  refine ⟨(L.preimage F).1, ⟨(L.preimage F).2, congrArg Subtype.val (L.map_preimage F)⟩,
    fun g ⟨hg, hg'⟩ => ?_⟩
  exact congrArg Subtype.val (L.map_injective (a₁ := (⟨g, hg⟩ : x ⟶ y)) (a₂ := L.preimage F)
    (Subtype.ext (hg'.trans (congrArg Subtype.val (L.map_preimage F)).symm)))

end Plain

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [SSet.Quasicategory (DGAlgebra k)] in
/-- The colours are those of the source. -/
theorem fst_comp_satakeToColours : pullback.fst (satakeFamily.proj hχ S)
      (nerveMap PlainOperator.toHecke) ≫ satakeToColours (hχ := hχ) (S := S) =
    (pullback.fst _ _ ≫ pullback.snd _ S) ≫ S ≫ (automorphicFamily k H X).ι := by
  have h : globalAutomorphicFamily.keepColours χ hχ ≫ (automorphicFamily k H X).ι =
      (globalAutomorphicFamily χ hχ).ι ≫ globalHeckeSheaves.keepColours χ hχ :=
    Subcomplex.lift_ι _ _
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h.symm))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) pullback.condition).trans
    (Category.assoc _ _ _))

omit [SSet.Quasicategory (DGAlgebra k)] in
include hH hS in
theorem isCoCartesianFibration_satake : IsCoCartesianFibration (satakeFamily.proj hχ S) :=
  isCoCartesianFibration_satakeFamily hχ hS ((leftFibrations_chains (X := X) hH).2 L χ hχ)
    (leftFibrations_chains hH).1 (isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)

/-- **The objects over the sources of a Satake map keep the colours of crystals.** -/
def satakeCrystalFunctor : CrystalFunctor (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (sheafFamily.pullback_proj (representationPoints X BG).hom rfl rfl)
    (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) (indexFunctor (satakeFamily.proj hχ S))
    (localTuples_proj k H X) (mapHo (satakeToColours (hχ := hχ) (S := S)))
    (mapHo (pullback.fst _ _)) hm :=
  CrystalFunctor.ofMap _ _ (s := S ≫ (automorphicFamily k H X).ι)
    ((Category.assoc _ _ _).trans hS.choose)
    ((Category.assoc _ _ _).symm.trans hI) (keepsLifts_plainPart (isCoCartesianFibration_satake hH hS))
    ((mapHo_comp _ _).symm.trans ((congrArg mapHo fst_comp_satakeToColours).trans
      (mapHo_comp _ _)))

end SatakeTheory.MainEquivalence
