import Canon.Lemmas.LanglandsTheory.Family.Proofs.GlobalUniversalEdges
import Canon.Lemmas.MainEquivalence.Families.ColourPoints
import Canon.Lemmas.MainEquivalence.Families.KeptSpans
import Canon.Lemmas.MainEquivalence.Families.Proofs.Comparisons
import Canon.Lemmas.MainEquivalence.Families.Proofs.RestrictedFamilies

/-!
# Readings at colours are natural in the colours

The readings of the sheaves on the spaces over the operations of Hecke actions at tuples of colours
are those of their colours.  So they are natural in maps of the colours alone.

## Main results

* `SatakeTheory.MainEquivalence.exists_read_eq_restrictBase`: the readings of the colours.
* `SatakeTheory.MainEquivalence.exists_read_iso_of_keepColours`: they are natural.
-/

universe u

open CategoryTheory Limits SSet AlgebraicGeometry ClassicalLanglands DerivedGeometry
  InfinityCat LanglandsTheory LanglandsStatement SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The tuples of positions all of which are colours. -/
@[reducible] def atColours (ρ : HeckeOperation.{u}) : ObjectProperty (RootTuple ρ) := fun Y =>
  ∀ s, ∃ a, HeckeActionOperad.algebraEmbedding.toFun Y.tuple.whole a = Y.tuple.position s

/-- Functors that agree after restriction have isomorphic values at objects with isomorphic
restrictions. -/
private theorem exists_iso_of_restriction {𝒜 ℬ ℬ' 𝒞 ℰ 𝒟 : Type*} [Category* 𝒜] [Category* ℬ]
    [Category* ℬ'] [Category* 𝒞] [Category* ℰ] [Category* 𝒟] {M : ℬ' ⥤ ℬ} {R : ℬ ⥤ ℰ} {K : ℬ' ⥤ 𝒞}
    {U : 𝒞 ⥤ ℰ} (h : M ⋙ R = K ⋙ U) {I : ℰ ⥤ 𝒟} {L₁ L₂ : 𝒜 ⥤ ℬ'} (E : L₁ ⋙ K ≅ L₂ ⋙ K) {d : 𝒟}
    (hE : ∀ A, (U ⋙ I).IsHomLift (𝟙 d) (E.hom.app A)) :
    ∃ η : (L₁ ⋙ M) ⋙ R ≅ (L₂ ⋙ M) ⋙ R, ∀ A, I.IsHomLift (𝟙 d) (η.hom.app A) := by
  refine ⟨Functor.isoWhiskerLeft L₁ (eqToIso h) ≪≫ Functor.isoWhiskerRight E U ≪≫
    Functor.isoWhiskerLeft L₂ (eqToIso h.symm), fun A => ?_⟩
  have e : I.IsHomLift (𝟙 d) (U.map (E.hom.app A)) := by
    have := hE A
    exact isHomLift_map_of_comp _ _ _ _
  have e₁ : (eqToHom h).app (L₁.obj A) = eqToHom (Functor.congr_obj h (L₁.obj A)) := eqToHom_app _ _
  have e₂ : (eqToHom h.symm).app (L₂.obj A) = eqToHom (Functor.congr_obj h (L₂.obj A)).symm :=
    eqToHom_app _ _
  change I.IsHomLift (𝟙 d) ((eqToHom h).app (L₁.obj A) ≫ U.map (E.hom.app A) ≫
    (eqToHom h.symm).app (L₂.obj A))
  rw [e₁, e₂]
  infer_instance

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ HeckeOperationWithAlgebra k}
  {hlift : ∀ (a : Q) {d : HeckeOperationWithAlgebra k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ HeckeChain χ hχ} (hF : F ⋙ HeckeChain.toBase χ hχ = q)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hL in
/-- **Readings at colours** are those of the colours. -/
theorem exists_read_eq_restrictBase (ρ : HeckeOperation.{u}) :
    ∃ U : BaseChange (((atColours ρ).ι ⋙ RootTuple.operator ρ) ⋙ HeckeActionOperad.algebraPart)
        (indexFunctor (automorphicFamily.proj k H X)) ⥤
          ((truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory,
      U ⋙ imagedIndex hlift hfac ρ =
        BaseChange.toBase _ _ ⋙ (atColours ρ).ι ⋙ RootTuple.part ρ ∧
      moveBase _ (atColours ρ).ι rfl ⋙ (ImagedReadings.ofFamily (hlift := hlift) (hfac := hfac)
          (isPullback_globalChains χ hχ) hF hA (globalAutomorphicFamily χ hχ).ι rfl).read ρ =
        restrictBase (globalAutomorphicFamily.keepColours_proj χ hχ)
          ((atColours ρ).ι ⋙ RootTuple.operator ρ) ⋙ U := by
  let P := atColours ρ
  let U := imagedFamily (hlift := hlift) (hfac := hfac) (isPullback_globalChains χ hχ) hF ρ
  obtain ⟨r, hr', hr⟩ := exists_span_eq_keep (κ := HeckeActionOperad.algebraEmbedding.{u + 1})
    (Ψ := P.ι ⋙ RootTuple.operator ρ) (ι := (RootTuple.positions ρ).along P.ι) (moduleFamilyProj k)
    (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
    (alongPoints (RootTuple.positions ρ) P.ι _ ≫ rootTuplePoints U)
    (alongPoints_operation (RootTuple.positions ρ) P.ι _ (rootTuplePoints_operation U))
    (alongPoints_base (RootTuple.positions ρ) P.ι _ (rootTuplePoints_base U)) fun Y s => Y.2 s
  have hR := (correspondenceFamily.span_along (RootTuple.positions ρ) P.ι (moduleFamilyProj k)
    (rootTuplePoints U) (rootTuplePoints_operation U) (rootTuplePoints_base U)).trans hr
  have hp := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  let t : pullback (nerveMap ((P.ι ⋙ RootTuple.operator ρ) ⋙ HeckeActionOperad.algebraPart))
      (automorphicFamily.proj k H X) ⟶ ImagedTuples hlift hfac ρ :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (automorphicFamily k H X).ι)
      (pullback.condition.trans (Category.assoc _ _ _).symm) ≫ r
  refine ⟨baseChangeHo _ hp ⋙ mapHo t, ?_, ?_⟩
  · let s : ImagedTuples hlift hfac ρ ⟶ nerve FinPtd.{u + 1} := constantFamily.proj _ _
    have h : t ≫ s = pullback.fst _ _ ≫ nerveMap (P.ι ⋙ RootTuple.part ρ) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hr').trans (pullback.lift_fst_assoc _ _ _ _))
    have h' : mapHo t ⋙ indexFunctor s =
        indexFunctor (pullback.fst _ _) ⋙ P.ι ⋙ RootTuple.part ρ :=
      (SegalFibration.mapHo_comp_indexFunctor s t).trans ((congrArg indexFunctor h).trans
        (indexFunctor_comp_nerveMap _ _))
    exact (congrArg (baseChangeHo _ hp ⋙ ·) h').trans
      (congrArg (· ⋙ P.ι ⋙ RootTuple.part ρ) (baseChangeHo_comp_index _ hp))
  have hm := moveBase_reading hA (κ := RootTuple.operator ρ) (F := P.ι) rfl
    (R := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (globalAutomorphicFamily χ hχ).ι)
      (familyMap_condition _ rfl _) ≫ imagedReading (hlift := hlift) (hfac := hfac)
        (isPullback_globalChains χ hχ) hF ρ)
    (R' := mapPulledFamily (globalAutomorphicFamily.keepColours_proj χ hχ)
      (P.ι ⋙ RootTuple.operator ρ)) (t := t) (by
      let N : pullback (nerveMap (P.ι ⋙ RootTuple.operator ρ)) (globalAutomorphicFamily.proj χ hχ) ⟶
          pullback (nerveMap (P.ι ⋙ RootTuple.operator ρ)) (correspondenceFamily.proj _ _ _) :=
        pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (globalAutomorphicFamily χ hχ).ι)
          (familyMap_condition _ rfl _)
      refine Eq.trans ?_ ((congrArg (N ≫ ·) hR).trans ?_)
      · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_))).trans
          (Category.assoc _ _ _)
        · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
            (pullback.lift_fst _ _ _))).trans ((Category.assoc _ _ _).trans ((congrArg (N ≫ ·)
              (pullback.lift_fst _ _ _)).trans (pullback.lift_fst_assoc _ _ _ _))).symm
        · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
            (pullback.lift_snd_assoc _ _ _ _))).trans ((Category.assoc _ _ _).trans
              ((congrArg (N ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))).symm
      · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) (pullbackLift_comp_lift _ _ _ _
          _ _ _ _ (Subcomplex.lift_ι _ _).symm))).trans (Category.assoc _ _ _))
  exact hm.trans (congrArg (· ⋙ mapHo t) (restrictBase_baseChangeHo
    (globalAutomorphicFamily.keepColours_proj χ hχ) (P.ι ⋙ RootTuple.operator ρ) hA hp).symm)

include hL in
/-- **Readings at colours are natural in the colours alone.** -/
theorem exists_read_iso_of_keepColours {ρ : HeckeOperation.{u}} {Y : RootTuple ρ}
    (hY : ∀ s, ∃ a, HeckeActionOperad.algebraEmbedding.toFun Y.tuple.whole a = Y.tuple.position s)
    {𝒜 : Type*} [Category* 𝒜]
    {G₁ G₂ : 𝒜 ⥤
      ((truncation 2).obj (globalAutomorphicFamily χ hχ : SSet.{u + 1})).HomotopyCategory}
    (h₁ : ∀ {A B : 𝒜} (f : A ⟶ B), (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsHomLift
      ((RootTuple.operator ρ).map (𝟙 Y)) (G₁.map f))
    (h₂ : ∀ {A B : 𝒜} (f : A ⟶ B), (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsHomLift
      ((RootTuple.operator ρ).map (𝟙 Y)) (G₂.map f))
    (ε : G₁ ⋙ mapHo (globalAutomorphicFamily.keepColours χ hχ) ≅
      G₂ ⋙ mapHo (globalAutomorphicFamily.keepColours χ hχ))
    (hε : ∀ A, (indexFunctor (automorphicFamily.proj k H X)).IsHomLift
      (𝟙 (HeckeActionOperad.algebraPart.obj ((RootTuple.operator ρ).obj Y))) (ε.hom.app A)) :
    ∃ η : BaseChange.lift (RootTuple.operator ρ) _ ((Functor.const 𝒜).obj Y) G₁ h₁ ⋙
        (ImagedReadings.ofFamily (hlift := hlift) (hfac := hfac) (isPullback_globalChains χ hχ)
          hF hA (globalAutomorphicFamily χ hχ).ι rfl).read ρ ≅
        BaseChange.lift (RootTuple.operator ρ) _ ((Functor.const 𝒜).obj Y) G₂ h₂ ⋙
        (ImagedReadings.ofFamily (hlift := hlift) (hfac := hfac) (isPullback_globalChains χ hχ)
          hF hA (globalAutomorphicFamily χ hχ).ι rfl).read ρ,
      ∀ A, (imagedIndex hlift hfac ρ).IsHomLift (𝟙 ((RootTuple.part ρ).obj Y)) (η.hom.app A) := by
  obtain ⟨U, hU, h⟩ := exists_read_eq_restrictBase (hlift := hlift) (hfac := hfac) hF hL hA ρ
  let Y' : (atColours ρ).FullSubcategory := ⟨Y, hY⟩
  let κ := (atColours ρ).ι ⋙ RootTuple.operator ρ
  let K := restrictBase (globalAutomorphicFamily.keepColours_proj χ hχ) κ
  let L₁ := BaseChange.lift κ (indexFunctor (globalAutomorphicFamily.proj χ hχ))
    ((Functor.const 𝒜).obj Y') G₁ h₁
  let L₂ := BaseChange.lift κ (indexFunctor (globalAutomorphicFamily.proj χ hχ))
    ((Functor.const 𝒜).obj Y') G₂ h₂
  let E : L₁ ⋙ K ⟶ L₂ ⋙ K :=
    { app := fun A => ⟨𝟙 Y', ε.hom.app A,
        (CategoryTheory.Functor.map_id (κ ⋙ HeckeActionOperad.algebraPart) Y').symm ▸ hε A⟩
      naturality := fun A B f => BaseChange.Hom.ext rfl (ε.hom.naturality f) }
  have (A : 𝒜) : IsIso (E.app A) :=
    BaseChange.isIso_of_isIso (E.app A) (IsIso.id Y') (ε.app A).isIso_hom
  have : IsIso E := NatIso.isIso_of_isIso_app E
  refine exists_iso_of_restriction h (I := imagedIndex hlift hfac ρ) (L₁ := L₁) (L₂ := L₂) (asIso E)
    fun A => ?_
  have e := CategoryTheory.Functor.map_id ((atColours ρ).ι ⋙ RootTuple.part ρ) Y'
  rw [hU]
  exact e ▸ IsHomLift.map (BaseChange.toBase _ _ ⋙ (atColours ρ).ι ⋙ RootTuple.part ρ) (E.app A)

end SatakeTheory.MainEquivalence

end
