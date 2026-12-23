import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.ClassicalLanglands.DModule.StructureHolonomic
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibrePoints
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.ClosedInverse
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeModules
import Canon.Lemmas.SatakeTheory.Existence.Values.Purity.FundamentalArrow
import Canon.Lemmas.SatakeTheory.Existence.Values.Purity.SupportedGenerators
import Canon.Lemmas.SatakeTheory.Existence.Values.Purity.Proofs.SupportedComplexes
import Canon.Lemmas.SatakeTheory.Existence.Values.Purity.Proofs.UnitPullback

/-!
# Purity for closed immersions of smooth schemes

Let `g : X ⟶ Y` be a closed immersion of codimension `c` of smooth schemes of pure dimension.  The
maps from the structure sheaf of `Y` to the crystals supported on `X` factor uniquely through one
such crystal, whose restriction to `X` is the structure sheaf shifted by `2c`.

## Main results

* `SatakeTheory.exists_pureArrow`
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry DerivedGeometry SSet InfinityCat
  LanglandsTheory DerivedGeometry.Prestack
open ClassicalLanglands (dimensionLocus isHolonomicDModule_structureModule)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedCategory (singleFunctor)
open DerivedGeometry.ClosedSupport (pointRange)
open LanglandsTheory.CrystalPoint (schemePrestack)
open LanglandsTheory.Kashiwara (zeroCrystals)

attribute [local instance 10000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X Y : (smoothSeparatedFiniteType k).FullSubcategory}
  (g : X ⟶ Y) [IsClosedImmersion g.hom.left]

/-- **Kashiwara's theorem for closed immersions**: maps out of the crystals that vanish off the
image are maps of the restrictions. -/
theorem bijective_map_closedPullback {M : HoCrystals (schemePrestack Y.obj)}
    (hM : M.as.as ∈ zeroCrystals (schemePrestack Y.obj)
      {z | pointRange z ⊆ (Set.range g.hom.left)ᶜ}) (N : HoCrystals (schemePrestack Y.obj)) :
    Function.Bijective
      ((hoFunctor.map (underlyingPullback ((schemeDeRham k).map g.hom))).toFunctor.map :
        (M ⟶ N) → _) := by
  have := quasicategory_qcoh (schemePrestack X.obj).deRham
  have := quasicategory_qcoh (schemePrestack Y.obj).deRham
  have := Y.property.1
  have := Y.property.2.1
  have := Y.property.2.2
  let P := Scheme.schemePoints (CommRingCat.of k)
  have hinj : ∀ A, Function.Injective ((P.map g.hom).app A) := fun A a b h => by
    have : Mono g.hom := Over.mono_of_mono_left _
    exact (cancel_mono g.hom).1 h
  obtain ⟨L, hL, hLff, himg⟩ := Kashiwara.CutOut.exists_isLeftAdjoint_dmodPullback
    (S := {z | pointRange z ⊆ Set.range g.hom.left})
    (O := {z | pointRange z ⊆ (Set.range g.hom.left)ᶜ})
    (by
      have := Kashiwara.cutOut_pointRange (X₀ := Y.obj) Y.obj.hom
        g.hom.left.isClosedEmbedding.isClosed_range.isOpen_compl
      rwa [compl_compl] at this)
    (ClassicalPrestack.ofFunctorMap (k := k) (P.map g.hom))
    (fun z _ => by
      rintro _ ⟨y, rfl⟩
      exact ⟨(z.2 : _ ⟶ X.obj).left y, rfl⟩)
    (fun z z' _ => bijective_map_ofFunctorMap _ hinj z z')
    (fun b hb hred => by
      have : AlgebraicGeometry.IsReduced
          (unop ((algSpec (CommRingCat.of k)).rightOp.obj b.1)).left :=
        have : _root_.IsReduced b.1 := hred
        inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of b.1)))
      obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset g.hom b.2 hb
      exact ⟨(P.obj X.obj).elementsMk b.1 t, ⟨eqToHom (Sigma.ext rfl (heq_of_eq ht))⟩⟩)
  exact hL.bijective_map_of_mem_essentialImage hLff ((himg M.as.as).2 hM) N

section

variable [IsAlgClosed k] {c d : ℕ} (hX : dimensionLocus X.obj d = ⊤)
  (hY : dimensionLocus Y.obj (d + c) = ⊤)
  [∀ W : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule W.obj)]
  {E : ∀ W : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule W.obj) ⥤
    HoCrystals (schemePrestack W.obj)}

attribute [local instance] LanglandsTheory.CrystalPoint.smooth_of_fullSubcategory
  LanglandsTheory.CrystalPoint.isSeparated_of_fullSubcategory

include hX hY in
/-- The crystal of a direct image restricts to that of the module. -/
theorem nonempty_closedImage_iso {A B : Type*} [Category* A] [Category* B]
    {E : DerivedCategory (DModule X.obj) ⥤ A} [E.IsEquivalence]
    {E' : DerivedCategory (DModule Y.obj) ⥤ B} {H : B ⥤ A}
    [(SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((SmoothCrystals.qcQuasiIso Y.obj).inverseImage (SmoothCrystals.fromKFlat Y.obj))]
    (i : transferKFlat g.hom ⋙ (SmoothCrystals.fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E ≅
      ((SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E') ⋙ H)
    {m n : ℤ} (h : c + n = m) (M : DModule X.obj) :
    Nonempty (H.obj (E'.obj ((singleFunctor _ m).obj ((closedImage g.hom).obj M))) ≅
      E.obj ((singleFunctor _ n).obj M)) := by
  have hc (p : ℕ × ℕ) (hp : ClassicalLanglands.dimensionPairLocus g.hom p ≠ ⊥) :
      (p.1 : ℤ) - p.2 = -c := by
    by_contra hne
    refine hp (eq_bot_iff.2 fun x hx => (hne ?_).elim)
    have h₁ : p.1 = d := ClassicalLanglands.dimensionLocus_unique hx.1 (hX.ge trivial)
    have h₂ : p.2 = d + c := ClassicalLanglands.dimensionLocus_unique hx.2 (hY.ge trivial)
    omega
  have := X.property.2.2
  obtain ⟨e⟩ := nonempty_closedCrystal_iso g.hom h hc ((SmoothCrystals.qcQuasiIso _).inverseImage
    (SmoothCrystals.fromKFlat _)) i (F' := closedImage g.hom)
    (Functor.leftUnitor _ ≪≫ (closedImageIso g.hom).symm)
  exact ⟨(e ≪≫ Functor.leftUnitor _).app M⟩

/-- The complement of the image. -/
@[reducible] def offImage : Y.obj.left.Opens :=
  ⟨(Set.range g.hom.left)ᶜ, g.hom.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩

omit [IsAlgClosed k] in
/-- Direct images vanish off the image. -/
theorem withCohomology_closedImage (M : DModule X.obj) (n : ℤ) :
    withCohomology (dModulesOff Y (offImage g))
      ((singleFunctor _ n).obj ((closedImage g.hom).obj M)) :=
  (withCohomology_singleFunctor_iff (fun i _ => dModulesOff_of_mono i) n).2
    (dModulesOff_iff_isZeroOn.2 (OneLabel.isZeroOn_compl_range g.hom M.obj))

omit [IsAlgClosed k] in
/-- Supports of complexes are supports of crystals. -/
theorem withCohomology_offImage_iff {E' : DerivedCategory (DModule Y.obj) ⥤
      HoCrystals (schemePrestack Y.obj)} (hE : IsCrystalComparison Y E')
    {M : DerivedCategory (DModule Y.obj)}
    {F : (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1}) _⦋0⦌} (e : E'.obj M ≅ hoObj F) :
    withCohomology (dModulesOff Y (offImage g)) M ↔
      F ∈ zeroCrystals (schemePrestack Y.obj) {z | pointRange z ⊆ (Set.range g.hom.left)ᶜ} :=
  hE.withCohomology_dModulesOff_iff e

include hX hY in
/-- Pullback of crystals restricts complexes of D-modules to the closed subscheme: it keeps
coproducts, is bijective on maps out of supported complexes and undoes direct images up to a
shift. -/
theorem exists_closedRestriction (hE : ∀ W, IsCrystalComparison W (E W))
    [(SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((SmoothCrystals.qcQuasiIso Y.obj).inverseImage (SmoothCrystals.fromKFlat Y.obj))]
    (i : transferKFlat g.hom ⋙ (SmoothCrystals.fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X ≅
      ((SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map g.hom))).toFunctor) :
    ∃ Φ : DerivedCategory (DModule Y.obj) ⥤ DerivedCategory (DModule X.obj),
      (∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) Φ) ∧
      (∀ M, withCohomology (dModulesOff Y (offImage g)) M → ∀ N,
        Function.Bijective (Φ.map : (M ⟶ N) → _)) ∧
      ∀ (m n : ℤ), c + n = m → ∀ M : DModule X.obj,
        Nonempty (Φ.obj ((singleFunctor _ m).obj ((closedImage g.hom).obj M)) ≅
          (singleFunctor _ n).obj M) := by
  have := (hE X).isEquivalence
  have := (hE Y).isEquivalence
  let H : HoCrystals (schemePrestack Y.obj) ⥤ HoCrystals (schemePrestack X.obj) :=
    (hoFunctor.map (underlyingPullback ((schemeDeRham k).map g.hom))).toFunctor
  refine ⟨E Y ⋙ H ⋙ (E X).inv, fun J => ?_, fun M hM N => ?_, fun m n h M => ?_⟩
  · have : Limits.PreservesColimitsOfShape (Discrete J) H :=
      preservesCoproducts_hoFunctor_underlyingPullback _ J
    infer_instance
  · have h : Function.Bijective (H.map : ((E Y).obj M ⟶ (E Y).obj N) → _) :=
      bijective_map_closedPullback g ((withCohomology_offImage_iff g (hE Y)
        (F := ((E Y).obj M).as.as) (Iso.refl ((E Y).obj M))).1 hM) _
    exact ((Functor.FullyFaithful.ofFullyFaithful (E X).inv).map_bijective _ _).comp
      (h.comp ((Functor.FullyFaithful.ofFullyFaithful (E Y)).map_bijective _ _))
  · exact (nonempty_closedImage_iso g hX hY i h M).map fun e =>
      (E X).inv.mapIso e ≪≫ (E X).asEquivalence.unitIso.symm.app _

include hX hY in
/-- **Purity for complexes of D-modules** with supports in a closed subscheme. -/
theorem exists_supportedArrow
    {Φ : DerivedCategory (DModule Y.obj) ⥤ DerivedCategory (DModule X.obj)}
    [∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) Φ]
    (hΦ : ∀ M, withCohomology (dModulesOff Y (offImage g)) M → ∀ N,
      Function.Bijective (Φ.map : (M ⟶ N) → _))
    (e : ∀ (m n : ℤ), c + n = m → ∀ M : DModule X.obj,
      Nonempty (Φ.obj ((singleFunctor _ m).obj ((closedImage g.hom).obj M)) ≅
        (singleFunctor _ n).obj M)) :
    ∃ τ : (singleFunctor _ 0).obj (DModule.structureSheaf Y.obj) ⟶
        (singleFunctor _ (-(c : ℤ))).obj
          ((closedImage g.hom).obj (DModule.structureSheaf X.obj)),
      ∀ N, withCohomology (dModulesOff Y (offImage g)) N → Function.Bijective
        fun φ : (singleFunctor _ (-(c : ℤ))).obj
          ((closedImage g.hom).obj (DModule.structureSheaf X.obj)) ⟶ N => τ ≫ φ := by
  have := X.property.2.2
  have := Y.property.2.2
  have : AlgebraicGeometry.IsNoetherian X.obj.left :=
    SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType X.property
  have : AlgebraicGeometry.IsNoetherian Y.obj.left :=
    SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType Y.property
  have : X.obj.left.IsSeparated :=
    SmoothCrystals.isSeparated_of_smoothSeparatedFiniteType X.property
  have : Y.obj.left.IsSeparated :=
    SmoothCrystals.isSeparated_of_smoothSeparatedFiniteType Y.property
  obtain ⟨τ, hτ⟩ := exists_fundamentalArrow g.hom hX hY
  obtain ⟨ι, F, hF, hgen⟩ := exists_coherent_generators (X := X.obj)
  obtain ⟨h₁, h₂, h₃⟩ := isLocalizing_withCohomology_dModulesOff (offImage g)
  have shift {W : (smoothSeparatedFiniteType k).FullSubcategory} (M : DModule W.obj) (n : ℤ) :
      ((singleFunctor _ 0).obj M)⟦n⟧ ≅ (singleFunctor _ (-n)).obj M :=
    ((DerivedCategory.singleFunctors _).shiftIso n (-n) 0 (by omega)).app M
  refine ⟨τ, fun N hN => bijective_comp_of_localizing (Φ := Φ) (fun {M} hM N => hΦ M hM N)
    (S := fun i => (singleFunctor _ 0).obj ((closedImage g.hom).obj (F i)))
    (fun i => factorsFiniteSums_single_of_isCoherentDModule (hF i)) hgen
    (fun i => withCohomology_closedImage g _ _) (fun i n => ?_)
    (factorsFiniteSums_single_of_isCoherentDModule isHolonomicDModule_structureModule.1)
    (withCohomology_closedImage g _ _) ?_ τ (fun i n => ?_) hN⟩
  · obtain ⟨a⟩ := e (-(n - c)) (-n) (by ring) (F i)
    exact ⟨n - c, ⟨Φ.mapIso (shift _ _) ≪≫ a ≪≫ (shift _ _).symm⟩⟩
  · obtain ⟨a⟩ := e (-c) (-(2 * c)) (by ring) (DModule.structureSheaf X.obj)
    exact (factorsFiniteSums.{u} _).prop_of_iso (shift _ _ ≪≫ a.symm)
      ((factorsFiniteSums.{u} _).le_shift (2 * c : ℤ) _
        (factorsFiniteSums_single_of_isCoherentDModule (M := DModule.structureSheaf X.obj)
          isHolonomicDModule_structureModule.1))
  · exact Functor.bijective_comp_map_of_iso (F := 𝟭 _) (shift _ _).symm (hτ (F i) (-n))

end

/-- Universal arrows go to universal arrows under equivalences. -/
theorem exists_universal_of_isEquivalence {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [F.IsEquivalence] {A T : C} {τ : A ⟶ T} {P : ObjectProperty C}
    (hτ : ∀ N, P N → Function.Bijective fun φ : T ⟶ N => τ ≫ φ) {A' T' : D} (a : F.obj A ≅ A')
    (t : F.obj T ≅ T') : ∃ τ' : A' ⟶ T', ∀ N', (∀ N, (F.obj N ≅ N') → P N) →
      Function.Bijective fun φ : T' ⟶ N' => τ' ≫ φ :=
  ⟨a.inv ≫ F.map τ ≫ t.hom, fun N' hN =>
    (bijective_comp_iff_of_map F a t (F.objObjPreimageIso N')
      ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective _ _)
      ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective _ _) τ).1
        (hτ _ (hN _ (F.objObjPreimageIso N')))⟩

/-- Crystals of a module in two degrees are shifts of each other. -/
theorem IsCrystalComparison.isShift_single [HasDerivedCategory.{w} (DModule X.obj)]
    {E : DerivedCategory (DModule X.obj) ⥤ HoCrystals (schemePrestack X.obj)}
    (hE : IsCrystalComparison X E) {M : DModule X.obj} {n : ℤ}
    {F F' : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌}
    (e : E.obj ((singleFunctor _ 0).obj M) ≅ hoObj F)
    (e' : E.obj ((singleFunctor _ (-n)).obj M) ≅ hoObj F') : IsShift _ n F F' :=
  hE.isShift (((DerivedCategory.singleFunctors _).shiftIso n (-n) 0 (by ring)).symm.app M) e e'

attribute [local instance] LanglandsTheory.CrystalPoint.smooth_of_fullSubcategory
  LanglandsTheory.CrystalPoint.isSeparated_of_fullSubcategory in
/-- **Purity for closed immersions**: all maps from the structure sheaf to the crystals supported on
a smooth closed subscheme of codimension `c` factor uniquely through one such crystal, which
restricts to the structure sheaf of the subscheme shifted by `2c`. -/
theorem exists_pureArrow [IsAlgClosed k] {c d : ℕ} (hX : dimensionLocus X.obj d = ⊤)
    (hY : dimensionLocus Y.obj (d + c) = ⊤) :
    ∃ (T : (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1}) _⦋0⦌)
      (τ : hoObj (structureSheaf (schemePrestack Y.obj).deRham) ⟶ hoObj T),
      T ∈ zeroCrystals (schemePrestack Y.obj) {z | pointRange z ⊆ (Set.range g.hom.left)ᶜ} ∧
      IsShift (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) (2 * c) (structureSheaf _)
        ((underlyingPullback ((schemeDeRham k).map g.hom)).app _ T) ∧
      ∀ N ∈ zeroCrystals (schemePrestack Y.obj) {z | pointRange z ⊆ (Set.range g.hom.left)ᶜ},
        Function.Bijective fun φ : hoObj T ⟶ hoObj N => τ ≫ φ := by
  let _ := fun W : (smoothSeparatedFiniteType k).FullSubcategory =>
    HasDerivedCategory.standard (DModule W.obj)
  obtain ⟨E, hE, hloc, hpull, hunit⟩ := exists_isCrystalComparison_pullback_unit k
  have := hloc Y
  have := (hE X).isEquivalence
  have := (hE Y).isEquivalence
  obtain ⟨i⟩ := hpull g
  obtain ⟨Φ, h₁, h₂, h₃⟩ := exists_closedRestriction g hX hY hE i
  obtain ⟨τ, hτ⟩ := exists_supportedArrow g hX hY h₂ h₃
  obtain ⟨a⟩ := hunit Y
  obtain ⟨b⟩ := nonempty_closedImage_iso g hX hY i (m := -c) (n := -(2 * c)) (by ring)
    (DModule.structureSheaf X.obj)
  have hv (K : HoCrystals (schemePrestack Y.obj)) : ∃ T, Nonempty (K ≅ hoObj T) := by
    obtain ⟨T, rfl⟩ := Truncated.HomotopyCategory.mk_surjective K
    exact ⟨T, ⟨Iso.refl _⟩⟩
  obtain ⟨T, ⟨t⟩⟩ := hv ((E Y).obj ((singleFunctor _ (-(c : ℤ))).obj
    ((closedImage g.hom).obj (DModule.structureSheaf X.obj))))
  have hp {A B : SSet.{u + 1}} (f : A ⟶ B) {K : hoFunctor.obj A} {x : A _⦋0⦌} (t : K ≅ hoObj x) :
      Nonempty ((hoFunctor.map f).toFunctor.obj K ≅ hoObj (f.app _ x)) :=
    ⟨(hoFunctor.map f).toFunctor.mapIso t⟩
  obtain ⟨b'⟩ := hp (underlyingPullback ((schemeDeRham k).map g.hom)) t
  obtain ⟨τ', hτ'⟩ := exists_universal_of_isEquivalence (E Y) hτ a t
  exact ⟨T, τ', (withCohomology_offImage_iff g (hE Y) t).1 (withCohomology_closedImage g _ _),
    (hE X).isShift_single (hunit X).some (b.symm ≪≫ b'),
    fun N hN => hτ' _ fun M e => (withCohomology_offImage_iff g (hE Y) e).2 hN⟩

end SatakeTheory

end
