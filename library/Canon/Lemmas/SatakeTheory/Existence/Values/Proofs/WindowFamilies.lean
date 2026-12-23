import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.WindowRestriction

/-!
# Crystals seen through exhausting families of windows

Let the parts of a family of windows in smooth schemes exhaust a prestack, up to extensions of
domains, and let a crystal be given at each window by a D-module placed in the degree of the
dimension.  The crystal is simple perverse when the D-modules are simple, and its supports are those
of the D-modules.  The prestack of the windows may be a part that the points of the given one reach
smooth locally.

## Main definitions and results

* `SatakeTheory.AreExhausting`: exhausting families, with
  `SatakeTheory.AreExhausting.hasChartBound` and `SatakeTheory.AreExhausting.isSupportedIn`.
* `SatakeTheory.IsCounterpart`: crystals given at a window by a D-module.
* `SatakeTheory.isSimplePerverse_of_schemeWindows`: simple perverse crystals.
* `SatakeTheory.isSupportedIn_of_schemeWindows`, `SatakeTheory.dModulesOff_of_isSupportedIn`: supports.
-/

universe u w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsTheory.CrystalPoint
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι elementsProj dmodPullback)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {P : ClassicalPrestack k} {β : P.baseCenter} {ι : Type*}
  (V : ι → SchemeWindow P β)

/-- Points over domains of finite type with finite rational fibres lie in the parts of the windows,
after extensions of the domains. -/
def AreExhausting : Prop :=
  ∀ a : P.obj, IsDomain (P.p.obj a) → Algebra.FiniteType k (P.p.obj a) →
    HasFiniteRationalFibres P a → ∃ (i : ι)
      (c : (restrictPoints P (V i).level (V i).level_of_hom).obj) (m : a ⟶ c.obj),
      IsDomain (P.p.obj c.obj) ∧ Algebra.FiniteType k (P.p.obj c.obj) ∧
      HasFiniteRationalFibres (restrictPoints P (V i).level (V i).level_of_hom) c ∧
      ringKrullDim (P.p.obj c.obj) = ringKrullDim (P.p.obj a) ∧
      Function.Injective (P.p.map m).hom

namespace AreExhausting

variable {V} (h : AreExhausting V)

include h

/-- They come from the double covers, after extensions. -/
theorem exists_source {a : P.obj} (hdom : IsDomain (P.p.obj a))
    (hft : Algebra.FiniteType k (P.p.obj a)) (hfin : HasFiniteRationalFibres P a) :
    ∃ (i : ι) (b : (V i).source.obj) (m : a ⟶ (V i).toPoints.obj b),
      IsDomain ((V i).source.p.obj b) ∧ Algebra.FiniteType k ((V i).source.p.obj b) ∧
      HasFiniteRationalFibres (V i).source b ∧
      ringKrullDim ((V i).source.p.obj b) = ringKrullDim (P.p.obj a) ∧
      Function.Injective (P.p.map m).hom := by
  obtain ⟨i, c, m, hc, hcft, hcfin, hdim, hinj⟩ := h a hdom hft hfin
  have : IsDomain ((restrictPoints P (V i).level (V i).level_of_hom).p.obj c) := hc
  obtain ⟨z, n, ⟨s⟩, hn, q, hq⟩ := (V i).isDoubleCover.exists_smooth c ⊥ inferInstance
  obtain ⟨b, m', hb, hbft, hbfin, hdim', hinj'⟩ := exists_quasiFinite_lift
    (elementsProj _ (V i).roots) (a := c) hc hcft hcfin (b := ⟨z, s⟩) n
    (.of_finitePresentation hn.finitePresentation) (congrArg PrimeSpectrum.asIdeal hq)
  refine ⟨i, b, m ≫ m'.hom, hb, hbft, hbfin, hdim'.trans hdim, ?_⟩
  exact (congrArg (fun f : P.p.obj a ⟶ P.p.obj _ => Function.Injective f.hom)
    (P.p.map_comp m m'.hom)).mpr (hinj'.comp hinj)

variable [CharZero k] {G : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}

/-- **Bounds at charts are seen at the windows.** -/
theorem hasChartBound [IsAlgClosed k] {s : ℤ}
    (hG : ∀ i, HasChartBound (V i).source s ((dmodPullback (V i).toPoints).app _ G)) :
    HasChartBound P s G := fun _ _ hz _ hn => valueVanishes_of_lifts G s (fun a hdom hft hfin => by
  obtain ⟨i, b, m, h₁, h₂, h₃, h₄, h₅⟩ := h.exists_source hdom hft hfin
  exact Or.inr ⟨_, (V i).toPoints, b, m, h₁, h₂, h₃, h₄, h₅, hG i⟩) hz hn

/-- **Supports are seen at the windows.** -/
theorem isSupportedIn [IsAlgClosed k] {Z : Set P.obj} (hG : ∀ i, IsSupportedIn (V i).source
    ((dmodPullback (V i).toPoints).app _ G) ((V i).toPoints.obj ⁻¹' Z)) : IsSupportedIn P G Z :=
  isSupportedIn_of_lifts G fun a hdom hft hfin hZ => by
    obtain ⟨i, b, m, h₁, h₂, h₃, -, h₅⟩ := h.exists_source hdom hft hfin
    exact Or.inr ⟨_, (V i).toPoints, _, b, m, h₁, h₂, h₃, fun c hc ⟨e⟩ =>
      ⟨fun ψ => (hZ ((V i).toPoints.obj c) hc ⟨eqToIso ((V i).toPoints.w_obj c) ≪≫ e⟩).false
        (m ≫ (V i).toPoints.map ψ)⟩, h₅, hG i⟩

end AreExhausting

section Values

variable [CharZero k]

/-- A crystal is the counterpart of an object of an abelian category, placed in one degree. -/
structure IsCounterpart {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A]
    {Q : Type*} [Category* Q] (U : HoCrystals P ⥤ Q) (V : DerivedCategory A ⥤ Q) (d : ℤ) (M : A)
    (F : HoCrystals P) : Prop where
  /-- They have one image. -/
  nonempty_iso : Nonempty (U.obj F ≅ V.obj ((DerivedCategory.singleFunctor A d).obj M))

section Counterparts

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A] {Q : Type*} [Category* Q]
  {U : HoCrystals P ⥤ Q} {V : DerivedCategory A ⥤ Q} {d : ℤ} {M : A}

/-- Isomorphic crystals have the same counterparts. -/
theorem IsCounterpart.of_iso {F G : HoCrystals P} (h : IsCounterpart U V d M F) (e : F ≅ G) :
    IsCounterpart U V d M G :=
  ⟨h.nonempty_iso.map fun i => U.mapIso e.symm ≪≫ i⟩

/-- Counterparts of images of a functor. -/
theorem IsCounterpart.of_obj {P' : ClassicalPrestack k} {R : HoCrystals P' ⥤ HoCrystals P}
    {F : HoCrystals P'} (h : IsCounterpart U V d M (R.obj F)) : IsCounterpart (R ⋙ U) V d M F :=
  ⟨h.nonempty_iso⟩

end Counterparts

/-- **Simple perverse crystals** from their counterparts at the windows of an exhausting family. -/
theorem isSimplePerverse_of_counterparts [IsAlgClosed k] {A : ι → Type*} [∀ i, Category* (A i)]
    [∀ i, Abelian (A i)] [∀ i, HasDerivedCategory.{w} (A i)] {Q : ι → Type*} [∀ i, Category* (Q i)]
    {c : CatCenter (HoCrystals P)} (hc : c * c = 1) {S : ι → ObjectProperty (HoCrystals P)}
    {U : ∀ i, HoCrystals P ⥤ Q i} {T : ∀ i, ObjectProperty (A i)}
    {V : ∀ i, DerivedCategory (A i) ⥤ Q i} {d : ι → ℤ}
    (h : ∀ i, IsCrystalWindow c (S i) (U i) (T i) (V i) (d i))
    {F : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    (hexh : ∀ G : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌, negatedCrystals c (hoObj G) →
      (∀ i K, withCohomology (T i) K → ((U i).obj (hoObj G) ≅ (V i).obj K) → K.IsGE (d i + 1)) →
        HasChartBound P (-1) G)
    {M : ∀ i, A i} [∀ i, Simple (M i)] [Nonempty ι] (hM : ∀ i, T i (M i))
    (e : ∀ i, IsCounterpart (U i) (V i) (d i) (M i) (hoObj F)) (hF : ∀ i, S i (hoObj F)) :
    IsSimplePerverse P F :=
  have ⟨i⟩ := ‹Nonempty ι›
  isSimplePerverse_of_windows hc h hexh hM (fun i => (e i).nonempty_iso.some)
    (fun i => Or.inl ⟨hF i, inferInstance⟩) ⟨i, Simple.not_isZero (M i)⟩

variable [IsAlgClosed k] {P' : ClassicalPrestack k}
  {Φ : P'.toBasedCategory ⥤ᵇ P.toBasedCategory} (hΦ : LiftsSmoothLocally Φ)
  (hfin : ∀ a : P'.obj, HasFiniteRationalFibres P' a → HasFiniteRationalFibres P (Φ.obj a))
  {β' : P'.baseCenter} {V : ι → SchemeWindow P' β'} (hV : AreExhausting V)
  [∀ i, HasDerivedCategory.{w} (DModule (V i).scheme.obj)]
  {E : ∀ i, DerivedCategory (DModule (V i).scheme.obj) ⥤
    HoCrystals (schemePrestack (V i).scheme.obj)}
  (hE : ∀ i, IsCrystalComparison (V i).scheme (E i))
  {F : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {M : ∀ i, DModule (V i).scheme.obj}
  (hM : ∀ i, dModulesOff (V i).scheme (V i).compl (M i))
  (h : ∀ i, IsCounterpart (hoPullback (V i).toPoints) (E i ⋙ hoPullback (V i).toScheme) (V i).dim
    (M i) ((hoPullback Φ).obj (hoObj F)))

include hE hM h

/-- Supports at a window are those of the D-module. -/
theorem isSupportedIn_source_iff_dModulesOff (i : ι) (Y : (V i).scheme.obj.left.Opens) :
    IsSupportedIn (V i).source ((dmodPullback (V i).toPoints).app _ ((dmodPullback Φ).app _ F))
      {b | ¬ Set.range ((V i).toScheme.obj b).2.left ⊆ Y} ↔ dModulesOff (V i).scheme Y (M i) := by
  have hK := (withCohomology_singleFunctor_iff (dModulesOff_of_mono (U := (V i).compl))
    ((V i).dim : ℤ)).2 (hM i)
  obtain ⟨e⟩ := (h i).nonempty_iso
  exact ((V i).isSupportedIn_source_iff (hE i) hK
    (G := (dmodPullback (V i).toPoints).app _ ((dmodPullback Φ).app _ F)) e Y).trans
      (withCohomology_singleFunctor_iff (dModulesOff_of_mono (U := Y)) ((V i).dim : ℤ))

include hfin in
/-- **Supports of crystals give supports of D-modules.** -/
theorem dModulesOff_of_isSupportedIn {Z : Set P.obj} (hF : IsSupportedIn P F Z) (i : ι)
    (Y : (V i).scheme.obj.left.Opens)
    (hZ : ∀ (b : (V i).source.obj), ∀ c ∈ Z, Nonempty (P.p.obj c ≅ CommAlgCat.of k k) →
      Nonempty (Φ.obj ((V i).toPoints.obj b) ≅ c) →
        ¬ Set.range ((V i).toScheme.obj b).2.left ⊆ Y) : dModulesOff (V i).scheme Y (M i) := by
  refine (isSupportedIn_source_iff_dModulesOff hE hM h i Y).1 ?_
  have h' := isSupportedIn_pullback Φ hfin (Z' := {b | ∃ c ∈ Z,
    Nonempty (P.p.obj c ≅ CommAlgCat.of k k) ∧ Nonempty (Φ.obj b ≅ c)})
    (fun _ c hc hc' hi => ⟨c, hc, hc', hi⟩) hF
  refine isSupportedIn_pullback (V i).toPoints (fun _ => hasFiniteRationalFibres_obj _
    fun _ _ hb => (V i).nonempty_iso_of_toPoints hb) (fun b' b hb _ ⟨j'⟩ => ?_) h'
  obtain ⟨c, hc, hc', ⟨j⟩⟩ := hb
  exact hZ b' c hc hc' ⟨Φ.mapIso j' ≪≫ j⟩

include hΦ hV

/-- **Supports of D-modules give supports of crystals.** -/
theorem isSupportedIn_of_schemeWindows {Z : Set P.obj} (Y : ∀ i, (V i).scheme.obj.left.Opens)
    (hY : ∀ i, dModulesOff (V i).scheme (Y i) (M i))
    (hZ : ∀ i (b : (V i).source.obj), Nonempty ((V i).source.p.obj b ≅ CommAlgCat.of k k) →
      ¬ Set.range ((V i).toScheme.obj b).2.left ⊆ Y i → Φ.obj ((V i).toPoints.obj b) ∈ Z) :
    IsSupportedIn P F Z :=
  hΦ.isSupportedIn (hV.isSupportedIn fun i => isSupportedIn_mono (fun b hb hb' => hZ i b hb' hb)
    ((isSupportedIn_source_iff_dModulesOff hE hM h i (Y i)).2 (hY i)))

include hfin in
/-- **Simple perverse crystals from simple D-modules.** -/
theorem isSimplePerverse_of_schemeWindows [Nonempty ι]
    [Quasicategory (QCoh P'.deRham : SSet.{u + 1})] [∀ i, Simple (M i)]
    (hequiv : InfinityCat.IsEquivalence (dmodPullback Φ)) {β : P.baseCenter}
    (hβ : β * β = 1) (hβ' : β' * β' = 1) (hcentre : ∀ a, Φ.map (β'.1.app a) = β.1.app (Φ.obj a))
    (hF : ∀ i, negatedCrystalsOff (P'.hoCentre β') (V i).off ((hoPullback Φ).obj (hoObj F))) :
    IsSimplePerverse P F := by
  have := quasicategory_qcoh P.deRham
  have hneg : ∀ X, negatedCrystals (P.hoCentre β) X ↔
      negatedCrystals (P'.hoCentre β') ((hoPullback Φ).obj X) := fun X =>
    ⟨negatedCrystals_hoPullback Φ hcentre, negatedCrystals_of_hoPullback Φ hcentre (by
      have := isEquivalence_hoFunctor_map hequiv
      exact (hoPullback Φ).map_injective)⟩
  have := fun i => isClosedUnderIsomorphisms_negatedCrystalsOff (P'.hoCentre β') (V i).off
  have hw := fun i => ((V i).isCrystalWindow (hE i) hβ').of_pullback hΦ hfin hequiv hneg
  have hc : P.hoCentre β * P.hoCentre β = 1 := by rw [← map_mul, hβ, map_one]
  refine isSimplePerverse_of_counterparts hc hw (fun G hG hK => ?_) hM (fun i => (h i).of_obj) hF
  rw [← hΦ.hasChartBound_pullback_iff hfin]
  refine hV.hasChartBound fun i => ?_
  obtain ⟨K, hK', ⟨eK⟩⟩ := (hw i).exists_window hG
  exact ((V i).hasChartBound_source_iff (hE i) hK' eK (-1)).2
    ((sub_neg_eq_add ((V i).dim : ℤ) 1).symm ▸ hK i K hK' eK)

end Values

end SatakeTheory

end
