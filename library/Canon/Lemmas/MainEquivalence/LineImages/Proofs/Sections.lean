import Canon.Lemmas.MainEquivalence.LineImages.Proofs.Lines

/-!
# Direct images of sheaves on a section

Sheaves of crystals on a family of affine lines that vanish off a section have their restrictions to
the section as direct images.

## Main definitions and results

* `SatakeTheory.MainEquivalence.vanishesOff`: sheaves that vanish off the values of a morphism.
* `SatakeTheory.MainEquivalence.nonempty_lineImage_section`: the direct images.
-/

noncomputable section

universe u

open CategoryTheory Limits LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.Kashiwara (CutOut avoiding cutOut_avoiding)
open InfinityCat.Operators (underlyingToColoursIso isEquivalence_underlyingToColours)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k}

/-- **Maps out of sheaves on a cut-out locus** are seen on a cover of it. -/
theorem bijective_colourPullback_map_of_coversLocus {S O : Set X.obj} (h : CutOut X S O)
    {Φ : Y.toBasedCategory ⥤ᵇ X.toBasedCategory} (hΦ : CoversLocus Φ S)
    (hff : ∀ a b : Y.obj, Function.Bijective (Φ.map : (a ⟶ b) → _)) {M : sheafColours X.deRham}
    (hM : zeroColours O M) (N : sheafColours X.deRham) :
    Function.Bijective ((colourPullback (deRhamMap Φ)).map : (M ⟶ N) → _) := by
  obtain ⟨M', hM', ⟨e⟩⟩ := hM
  have : (toSheafColours X.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor X.deRham)
  have : (toSheafColours Y.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor Y.deRham)
  exact bijective_map_of_square (F := toSheafColours _) (F' := toSheafColours _)
    (T := crystalPullback Φ) (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _))
    (hΦ.bijective_hoPullback_map (fun a b _ => hff a b) h (mem_zeroCrystals_iff.2 hM')) e.symm
      ((toSheafColours _).objObjPreimageIso N).symm

/-- Sheaves are zero over a set of points when they are so over its parts in a cut-out locus and in
the complement. -/
theorem zeroColours_of_cutOut {S O A : Set X.obj} (h : CutOut X S O)
    (hA : ∀ {a b : X.obj}, (a ⟶ b) → a ∈ A → b ∈ A) {M : sheafColours X.deRham}
    (hS : zeroColours (A ∩ S) M) (hO : zeroColours (A ∩ O) M) : zeroColours A M := by
  have : (toSheafColours X.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor X.deRham)
  have i := (toSheafColours X.deRham).objObjPreimageIso M
  rw [zeroColours_iff i] at hS hO ⊢
  exact zeroOver_of_cutOut h hA hS hO

omit [CharZero k] in
/-- A section of a family of elements is given by elements. -/
theorem exists_section_eq {C : Type*} [Category* C] {P : C ⥤ Type*} {F : C ⥤ P.Elements} {G : C ⥤ C}
    (h : F ⋙ CategoryOfElements.π P = G) :
    ∃ s : (G ⋙ P).sections, ∀ x, F.obj x = ⟨G.obj x, s.1 x⟩ := by
  subst h
  exact ⟨⟨fun x => (F.obj x).2, fun f => (F.map f).2⟩, fun x => rfl⟩

/-- The sheaves that vanish off the values of a morphism. -/
def vanishesOff (σ : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) :
    ObjectProperty (sheafColours X.deRham) :=
  zeroColours (avoiding X {x | ∃ y, Nonempty (σ.obj y ⟶ x)})

/-- Sheaves that vanish at infinity and off a section of the affine lines do so off the section. -/
theorem CompletedLine.zeroColours_avoiding_atSection {L : CompletedLine k}
    {τ : X.toBasedCategory ⥤ᵇ (timesFunctor X (forget (CommAlgCat.{u} k))).toBasedCategory}
    {s : (X.p ⋙ forget (CommAlgCat.{u} k)).sections}
    (hρ : τ.comp (timesFunctorIncl X (L.chart 0)) = L.lineSection 0 s)
    {N : sheafColours (timesFunctor X L.points).deRham} (hN : L.vanishesAtInfinity X N)
    (hN' : vanishesOff τ ((colourPullback (deRhamMap (timesFunctorIncl X (L.chart 0)))).obj N)) :
    zeroColours (avoiding _ (L.atSection 0 s)) N := by
  refine zeroColours_of_cutOut (L.cutOut_atSection 1 (CompletedLine.zeroSection X))
    mem_avoiding_of_hom
    (zeroColours_anti Set.inter_subset_right (CompletedLine.vanishesAtInfinity_iff.1 hN))
    (zeroColours_anti ?_ (zeroColours_reached (timesFunctorIncl X (L.chart 0)) mem_avoiding_of_hom
      hN'))
  rintro a ⟨ha, ha'⟩
  obtain ⟨b, rfl⟩ := L.exists_chart_obj_eq zero_ne_one ha'
  refine ⟨b, fun c f hc ⟨x, ⟨g⟩⟩ => ha _ ((timesFunctorIncl X (L.chart 0)).map f) hc ?_, ⟨𝟙 _⟩⟩
  have hx : (timesFunctorIncl X (L.chart 0)).obj (τ.obj x) ∈ L.atSection 0 s :=
    (congrArg (fun F => F.obj x ∈ L.atSection 0 s) hρ).mpr rfl
  have h := (timesFunctorIncl X (L.chart 0)).map g
  exact (L.snd_eq_of_hom h hx).trans (congrArg ((L.chart 0).app _) (s.2 h.1))

/-- **The direct image of sheaves on a section** of a family of affine lines. -/
theorem nonempty_lineImage_section {D : Type*} [Category* D]
    {τ : X.toBasedCategory ⥤ᵇ (timesFunctor X (forget (CommAlgCat.{u} k))).toBasedCategory}
    (hτ : τ.comp (timesFunctorProj X _) = BasedFunctor.id _)
    {M : D ⥤ sheafColours (timesFunctor X (forget (CommAlgCat.{u} k))).deRham}
    (hM : ∀ F, vanishesOff τ (M.obj F)) {R} (hR : (unionLine k).IsLineImage (X := X) R) :
    Nonempty (M ⋙ R ≅ M ⋙ colourPullback (deRhamMap τ)) := by
  let L := unionLine k
  obtain ⟨s, hs⟩ := exists_section_eq (F := τ.toFunctor) (G := 𝟭 _) (congrArg (·.toFunctor) hτ)
  have hρ : τ.comp (timesFunctorIncl X (L.chart 0)) = L.lineSection 0 s :=
    based_ext (elements_functor_ext (congrArg (·.toFunctor) hτ) fun x =>
      congrArg (timesFunctorIncl X (L.chart 0)).obj (hs x))
  obtain ⟨E, hE, ⟨e⟩⟩ := (CompletedLine.isEquivalenceOnto_chart (L := L) X).exists_lift
    (C := 𝟭 _) fun _ => trivial
  have hA (F) : zeroColours (avoiding _ (L.atSection 0 s)) ((M ⋙ E).obj F) :=
    CompletedLine.zeroColours_avoiding_atSection hρ (hE _)
      (ObjectProperty.prop_of_iso (zeroColours _) (e.symm.app (M.obj F)) (hM F))
  have h := ObjectProperty.HasDirectImage.of_section
    (A := zeroColours (avoiding _ (L.atSection 0 s)))
    (q := colourPullback (deRhamMap (timesFunctorProj X L.points)))
    (z := colourPullback (deRhamMap (L.lineSection 0 s)))
    (exists_colourPullback_id ((LanglandsTheory.deRhamMap_comp_eq (L.lineSection 0 s)
      (timesFunctorProj X L.points)).trans (deRhamMap_id X))).choose
    fun N hN N' => bijective_colourPullback_map_of_coversLocus (L.cutOut_atSection 0 s)
      (L.coversLocus_lineSection 0 s) (L.bijective_lineSection_map 0 s) hN N'
  obtain ⟨η, hη⟩ := hR.exists_natTrans (M := M ⋙ E) fun F => hE _
  obtain ⟨i⟩ := h.nonempty_iso hA hη
  let l := eqToIso ((congrArg (fun ρ => colourPullback (deRhamMap ρ)) hρ).symm.trans
    (colourPullback_deRhamMap_comp τ (timesFunctorIncl X (L.chart 0))))
  exact ⟨Functor.isoWhiskerLeft M (Functor.isoWhiskerRight e.symm R) ≪≫ i ≪≫
    Functor.isoWhiskerLeft (M ⋙ E) l ≪≫
      Functor.isoWhiskerLeft M (Functor.isoWhiskerRight e (colourPullback (deRhamMap τ)))⟩

end SatakeTheory.MainEquivalence

end
