import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.ColourTransport
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitMap
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Transport

/-!
# Fibres of base changes as products

Let the fibres of a family over operators be products by transport along complementary operators,
or by its colours and a transport.  Then so are the fibres of its base changes, with the maps of
families that keep the colours.

See more: Lurie, *Higher topos theory*, Section 2.4.2.

## Main results

* `SatakeTheory.IsTransportOf.areNaturallyEquivalent_fibre`: transports fibre by fibre.
* `SatakeTheory.isEquivalence_lift_kept`: base changes of colours.
* `SatakeTheory.isEquivalence_lift_colours_baseChange`: base changes of a family with colours.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsTheory

namespace SatakeTheory

/-- Two functors that correspond to the parts of an equivalence to a product are the parts of
one. -/
theorem isEquivalence_lift_of_iso {A A' X X' Y Y' : SSet.{u}} [Quasicategory X']
    [Quasicategory Y'] (e : A ≅ A') (eX : X ≅ X')
    (eY : Y ≅ Y') {f : A ⟶ X} {g : A ⟶ Y} {f' : A' ⟶ X'} {g' : A' ⟶ Y'}
    (hf : AreNaturallyEquivalent (f ≫ eX.hom) (e.hom ≫ f'))
    (hg : AreNaturallyEquivalent (g ≫ eY.hom) (e.hom ≫ g')) (h : IsEquivalence (lift f' g')) :
    IsEquivalence (lift f g) := by
  have h₁ := h.iso_comp_iso e (Iso.refl _)
  rw [Iso.refl_hom, Category.comp_id, comp_lift] at h₁
  obtain ⟨_, _, -⟩ := id h₁
  have h₂ := (h₁.of_areNaturallyEquivalent
    ((hf.symm.lift_left _).trans (hg.symm.lift _))).iso_comp_iso
    (Iso.refl _) (eX.symm ⊗ᵢ eY.symm)
  simpa using h₂

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {R M K : SSet.{u}} {r : R ⟶ nerve O}
  {F G : D ⥤ O} {θ : F ⟶ G} {t : K ⟶ nerve D} {s e : K ⟶ R}

/-- Transports along a transformation are, fibre by fibre, the functors associated with its
values. -/
theorem IsTransportOf.areNaturallyEquivalent_fibre (hr : IsCoCartesianFibration r)
    (h : IsTransportOf r θ t s e) (X : D)
    {T : (fibre r (nerveEquiv.symm (F.obj X)) : SSet.{u}) ⟶ fibre r (nerveEquiv.symm (G.obj X))}
    (hT : IsAssociatedFunctor r (nerve.edgeMk (θ.app X)) T)
    {a : (fibre t (nerveEquiv.symm X) : SSet.{u}) ⟶ fibre r (nerveEquiv.symm (F.obj X))}
    (ha : a ≫ (fibre r _).ι = (fibre t _).ι ≫ s)
    {b : (fibre t (nerveEquiv.symm X) : SSet.{u}) ⟶ fibre r (nerveEquiv.symm (G.obj X))}
    (hb : b ≫ (fibre r _).ι = (fibre t _).ι ≫ e) : AreNaturallyEquivalent b (a ≫ T) := by
  have := hr.1
  have := quasicategory_fibre r (nerveEquiv.symm (G.obj X))
  obtain ⟨H, hH, rfl, rfl, hHe⟩ := h
  refine (hT.areNaturallyEquivalent_comp_of_transformation hr (h := (fibre t _).ι ▷ Δ[1] ≫ H)
    ⟨?_, fun k => ?_⟩ ?_ ?_).symm
  · rw [Category.assoc, hH, ← comp_whiskerRight_assoc]
    exact (congrArg (fun φ => φ ▷ Δ[1] ≫ nerveHomotopy θ) (fibre_ι_comp _ _)).trans
      (const_whiskerRight_nerveHomotopy _ _ _)
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hHe _
  · rw [ι₀_comp_assoc, ha]
  · rw [ι₁_comp_assoc, hb]

/-- Transports in a base change are those of the family. -/
theorem areNaturallyEquivalent_baseChange {M : SSet.{u}} {aM : M ⟶ R} {pM : M ⟶ nerve D}
    (hr : IsCoCartesianFibration r) (sM : IsPullback aM pM r (nerveMap F)) {X Y : D} (g : X ⟶ Y)
    {T : (fibre r (nerveEquiv.symm (F.obj X)) : SSet.{u}) ⟶ fibre r (nerveEquiv.symm (F.obj Y))}
    (hT : IsAssociatedFunctor r (nerve.edgeMk (F.map g)) T)
    {a : (fibre pM (nerveEquiv.symm X) : SSet.{u}) ⟶ fibre pM (nerveEquiv.symm Y)}
    (ha : IsAssociatedFunctor pM (nerve.edgeMk g) a)
    {b : (fibre pM (nerveEquiv.symm X) : SSet.{u}) ⟶ fibre r (nerveEquiv.symm (F.obj X))}
    (hb : b ≫ (fibre r _).ι = (fibre pM _).ι ≫ aM)
    {c : (fibre pM (nerveEquiv.symm Y) : SSet.{u}) ⟶ fibre r (nerveEquiv.symm (F.obj Y))}
    (hc : c ≫ (fibre r _).ι = (fibre pM _).ι ≫ aM) : AreNaturallyEquivalent (a ≫ c) (b ≫ T) := by
  have := hr.1
  have := quasicategory_fibre r (nerveEquiv.symm (F.obj Y))
  obtain ⟨H, ⟨hH, hHe⟩, hH₀, hH₁⟩ := ha
  refine (hT.areNaturallyEquivalent_comp_of_transformation hr (h := H ≫ aM)
    ⟨?_, fun k => ?_⟩ ?_ ?_).symm
  · rw [Category.assoc, sM.w, reassoc_of% hH]
    exact congrArg (snd _ _ ≫ ·) ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)))
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hr.isCoCartesianEdge_app_of_isPullback sM (hHe k)
  · rw [← Category.assoc, hH₀, hb]
  · rw [← Category.assoc, hH₁, Category.assoc, Category.assoc, hc]

/-- **The fibres of a base change of colours as products**: colours that are kept, and transport
along a morphism of the base. -/
theorem isEquivalence_lift_kept {M B : SSet.{u}} {aM : M ⟶ R} {pM : M ⟶ nerve D} {aB : B ⟶ R}
    {pB : B ⟶ nerve D} (hr : IsCoCartesianFibration r) (sM : IsPullback aM pM r (nerveMap F))
    (sB : IsPullback aB pB r (nerveMap G)) {κ : M ⟶ B} (hκ : κ ≫ pB = pM)
    (h : IsTransportOf r θ pM aM (κ ≫ aB)) {X Y : D} (g : X ⟶ Y)
    {T : (fibre r (nerveEquiv.symm (F.obj X)) : SSet.{u}) ⟶ fibre r (nerveEquiv.symm (G.obj X))}
    (hT : IsAssociatedFunctor r (nerve.edgeMk (θ.app X)) T)
    {T' : (fibre r (nerveEquiv.symm (F.obj X)) : SSet.{u}) ⟶ fibre r (nerveEquiv.symm (F.obj Y))}
    (hT' : IsAssociatedFunctor r (nerve.edgeMk (F.map g)) T') (hTT' : IsEquivalence (lift T T'))
    {a : (fibre pM (nerveEquiv.symm X) : SSet.{u}) ⟶ fibre pM (nerveEquiv.symm Y)}
    (ha : IsAssociatedFunctor pM (nerve.edgeMk g) a) :
    IsEquivalence (lift (fibreMap κ hκ (nerveEquiv.symm X)) a) := by
  have := hr.1
  have := fun P => quasicategory_fibre r (nerveEquiv.symm P)
  have hv : ∀ (F : D ⥤ O) (X : D), (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm X) =
    nerveEquiv.symm (F.obj X) := fun F X => ComposableArrows.ext₀ rfl
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sM (hv F X)
  obtain ⟨e', he'⟩ := exists_fibre_iso_of_isPullback sM (hv F Y)
  obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback sB (hv G X)
  refine isEquivalence_lift_of_iso e c e' ?_
    (areNaturallyEquivalent_baseChange hr sM g hT' ha he he') hTT'
  refine h.areNaturallyEquivalent_fibre hr X hT he ?_
  rw [Category.assoc, hc, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ aB) (Subcomplex.lift_ι _ _)

variable {C : Type u} [Category.{0} C] {A : O ⥤ C} {S : SSet.{u}} {q : S ⟶ nerve C}
  {col : R ⟶ S}

/-- **The fibres of a base change of a family as products**: the colours, and transport along a
morphism of the base. -/
theorem isEquivalence_lift_colours_baseChange {M B : SSet.{u}} {aM : M ⟶ R} {pM : M ⟶ nerve D}
    {aB : B ⟶ S} {pB : B ⟶ nerve D} (hr : IsCoCartesianFibration r) (hq : IsCoCartesianFibration q)
    (hcol : col ≫ q = r ≫ nerveMap A) (sM : IsPullback aM pM r (nerveMap F))
    (sB : IsPullback aB pB q (nerveMap (F ⋙ A))) {γ : M ⟶ B} (hγ : γ ≫ pB = pM)
    (h : γ ≫ aB = aM ≫ col) {X Y : D} (g : X ⟶ Y)
    {T : (fibre r (nerveEquiv.symm (F.obj X)) : SSet.{u}) ⟶ fibre r (nerveEquiv.symm (F.obj Y))}
    (hT : IsAssociatedFunctor r (nerve.edgeMk (F.map g)) T)
    (hcT : IsEquivalence (lift (colourMap hcol _) T))
    {a : (fibre pM (nerveEquiv.symm X) : SSet.{u}) ⟶ fibre pM (nerveEquiv.symm Y)}
    (ha : IsAssociatedFunctor pM (nerve.edgeMk g) a) :
    IsEquivalence (lift (fibreMap γ hγ (nerveEquiv.symm X)) a) := by
  have := hr.1
  have := hq.1
  have := fun P => quasicategory_fibre r (nerveEquiv.symm P)
  have := fun P => quasicategory_fibre q P
  have hv : ∀ (F : D ⥤ O) (X : D), (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm X) =
    nerveEquiv.symm (F.obj X) := fun F X => ComposableArrows.ext₀ rfl
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sM (hv F X)
  obtain ⟨e', he'⟩ := exists_fibre_iso_of_isPullback sM (hv F Y)
  obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback sB (s := nerveEquiv.symm X)
    (v := (nerveMap A).app (op ⦋0⦌) (nerveEquiv.symm (F.obj X))) (ComposableArrows.ext₀ rfl)
  refine isEquivalence_lift_of_iso e c e' ?_
    (areNaturallyEquivalent_baseChange hr sM g hT ha he he') hcT
  have h₁ : fibreMap γ hγ (nerveEquiv.symm X) ≫ c.hom = e.hom ≫ colourMap hcol _ := by
    refine (cancel_mono (fibre q _).ι).1 ?_
    rw [Category.assoc, hc, ← Category.assoc]
    refine (congrArg (· ≫ aB) (Subcomplex.lift_ι _ _)).trans ?_
    rw [Category.assoc, h, ← Category.assoc, ← he, Category.assoc, Category.assoc]
    exact congrArg (e.hom ≫ ·) (colourMap_ι hcol _).symm
  rw [h₁]
  exact areNaturallyEquivalent_refl _

end SatakeTheory
