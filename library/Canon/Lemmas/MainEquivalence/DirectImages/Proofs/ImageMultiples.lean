import Canon.Lemmas.MainEquivalence.Covectors.Proofs.ExteriorCrystals
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ActionMultiples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCoefficients

/-!
# Multiples of inverse images

Exterior products are multiples of an inverse image, and so are the inverse images of such
multiples.

## Main results

* `SatakeTheory.MainEquivalence.isMultiple_exteriorFunctor`: exterior products.
* `SatakeTheory.MainEquivalence.IsMultiple.comp_pullback`,
  `SatakeTheory.MainEquivalence.IsMultiple.schemeInverse_comp`: inverse images.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

section Sheaves

variable {A : Type*} [Semiring A] [Algebra k A] {V W Y Z : Prestack k}

/-- **Exterior products are multiples** of the inverse image of the first factor. -/
theorem isMultiple_exteriorFunctor (f : W ⟶ Y) (g : W ⟶ Z)
    {F : StableHomotopy (isStableCategory_qcoh Y)} (α : A →ₐ[k] End F)
    (N : StableHomotopy (isStableCategory_qcoh Z)) :
    IsMultiple ((hoPull g).obj N) (((hoPull f).mapEndAlgHom F).comp α)
      ((((exteriorFunctor f g).flip.obj N).mapEndAlgHom F).comp α) := by
  obtain ⟨i⟩ := nonempty_exteriorFunctor_iso f g
  let P := colourPullback f
  let Q := colourPullback g
  let i' : (colours W).obj (((exteriorFunctor f g).obj F).obj N) ≅
    P.obj ((colours Y).obj F) ⊗ Q.obj ((colours Z).obj N) := i.app (F, N)
  have h₁ (a : A) : (colours W).map (((exteriorFunctor f g).map (α a)).app N) ≫ i'.hom =
      i'.hom ≫ P.map ((colours Y).map (α a)) ▷ Q.obj ((colours Z).obj N) := by
    have h := i.hom.naturality ((α a, 𝟙 N) : (F, N) ⟶ (F, N))
    refine (congrArg (· ≫ i'.hom) ((congrArg (colours W).map ?_))).trans
      (h.trans (congrArg (i'.hom ≫ ·) ?_))
    · exact ((congrArg (_ ≫ ·) (((exteriorFunctor f g).obj F).map_id N)).trans
        (Category.comp_id _)).symm
    · rw [← MonoidalCategory.tensorHom_id]
      exact congrArg (_ ⊗ₘ ·) ((Q.congr_map ((colours Z).map_id N)).trans (Q.map_id _))
  refine ⟨i' ≪≫ β_ _ _ ≪≫ (((coloursPull g).app N).symm ⊗ᵢ ((coloursPull f).app F).symm),
    fun a => ?_⟩
  have h₂ : P.map ((colours Y).map (α a)) ≫ (coloursPull f).inv.app F =
      (coloursPull f).inv.app F ≫ (colours W).map ((hoPull f).map (α a)) :=
    (coloursPull f).inv.naturality (α a)
  have h₃ := congrArg (fun u => (colours W).obj ((hoPull g).obj N) ◁ u) h₂
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp] at h₃
  change (colours W).map (((exteriorFunctor f g).map (α a)).app N) ≫ _ =
    _ ≫ _ ◁ (colours W).map ((hoPull f).map (α a))
  simp only [Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom, Iso.app_inv,
    MonoidalCategory.tensorHom_def, Category.assoc, reassoc_of% h₁ a, ← h₃,
    BraidedCategory.braiding_naturality_left_assoc]
  rw [MonoidalCategory.whisker_exchange_assoc]

/-- Multiples of isomorphic sheaves with an action. -/
theorem IsMultiple.of_iso {K F F' G : StableHomotopy (isStableCategory_qcoh Y)} {α : A →ₐ[k] End F}
    {α' : A →ₐ[k] End F'} {β : A →ₐ[k] End G} (h : IsMultiple K α β) (i : F ≅ F')
    (hi : ∀ a, α a ≫ i.hom = i.hom ≫ α' a) : IsMultiple K α' β := by
  obtain ⟨e, he⟩ := h
  refine ⟨e ≪≫ whiskerLeftIso _ ((colours Y).mapIso i), fun a => ?_⟩
  have h₁ := congrArg (fun u => (colours Y).obj K ◁ u) ((colours Y).congr_map (hi a))
  simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp] at h₁
  simp [reassoc_of% he a, h₁]

/-- Inverse images of multiples of inverse images. -/
theorem IsMultiple.comp_pullback {f : W ⟶ Y} {g : W ⟶ Z}
    {F : StableHomotopy (isStableCategory_qcoh Y)} {α : A →ₐ[k] End F}
    {N : StableHomotopy (isStableCategory_qcoh Z)} {G : StableHomotopy (isStableCategory_qcoh W)}
    {β : A →ₐ[k] End G}
    (h : IsMultiple ((hoPull g).obj N) (((hoPull f).mapEndAlgHom F).comp α) β) (v : V ⟶ W)
    {f' : V ⟶ Y} {g' : V ⟶ Z} (hf : v ≫ f = f') (hg : v ≫ g = g') :
    IsMultiple ((hoPull g').obj N) (((hoPull f').mapEndAlgHom F).comp α)
      (((hoPull v).mapEndAlgHom G).comp β) := by
  refine ((h.pullback v).of_iso_left ((hoPullComp hg).app N)).of_iso ((hoPullComp hf).app F)
    fun a => ?_
  rw [Iso.app_hom]
  exact (hoPullComp hf).hom.naturality (α a)

/-- Multiples by an inverse image, as multiples by the inverse image of a sheaf. -/
theorem IsMultipleBy.exists_isMultiple {g : Y ⟶ Z} {F G : StableHomotopy (isStableCategory_qcoh Y)}
    {α : A →ₐ[k] End F} {β : A →ₐ[k] End G} (h : IsMultipleBy (colourPullback g)
      (fun a => (toSheafColours Y).map (β a)) (fun a => (toSheafColours Y).map (α a))) :
    ∃ N : StableHomotopy (isStableCategory_qcoh Z), IsMultiple ((hoPull g).obj N) α β := by
  obtain ⟨N, e, he⟩ := h
  let N' := (colours Z).objPreimage N
  let i : (colours Z).obj N' ≅ N := (colours Z).objObjPreimageIso N
  let j : (colourPullback g).obj N ≅ (colours Y).obj ((hoPull g).obj N') :=
    (colourPullback g).mapIso i.symm ≪≫ (coloursPull g).symm.app N'
  refine ⟨N', e ≪≫ whiskerRightIso j _, fun a => ?_⟩
  rw [Iso.trans_hom, reassoc_of% he a, Category.assoc]
  exact congrArg (e.hom ≫ ·) (whisker_exchange _ _)

end Sheaves

/-- Inverse images of multiples of inverse images of crystals on schemes. -/
theorem IsMultiple.schemeInverse_comp {A : Type u} [CommRing A] [Algebra k A]
    {X X' Y Z P P' : Over (Spec (CommRingCat.of k))} {φ : X ⟶ P} {b : X ⟶ Z} {f : X ⟶ Y}
    {G : SchemeCrystals Y} {δ : A →ₐ[k] End G} {N : SchemeCrystals P} {M : SchemeCrystals Z}
    {μ : A →ₐ[k] End M} (h : IsMultiple ((schemeInverse φ).obj N)
      (((schemeInverse b).mapEndAlgHom M).comp μ) (((schemeInverse f).mapEndAlgHom G).comp δ))
    (j : X' ⟶ X) {φ' : X' ⟶ P'} {i : P' ⟶ P} (w : j ≫ φ = φ' ≫ i) {b' : X' ⟶ Z} (hb : j ≫ b = b')
    {f' : X' ⟶ Y} (hf : j ≫ f = f') :
    IsMultiple ((schemeInverse φ').obj ((schemeInverse i).obj N))
      (((schemeInverse b').mapEndAlgHom M).comp μ)
        (((schemeInverse f').mapEndAlgHom G).comp δ) := by
  subst hb hf
  have hN : schemeInverse φ ⋙ schemeInverse j = schemeInverse i ⋙ schemeInverse φ' := by
    rw [← MainEquivalence.schemeInverse_comp, ← MainEquivalence.schemeInverse_comp, w]
  let e := eqToIso (MainEquivalence.schemeInverse_comp j b).symm
  let e' := eqToIso (MainEquivalence.schemeInverse_comp j f)
  refine (((h.pullback ((schemeDeRham k).map j)).of_iso_left ((eqToIso hN).app N)).of_iso (e.app M)
    fun r => ?_).of_iso_right (e'.app G) fun r => ?_
  · rw [Iso.app_hom]
    exact e.hom.naturality (μ r)
  · rw [Iso.app_hom]
    exact e'.hom.naturality (δ r)

end SatakeTheory.MainEquivalence

end
