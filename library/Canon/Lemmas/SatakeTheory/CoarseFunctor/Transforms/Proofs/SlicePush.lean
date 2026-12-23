import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartScheme
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.DirectImages
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.UniversalCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.UnitValue
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ClopenSection
import Canon.Lemmas.SatakeTheory.Tori.Orbit.LocalEdges

/-!
# Direct images of crystals: slices, gerbes of roots and covers of loci

Direct images of crystals with action restrict to a point of the target.  They pass from a gerbe of
square roots to the prestack below if `-1` acts trivially, and between prestacks in which a locus
has a common cover.

## Main results

* `SatakeTheory.Transforms.IsPushed.slice`
* `SatakeTheory.Transforms.IsPushed.exists_of_squareRootGerbe`
* `SatakeTheory.Transforms.IsPushed.exists_of_covers`
-/

noncomputable section

universe u

open CategoryTheory Opposite SSet InfinityCat DerivedGeometry LanglandsSpectral LanglandsStatement
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable sheafPullback underlyingPullback)
open InfinityCat.Operators (underlyingToColoursIso)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {W V X P Q S : ClassicalPrestack k}

open Crystals

namespace Crystals

variable {F G : W.toBasedCategory ⥤ᵇ V.toBasedCategory}

variable (F) in
/-- Pullback of crystals, compared with that of homotopy categories. -/
def pullIso : ofStable V ⋙ pull F ≅ sheafPullback (deRhamMap F) ⋙ ofStable W :=
  underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap F))

/-- Equivalent pullbacks of infinity-categories are isomorphic. -/
theorem nonempty_pull_iso_of_areNaturallyEquivalent
    (h : AreNaturallyEquivalent (underlyingPullback (deRhamMap F))
      (underlyingPullback (deRhamMap G))) : Nonempty (pull F ≅ pull G) := by
  have := fun W : Prestack k => (Prestack.isStableCategory_qcoh W).quasicategory
  obtain ⟨i⟩ := h.nonempty_iso_hoFunctor
  exact ⟨((Functor.whiskeringLeft _ _ _).obj (ofStable V)).preimageIso
    (pullIso F ≪≫ Functor.isoWhiskerRight i _ ≪≫ (pullIso G).symm)⟩

/-- Pullback is bijective on the maps out of a crystal if that of homotopy categories is. -/
theorem bijective_pull_map {M : Crystals V} (h : ∀ N, Function.Bijective
      fun φ : (toStable V).obj M ⟶ N => (sheafPullback (deRhamMap F)).map φ) (N : Crystals V) :
    Function.Bijective fun φ : M ⟶ N => (pull F).map φ :=
  bijective_map_of_iso (E := ofStable V) (E' := ofStable W) (pullIso F) h
    ((ofStable V).asEquivalence.counitIso.app M).symm N

end Crystals

variable {A : Type u} [CommRing A] [Algebra k A] {M : Crystals W} {α : A →ₐ[k] End M}
  {N : Crystals V} {β : A →ₐ[k] End N}

/-- A crystal is the direct image of its pullback if the two have the same maps. -/
theorem isPushed_of_bijective {q : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (hN : ∀ L : Crystals V, Function.Bijective fun φ : N ⟶ L => (pull q).map φ)
    (i : M ≅ (pull q).obj N) (hi : ∀ a, α a ≫ i.hom = i.hom ≫ mapAction (pull q) β a) :
    IsPushed q α β :=
  ⟨i.hom, fun L => (i.symm.homFromEquiv.bijective.comp (hN L) :), hi⟩

/-- The slice over a point, over the scheme of the point. -/
abbrev slicePoint (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) (v : V.obj) :
    (sliceTotal F v).toBasedCategory ⥤ᵇ (schemePoints (pointSpec v)).toBasedCategory :=
  (sliceMap F v).comp (chartToScheme V v)

/-- **Direct images restrict to points.** -/
theorem IsPushed.slice {F : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (hF : IsUniversallyLeftAdjointable (deRhamMap F)) (h : IsPushed F α β) (v : V.obj) :
    IsPushed (slicePoint F v) (mapAction (pull (elementsProj W _)) α)
      (mapAction (pull (pointFunctor V (𝟙 (pointSpec v)))) β) := by
  have := isEquivalence_sheafPullback_chartToScheme V v
  obtain ⟨η, hη, h⟩ := h
  let t := pull (elementsProj W (F.toFunctor ⋙ coyoneda.obj (op v)))
  let s := pull (elementsProj V (coyoneda.obj (op v)))
  have w := (deRhamMap_sliceMap_comp F v).symm
  obtain ⟨(e : pull F ⋙ t ≅ s ⋙ pull (sliceMap F v)), -, he⟩ := exists_colourPullback_square w
  obtain ⟨i⟩ : Nonempty (pull (pointFunctor V (𝟙 (pointSpec v))) ⋙ pull (chartToScheme V v) ≅ s) :=
    pull_comp (chartToScheme V v) (pointFunctor V (𝟙 (pointSpec v))) ▸
      nonempty_pull_iso_of_areNaturallyEquivalent (by
        rw [← LanglandsTheory.deRhamMap_comp_eq, Prestack.underlyingPullback_comp]
        exact areNaturallyEquivalent_chartToScheme V v)
  have h₁ : IsPushed (sliceMap F v) (mapAction t α) (mapAction s β) := by
    refine ⟨t.map η ≫ e.hom.app N, isUniversalArrowTo_colourPullback_push w
      (fun ζ hζ => Tori.isKeptUniversal_sliceMap hF hζ v) hη he, fun a => ?_⟩
    change t.map (α a) ≫ t.map η ≫ _ = _
    rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (e.hom.naturality (β a))
  have hf := Functor.FullyFaithful.ofFullyFaithful (sheafPullback (deRhamMap (chartToScheme V v)))
  exact h₁.comp (isPushed_of_bijective (bijective_pull_map fun _ => hf.map_bijective _ _)
    (i.app N).symm fun a => i.inv.naturality (β a))

/-- **Direct images descend along gerbes of square roots.** -/
theorem IsPushed.exists_of_squareRootGerbe (L : StackLine X)
    (hX : ∀ x : X.obj, IsReduced (X.p.obj x) → ∃ v : X.obj, Nonempty (v ⟶ x) ∧
      Algebra.FiniteType k (X.p.obj v) ∧ IsReduced (X.p.obj v))
    [Quasicategory (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})]
    {f : X.toBasedCategory ⥤ᵇ V.toBasedCategory} {M : Crystals (squareRootGerbe L)}
    {α : A →ₐ[k] End M}
    (hM : ((squareRootGerbe L).hoCentre (gerbeCentre L)).app ((toStable _).obj M) = 𝟙 _)
    (h : IsPushed ((squareRootGerbeProj L).comp f) α β) :
    ∃ (M₀ : Crystals X) (α₀ : A →ₐ[k] End M₀), IsPushed f α₀ β ∧
      ∃ i : (pull (squareRootGerbeProj L)).obj M₀ ≅ M,
        ∀ a, mapAction (pull (squareRootGerbeProj L)) α₀ a ≫ i.hom = i.hom ≫ α a := by
  have := quasicategory_dgAlgebra k
  obtain ⟨M₀, σ, hσ, -⟩ := (isUniversallyLeftAdjointable_deRhamMap_squareRootGerbeProj L
    hX).exists_isKeptUniversal (isEquivalence_toAnimated k) ((toStable _).obj M)
  have := LanglandsTheory.isIso_of_isUniversalArrowTo_squareRootGerbeProj hX hM hσ
  let i : M ≅ (pull (squareRootGerbeProj L)).obj ((ofStable X).obj M₀) :=
    ((ofStable _).asEquivalence.counitIso.app M).symm ≪≫
      (ofStable _).mapIso (@asIso _ _ _ _ σ this) ≪≫ (pullIso (squareRootGerbeProj L)).symm.app M₀
  have hi : (pull (squareRootGerbeProj L)).IsUniversalArrowTo i.hom :=
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      ((isUniversalArrowTo_colourPullback_iff _ σ).2 hσ)
  obtain ⟨α₀, hα⟩ := hi.exists_action α
  exact ⟨_, α₀, .of_comp ⟨i.hom, hi, hα⟩ h, i.symm, fun a => (Iso.comp_inv_eq i).2
    (((Iso.eq_inv_comp i).2 (hα a).symm).trans (Category.assoc _ _ _).symm)⟩

/-- **Crystals on a cover of a locus** have direct images supported in the locus, which restrict to
them. -/
theorem exists_iso_of_isLocusCover {q : S.toBasedCategory ⥤ᵇ Q.toBasedCategory} {U : Set Q.obj}
    (hq : IsLocusCover q U) (K : Crystals S) :
    ∃ (N : Crystals Q) (i : K ≅ (pull q).obj N), ZeroOver U ((toStable Q).obj N) ∧
      (pull q).IsUniversalArrowTo i.hom := by
  obtain ⟨M, hM, ⟨e⟩⟩ := hq.exists_crystalPullback_iso ((toStable S).obj K)
  have hM' : ZeroOver U ((toStable Q).obj ((ofStable Q).obj M)) :=
    hM.of_iso ((ofStable Q).asEquivalence.unitIso.app M)
  let i : K ≅ (pull q).obj ((ofStable Q).obj M) :=
    ((ofStable S).asEquivalence.counitIso.app K).symm ≪≫ (ofStable S).mapIso e.symm ≪≫
      (pullIso q).symm.app M
  exact ⟨_, i, hM', fun L => (i.symm.homFromEquiv.bijective.comp
    (bijective_pull_map (hq.bijective_crystalPullback_map hM') L) :)⟩

/-- **Direct images of supported crystals are seen on covers of the loci.** -/
theorem IsPushed.exists_of_covers {p : S.toBasedCategory ⥤ᵇ P.toBasedCategory}
    {q : S.toBasedCategory ⥤ᵇ Q.toBasedCategory} {f : P.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {g : Q.toBasedCategory ⥤ᵇ V.toBasedCategory} (hw : p.comp f = q.comp g) {O : Set P.obj}
    {U : Set Q.obj} (hp : IsLocusCover p O) (hq : IsLocusCover q U) {M : Crystals P}
    {α : A →ₐ[k] End M} (hM : ZeroOver O ((toStable P).obj M)) (h : IsPushed f α β) :
    ∃ (M' : Crystals Q) (α' : A →ₐ[k] End M'), ZeroOver U ((toStable Q).obj M') ∧
      IsPushed g α' β ∧ ∃ i : (pull p).obj M ≅ (pull q).obj M',
        ∀ a, mapAction (pull p) α a ≫ i.hom = i.hom ≫ mapAction (pull q) α' a := by
  obtain ⟨M', i, hM', hi⟩ := exists_iso_of_isLocusCover hq ((pull p).obj M)
  obtain ⟨α', hα⟩ := hi.exists_action (mapAction (pull p) α)
  exact ⟨M', α', hM', .of_comp ⟨i.hom, hi, hα⟩ (hw ▸ (isPushed_of_bijective
    (bijective_pull_map (hp.bijective_crystalPullback_map hM)) (Iso.refl _)
      fun a => by simp).comp h), i, hα⟩

end SatakeTheory.Transforms

end
