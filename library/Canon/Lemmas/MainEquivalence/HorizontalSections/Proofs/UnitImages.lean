import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TransformedFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows

/-!
# Universal arrows between direct images of units

Direct images of sheaves are unique, so they are the values of every right adjoint of the pullback.
Consider a commutative square of prestacks `Y' ⟶ Y ⟶ S` and `Y' ⟶ S' ⟶ S`, where `Y' ⟶ S'`
factors through `Z`.  Let `B ⟶ p^* C` be a universal arrow, `B` the direct image of the unit of `Z`
and `C` that of the unit of `Y`.  If the arrow is restriction of functions for one choice of these
direct images, it is for every choice.

## Main results

* `SatakeTheory.MainEquivalence.IsDirectImage.exists_iso`: direct images are unique.
* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_directImages`: restriction.
* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_of_isDirectImage`: restriction of functions.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Direct images are unique.** -/
theorem IsDirectImage.exists_iso {X Y : Prestack k} {p : X ⟶ Y} {M M' : sheafColours Y}
    {R : sheafColours X} {a : (colourPullback p).obj M ⟶ R} (ha : IsDirectImage p a)
    {a' : (colourPullback p).obj M' ⟶ R} (ha' : IsDirectImage p a') :
    ∃ f : M ≅ M', (colourPullback p).map f.hom ≫ a' = a := by
  have key {M M' : sheafColours Y} {a : (colourPullback p).obj M ⟶ R}
      {a' : (colourPullback p).obj M' ⟶ R} {f : M ⟶ M'} {g : M' ⟶ M} (ha : IsDirectImage p a)
      (hf : (colourPullback p).map f ≫ a' = a) (hg : (colourPullback p).map g ≫ a = a') :
      f ≫ g = 𝟙 M := (ha M).1 (by simp [hf, hg])
  obtain ⟨f, hf⟩ := (ha' M).2 a
  obtain ⟨g, hg⟩ := (ha M').2 a'
  exact ⟨⟨f, g, key ha hf hg, key ha' hg hf⟩, hf⟩

/-- The counit of an adjunction presents direct images. -/
theorem isDirectImage_counit {X Y : Prestack k} {p : X ⟶ Y} {Γ : sheafColours X ⥤ sheafColours Y}
    (adj : colourPullback p ⊣ Γ) (R : sheafColours X) : IsDirectImage p (adj.counit.app R) :=
  fun N => (adj.homEquiv N R).symm.bijective

variable {S S' Y Y' Z : Prestack k} {p : S' ⟶ S} {p' : Y' ⟶ Y} {π : Y ⟶ S} {g : Y' ⟶ S'}
  (w : p' ≫ π = g ≫ p) {r : Z ⟶ S'} {c : Y' ⟶ Z} (hc : c ≫ r = g)

/-- Restriction along a composite is natural. -/
theorem map_comp_restrictImage {M M' : sheafColours S'} {R R' : sheafColours Z}
    {a : (colourPullback r).obj M ⟶ R} {a' : (colourPullback r).obj M' ⟶ R'} {f : M ⟶ M'}
    {i : R ⟶ R'} (h : (colourPullback r).map f ≫ a' = a ≫ i) :
    (colourPullback g).map f ≫ restrictImage hc a' =
      restrictImage hc a ≫ (colourPullback c).map i := by
  subst hc
  have h' := Functor.congr_hom (SatakeTheory.colourPullback_comp (rfl : c ≫ r = _)) f
  simp only [Functor.comp_map] at h'
  simp [restrictImage, h', ← Functor.map_comp, h]

/-- **Restriction as a universal arrow** does not depend on the choice of the direct images. -/
theorem exists_isUniversalArrowTo_directImages [(colourPullback p').Full]
    [(colourPullback p').Faithful] {B B₁ : sheafColours S'} {C C₁ : sheafColours S}
    {N N₁ : sheafColours Y} {N' N₁' : sheafColours Z} {b : (colourPullback r).obj B ⟶ N'}
    (hb : IsDirectImage r b) {a : (colourPullback π).obj C ⟶ N} (ha : IsDirectImage π a)
    {e : B ⟶ (colourPullback p).obj C} (he : (colourPullback p).IsUniversalArrowTo e)
    (θ : (colourPullback p').obj N ≅ (colourPullback c).obj N')
    (H : (colourPullback g).map e ≫ pullImage w a ≫ θ.hom = restrictImage hc b)
    {b₁ : (colourPullback r).obj B₁ ⟶ N₁'} (hb₁ : IsDirectImage r b₁)
    {a₁ : (colourPullback π).obj C₁ ⟶ N₁} (ha₁ : IsDirectImage π a₁) (i : N' ≅ N₁')
    (θ₁ : (colourPullback p').obj N₁ ≅ (colourPullback c).obj N₁') :
    ∃ e₁ : B₁ ⟶ (colourPullback p).obj C₁, (colourPullback p).IsUniversalArrowTo e₁ ∧
      (colourPullback g).map e₁ ≫ pullImage w a₁ ≫ θ₁.hom = restrictImage hc b₁ := by
  let j : N ≅ N₁ := (colourPullback p').preimageIso
    (θ ≪≫ (colourPullback c).mapIso i ≪≫ θ₁.symm)
  have hj : (colourPullback p').map j.hom ≫ θ₁.hom = θ.hom ≫ (colourPullback c).map i.hom := by
    simp [j]
  obtain ⟨α, hα⟩ := (hb.comp_iso i).exists_iso hb₁
  obtain ⟨β, hβ⟩ := (ha.comp_iso j).exists_iso ha₁
  refine ⟨α.inv ≫ e ≫ (colourPullback p).map β.hom, (Functor.IsUniversalArrowTo.precomp_iff _ _).2
    ((Functor.IsUniversalArrowTo.postcomp_iff _ _).2 he), ?_⟩
  rw [← cancel_epi ((colourPullback g).map α.hom), map_comp_restrictImage hc hα,
    ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc, Functor.map_comp_assoc,
    ← Category.assoc _ (pullImage _ _), map_map_comp_pullImage w hβ, ← H]
  simp [hj]

/-- **Restriction of functions as a universal arrow**, for right adjoints of inverse images. -/
theorem exists_isUniversalArrowTo_of_isDirectImage [(colourPullback p').Full]
    [(colourPullback p').Faithful] {B : sheafColours S'} {C : sheafColours S} {N : sheafColours Y}
    {N' : sheafColours Z} {b : (colourPullback r).obj B ⟶ N'} (hb : IsDirectImage r b)
    {a : (colourPullback π).obj C ⟶ N} (ha : IsDirectImage π a)
    {e : B ⟶ (colourPullback p).obj C} (he : (colourPullback p).IsUniversalArrowTo e)
    (i : N' ≅ 𝟙_ (sheafColours Z)) (h : (colourPullback p').obj N = (colourPullback c).obj N')
    (H : (colourPullback g).map e ≫ pullImage w a ≫ eqToHom h = restrictImage hc b)
    {R : sheafColours Z ⥤ sheafColours S'} (adj : colourPullback r ⊣ R)
    {Q : sheafColours Y ⥤ sheafColours S} (adjq : colourPullback π ⊣ Q) :
    ∃ η : R.obj (𝟙_ _) ⟶ (colourPullback p).obj (Q.obj (𝟙_ _)),
      (colourPullback p).IsUniversalArrowTo η ∧
        (colourPullback g).map η ≫ pullImage w (adjq.counit.app (𝟙_ _)) ≫
            Functor.OplaxMonoidal.η (colourPullback p') =
          restrictImage hc (adj.counit.app (𝟙_ _)) ≫
            Functor.OplaxMonoidal.η (colourPullback c) := by
  obtain ⟨η, hη, H'⟩ := exists_isUniversalArrowTo_directImages w hc hb ha he (eqToIso h) H
    (isDirectImage_counit adj _) (isDirectImage_counit adjq _) i
    ((Functor.Monoidal.εIso (colourPullback p')).symm ≪≫
      Functor.Monoidal.εIso (colourPullback c))
  exact ⟨η, hη, by simp [← H']⟩

end SatakeTheory.MainEquivalence

end
