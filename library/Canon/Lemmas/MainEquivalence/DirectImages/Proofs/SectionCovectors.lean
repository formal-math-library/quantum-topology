import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ClosedExtension

/-!
# Covectors of crystals on a section

A map sees isolated covectors, and it has a section that is a closed immersion. Extend a crystal on
the target by zero along the section. The direct image of the extension is the given crystal, so the
covectors of the crystal are covectors of the extension at the points of the section.

## Main result

* `SatakeTheory.MainEquivalence.mem_characteristicPoints_of_section`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsTheory
open DerivedGeometry.ClassicalPrestack (FunctorCovector ofFunctor)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A]

/-- **A crystal is its direct image along the identity.** -/
theorem isDirectImageCovector_of_eq_id {F : CommAlgCat.{u} k ⥤ Type u} {f : F ⟶ F} (hf : f = 𝟙 F)
    {M : Crystals F} {μ : A →ₐ[k] End M} {K : CommAlgCat.{u} k} [IsDomain K] {χ : A →ₐ[k] K}
    {y : F.obj K} {ξ : FunctorCovector y}
    (h : IsCharacteristic (X := ofFunctor F) (x := (⟨K, y⟩ : F.Elements)) μ χ ξ) :
    IsDirectImageCovector f μ χ ξ := by
  subst hf
  have h₁ : ∀ R : Crystals F ⥤ Crystals F, R = 𝟭 _ → ∃ η : M ⟶ R.obj M,
      R.IsUniversalArrowTo η ∧ ∀ a, μ a ≫ η = η ≫ R.map (μ a) := by
    rintro _ rfl
    exact ⟨𝟙 M, fun N => ⟨fun f g h => by simpa using h, fun f => ⟨f, by simp⟩⟩, fun a => by simp⟩
  obtain ⟨η, hη, hμ⟩ := h₁ (inverse (𝟙 F)) ((congrArg Prestack.sheafPullback
    ((functorDeRham k).map_id F)).trans (Prestack.sheafPullback_id _))
  exact ⟨M, η, μ, hη, hμ, h⟩

variable [IsNoetherianRing A] {E Y : Over (Spec (CommRingCat.of k))} [Smooth E.hom]
  [IsSeparated E.hom] {p : E ⟶ Y} {s : Y ⟶ E} [IsClosedImmersion s.left] (hs : s ≫ p = 𝟙 Y)
  (hp : SeesIsolatedCovectors ((Scheme.schemePoints (.of k)).map p))
  {M : SchemeCrystals Y} {μ : A →ₐ[k] End M} {N : SchemeCrystals E} {β : A →ₐ[k] End N}
  (hN : vanishesOff E (Set.range s.left) N) {η : M ⟶ (schemeInverse s).obj N}
  (hη : (schemeInverse s).IsUniversalArrowTo η)
  (hβ : ∀ a, μ a ≫ η = η ≫ (schemeInverse s).map (β a))
  {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] {χ : A →ₐ[k] CommAlgCat.of k K}
  {y : ((Scheme.schemePoints (.of k)).obj Y).obj (.of k K)} {ξ : FunctorCovector y}

include hs hp hN hη hβ

/-- **Covectors of extensions from a section**: the direct image along the map is the crystal on the
target, and a covector of the target is isolated. -/
theorem mem_characteristicPoints_of_section
    (h' : ∃ (N' : SchemeCrystals Y) (η : N ⟶ (schemeInverse p).obj N'),
      (schemeInverse p).IsUniversalArrowTo η)
    (h : IsCharacteristic (X := ofFunctor ((Scheme.schemePoints (.of k)).obj Y))
      (x := (⟨_, y⟩ : ((Scheme.schemePoints (.of k)).obj Y).Elements)) μ χ ξ) :
    ((Scheme.schemePoints (.of k)).map s).app (.of k K) y ∈
      characteristicPoints ((Scheme.schemePoints (.of k)).map p) β χ ξ := by
  have h₀ : characteristicPoints ((Scheme.schemePoints (.of k)).map p) β χ ξ ⊆
      {((Scheme.schemePoints (.of k)).map s).app (.of k K) y} := by
    intro x hx
    have hr := hx.2.range_subset (Field.toIsField K) s.left.isClosedEmbedding.isClosed_range hN
    obtain ⟨y', rfl⟩ := ClosedSupport.liftsReducedPoints_of_isClosedImmersion s (.of k K)
      inferInstance x hr
    have h : (y' ≫ s) ≫ p = y := hx.1
    rw [Category.assoc, hs, Category.comp_id] at h
    rw [h]
    rfl
  have h₁ : IsDirectImageCovector ((Scheme.schemePoints (.of k)).map s ≫
      (Scheme.schemePoints (.of k)).map p) μ χ ξ :=
    isDirectImageCovector_of_eq_id (by
      rw [← Functor.map_comp, hs, CategoryTheory.Functor.map_id]) h
  rw [isDirectImageCovector_comp_iff hη hβ,
    isDirectImageCovector_iff_nonempty hp h' ((Set.finite_singleton _).subset h₀)] at h₁
  obtain ⟨x, hx⟩ := h₁
  exact h₀ hx ▸ hx

end SatakeTheory.MainEquivalence

end
