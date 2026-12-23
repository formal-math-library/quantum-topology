/-
The number of a framed link of the sphere is unique.
-/
import Canon.Lemmas.FurtherTheory.SphereLinkValue.CutOpening
import Canon.Lemmas.FurtherTheory.SphereLinkValue.ValueIndependence
import Canon.Lyubashenko.SphereLink

/-!
# The number of a framed link of the sphere

The number `τ(L, Λ)` of a framed link `L` of the three-sphere is read off from a presenting link of
space and a tangle that is cut out of it.  At an element `Λ` fixed by the antipode of the coend it
does not depend on these choices.

## Main results

* `Lyubashenko.existsUnique_isSphereLinkValue`
-/

open scoped Manifold
open CategoryTheory MonoidalCategory Metric

namespace Lyubashenko

variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Every framed link of the sphere has exactly one number** at an element that the antipode
fixes, when the endomorphisms of the unit object are the scalars. -/
theorem existsUnique_isSphereLinkValue (hθ : TensorCat.IsRibbon θ) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {γ : F ⟶ F}
    (hγ : TensorCat.IsDualCoendAntipode (𝟭 C) F i γ) {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≫ γ = Λ)
    (hend : ∀ φ : 𝟙_ C ⟶ 𝟙_ C, ∃! t : k, φ = t • 𝟙 (𝟙_ C)) {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃! t : k, IsSphereLinkValue k hθ hγ.1 Λ L t := by
  obtain ⟨K, f, hK, hf⟩ := FurtherTheory.exists_presentsSphereLink_isCutTangle L
  obtain ⟨Φ, hΦ, -⟩ := hf.existsUnique_isInducedMorphism hθ hγ.1
  obtain ⟨t, ht, hu⟩ := hend (linkNumber hθ (𝟭 C) hΦ Λ)
  refine ⟨t, ⟨K, hK, f, hf, Φ, hΦ, ht⟩, ?_⟩
  rintro t' ⟨K', hK', f', hf', Φ', hΦ', ht'⟩
  exact hu t' ((FurtherTheory.linkNumber_eq_of_presentsSphereLink hθ hγ hΛ hK hK' hf hf' hΦ
    hΦ').trans ht')

end Lyubashenko
