import Canon.Lemmas.LanglandsTheory.Hecke.UniversalStep
import Canon.Lemmas.SatakeTheory.Existence.KeepsAt

/-!
# Arrows whose images are split epimorphisms

Let a category over a base have images under an arrow `g` of the base.  An arrow over the identity
of the source of `g` has a split image if its image under `g` is a split epimorphism.  Functors that
keep images keep such arrows.

## Main definitions and results

* `MainEquivalence.HasSplitImage`: arrows with a split image.
* `MainEquivalence.HasSplitImage.map`: functors keep such arrows.
-/

open CategoryTheory SatakeTheory LanglandsTheory

namespace MainEquivalence

variable {𝒮 𝒳 𝒴 : Type*} [Category* 𝒮] [Category* 𝒳] [Category* 𝒴] (P : 𝒳 ⥤ 𝒮) {Q : 𝒴 ⥤ 𝒮}
  {Φ : 𝒳 ⥤ 𝒴} {R S : 𝒮} {g : R ⟶ S} {x y : 𝒳} {φ : x ⟶ y}

/-- An arrow **has a split image** under `g` when its image is a split epimorphism. -/
def HasSplitImage (g : R ⟶ S) (φ : x ⟶ y) : Prop :=
  ∃ (x' y' : 𝒳) (θ : x ⟶ x') (θ' : y ⟶ y') (ψ : x' ⟶ y'),
    P.IsStronglyCocartesian g θ ∧ P.IsStronglyCocartesian g θ' ∧ P.IsHomLift (𝟙 S) ψ ∧
      IsSplitEpi ψ ∧ θ ≫ ψ = φ ≫ θ'

variable {P}

/-- **Functors that keep images** keep arrows with a split image. -/
theorem HasSplitImage.map (h : HasSplitImage P g φ) (hΦ : Φ ⋙ Q = P) (hx : KeepsAt P Q Φ g x)
    (hy : KeepsAt P Q Φ g y) : HasSplitImage Q g (Φ.map φ) := by
  obtain ⟨x', y', θ, θ', ψ, hθ, hθ', hψ, _, e⟩ := h
  exact ⟨_, _, Φ.map θ, Φ.map θ', Φ.map ψ, hx _ hθ, hy _ hθ', Hecke.isHomLift_map hΦ hψ,
    inferInstance, by rw [← Φ.map_comp, e, Φ.map_comp]⟩

end MainEquivalence
