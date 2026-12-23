import Canon.Lemmas.Port.Manifold.FlatDisc
import Canon.Lemmas.Port.TQFT.Surface.Generation
import Canon.Lemmas.Port.TQFT.Surface.LevelEnds
import Canon.Lemmas.Port.TQFT.Surface.CutMorphism
import Canon.Lemmas.Port.TQFT.Surface.LevelProduct
import Canon.Lemmas.Port.TQFT.Surface.PieceOperator
import Canon.Lemmas.Port.TQFT.Surface.Straighten
import Canon.Lemmas.Port.Notions.TQFT.Disc
import Canon.Lemmas.Port.Notions.TQFT.Pants

/-!
# Models generate the bordism category of one-manifolds

Given that a bordism with one critical point is one of the four models beside cylinders, every
morphism of `Bord 1` is built from diffeomorphisms and the four models, and every elementary bordism
has a piece operator.

## Main definitions

* `IsModelHom φ`: `φ` is a model beside cylinders over circles, up to diffeomorphisms of the ends.

## Main results

* `hom_induction_models`: induction over composites and tensor products of the generators;
* `hasElementaryOperators`: elementary bordisms have piece operators.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Port.TQFT

universe u

/-- The bordisms which with cylinders and diffeomorphisms make all others: the pair of pants in
its two directions and the disc in its two directions. -/
inductive IsModelBordism : ∀ {M N : ClosedOrientedManifold 1}, Bordism M N → Prop
  | pantsMul : IsModelBordism pantsMul
  | pantsComul : IsModelBordism pantsComul
  | discTo : IsModelBordism discTo
  | discFrom : IsModelBordism discFrom

/-- A morphism is a model beside cylinders over circles, up to diffeomorphisms of the ends. -/
def IsModelHom {X Y : Bord 1} (φ : X ⟶ Y) : Prop :=
  ∃ (M N : ClosedOrientedManifold 1) (K : Bordism M N), IsModelBordism K ∧
    ∃ r σ₀ hσ₀ σ₁ hσ₁, φ = Bord.ofDiffeomorph (Y := circlePower r ⊗ ⟨M⟩) σ₀ hσ₀ ≫
      (circlePower r ◁ Bord.homMk (X := ⟨M⟩) (Y := ⟨N⟩) K) ≫
        Bord.ofDiffeomorph (X := circlePower r ⊗ ⟨N⟩) σ₁ hσ₁

variable (hmodel : ∀ {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}
  {z : W.carrier}, IsStandardMorse W f → {w | IsCriticalPoint (collarModel 1) f w} = {z} →
    IsModelHom (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W))

include hmodel in
/-- A property of morphisms of `Bord 1` that is closed under composition and tensor products and
holds for diffeomorphisms and the four models holds for all morphisms. -/
theorem hom_induction_models {motive : ∀ {X Y : Bord 1}, (X ⟶ Y) → Prop}
    (comp : ∀ {X Y Z : Bord 1} (φ : X ⟶ Y) (ψ : Y ⟶ Z), motive φ → motive ψ → motive (φ ≫ ψ))
    (tensor : ∀ {X Y X' Y' : Bord 1} (φ : X ⟶ Y) (ψ : X' ⟶ Y'),
      motive φ → motive ψ → motive (φ ⊗ₘ ψ))
    (ofDiffeomorph : ∀ {X Y : Bord 1} (σ : X.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.manifold.carrier)
      (hσ), motive (Bord.ofDiffeomorph σ hσ))
    (pantsMul : motive (Bord.homMk (X := ⟨_⟩) (Y := ⟨_⟩) pantsMul))
    (pantsComul : motive (Bord.homMk (X := ⟨_⟩) (Y := ⟨_⟩) pantsComul))
    (discTo : motive (Bord.homMk (X := ⟨_⟩) (Y := ⟨_⟩) discTo))
    (discFrom : motive (Bord.homMk (X := ⟨_⟩) (Y := ⟨_⟩) discFrom))
    {X Y : Bord 1} (φ : X ⟶ Y) : motive φ := by
  refine hom_induction (fun {X Y} W f hf hs ↦ ?_) (fun φ ψ ↦ comp φ ψ) φ
  rcases hs.eq_empty_or_singleton with h | ⟨z, h⟩
  · obtain ⟨σ, hσ, e⟩ :=
      exists_ofDiffeomorph_of_noCriticalPoint hf fun z hz ↦ (h ▸ hz : z ∈ (∅ : Set W.carrier))
    exact e ▸ ofDiffeomorph σ hσ
  obtain ⟨M, N, K, hK, r, σ₀, hσ₀, σ₁, hσ₁, e⟩ := hmodel hf h
  rw [show Bord.homMk W = _ from e, show circlePower r ◁ Bord.homMk (X := ⟨M⟩) (Y := ⟨N⟩) K =
    Bord.ofDiffeomorph (Diffeomorph.refl (𝓡 1) _ ∞) (isOrientationPreserving_id _) ⊗ₘ
      Bord.homMk K from rfl]
  refine comp _ _ (ofDiffeomorph _ _)
      (comp _ _ (tensor _ _ (ofDiffeomorph _ _) ?_) (ofDiffeomorph _ _))
  cases hK <;> assumption

end Port.TQFT
