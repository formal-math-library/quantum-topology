import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowSlideNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Squares

/-!
# The slide past an inserted pair in layers

The slide of a factor past an inserted pair has three layers: the unit passes the factor, the
1-morphism of the pair passes it by the naturality of exchanges, and the exchange with the product
of the pair splits into those with its members. Only the middle layer involves the 1-morphism.

## Main definitions

* `unitInsertSquare`, `coevPassSquare`, `pairInsertSquare`: the three layers.

## Main results

* `coevHeadSlide_eq`: the slide is the composite of the layers.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M] {a b : M}

/-- An inserted unit passes a factor. -/
def unitInsertSquare (x z : M) :
    BicatSquare (𝟙 (tensorObj x z)) (swapHead x unit z)
      (tensorHom (𝟙 x) (leftUnitor z).inv) (leftUnitor (tensorObj x z)).inv :=
  leftUnitorInvSwapHead x z ≪≫ (λ_ _).symm

/-- A 1-morphism from the unit passes a factor. -/
def coevPassSquare {p : M} (c : unit ⟶ p) (x z : M) :
    BicatSquare (swapHead x unit z) (swapHead x p z)
      (tensorHom (𝟙 x) (tensorHom c (𝟙 z))) (tensorHom c (𝟙 (tensorObj x z))) :=
  swapHeadNat (𝟙 x) c (𝟙 z) ≪≫ whiskerLeftIso _ (tensorIso (Iso.refl c) (tensorId x z))

/-- The exchange with a product splits behind the bracketing. -/
def pairInsertSquare (x a b z : M) :
    BicatSquare (swapHead x (tensorObj a b) z) (swapPair x a b z)
      (tensorHom (𝟙 x) (associator a b z).hom) (associator a b (tensorObj x z)).hom :=
  whiskerLeftIso _ (blockExchange x a b z) ≪⊗≫
    whiskerRightIso (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit.symm
      (swapHead x (tensorObj a b) z ≫ (associator a b (tensorObj x z)).hom) ≪⊗≫ Iso.refl _

/-- The layers of a slide past an inserted pair, one below the other. -/
abbrev slideLayers (c : unit ⟶ tensorObj a b) (x z : M) :
    BicatSquare (𝟙 (tensorObj x z)) (swapPair x a b z)
      (tensorHom (𝟙 x) (leftUnitor z).inv ≫ tensorHom (𝟙 x) (tensorHom c (𝟙 z)) ≫
        tensorHom (𝟙 x) (associator a b z).hom)
      (coevHead c (tensorObj x z)) :=
  BicatSquare.comp (unitInsertSquare x z)
    (BicatSquare.comp (coevPassSquare c x z) (pairInsertSquare x a b z))

/-- A slide built step by step is the composite of three squares. -/
theorem slide_eq_layers {B : Type u} [Bicategory.{w, v} B] {n₀ n₁ n₂ n₃ m₁ m₂ m₃ : B}
    {l : n₀ ⟶ n₁} {g : n₁ ⟶ n₂} {k : n₂ ⟶ n₃} {k' : n₃ ⟶ n₂} {G : n₀ ⟶ n₃} {S : n₁ ⟶ m₁}
    {g₀ g₁ : m₁ ⟶ m₂} {S' : n₂ ⟶ m₂} {A : m₂ ⟶ m₃} {P : n₃ ⟶ m₃} {l' : n₀ ⟶ m₁}
    (γ : l ≫ g ≫ k ≅ G) (β : P ≅ k' ≫ S' ≫ A) (η : 𝟙 n₂ ≅ k ≫ k') (σ : g ≫ S' ≅ S ≫ g₀)
    (τ : g₀ ≅ g₁) (μ : l ≫ S ≅ l') :
    whiskerLeftIso G β ≪≫ whiskerRightIso γ.symm _ ≪⊗≫
        whiskerLeftIso (l ≫ g) (whiskerRightIso η.symm (S' ≫ A)) ≪⊗≫
        whiskerLeftIso l (whiskerRightIso (σ ≪≫ whiskerLeftIso S τ) A) ≪⊗≫
        whiskerRightIso μ (g₁ ≫ A) ≪⊗≫ Iso.refl (l' ≫ g₁ ≫ A) =
      whiskerRightIso γ.symm P ≪≫
        BicatSquare.comp (u := 𝟙 n₀) (v := S) (f := l) (g := l') (μ ≪≫ (λ_ l').symm)
          (BicatSquare.comp (u := S) (v := S') (w := P) (f := g) (g := g₁) (f' := k) (g' := A)
            (σ ≪≫ whiskerLeftIso S τ)
            (whiskerLeftIso k β ≪⊗≫ whiskerRightIso η.symm (S' ≫ A) ≪⊗≫ Iso.refl (S' ≫ A))) ≪≫
        λ_ _ := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  calc
    _ = 𝟙 _ ⊗≫ (G ◁ β.hom ≫ γ.inv ▷ (k' ≫ S' ≫ A)) ⊗≫ (l ≫ g) ◁ η.inv ▷ (S' ≫ A) ⊗≫
          l ◁ (σ.hom ≫ S ◁ τ.hom) ▷ A ⊗≫ μ.hom ▷ (g₁ ≫ A) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The slide past an inserted pair is the composite of its layers. -/
theorem coevHeadSlide_eq (c : unit ⟶ tensorObj a b) (x z : M) :
    coevHeadSlide c x z =
      whiskerRightIso (comp₃TensorLeft x (leftUnitor z).inv (tensorHom c (𝟙 z))
          (associator a b z).hom).symm _ ≪≫
        slideLayers c x z ≪≫ λ_ _ := by
  unfold coevHeadSlide slideLayers unitInsertSquare coevPassSquare pairInsertSquare
  generalize blockExchange x a b z = β,
    (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit = η,
    swapHeadNat (𝟙 x) c (𝟙 z) = σ, leftUnitorInvSwapHead x z = μ,
    tensorIso (Iso.refl c) (tensorId x z) = τ,
    comp₃TensorLeft x (leftUnitor z).inv (tensorHom c (𝟙 z)) (associator a b z).hom = γ
  refine Eq.trans ?_ ((slide_eq_layers γ β η σ τ μ).trans ?_)
  all_goals ext
  all_goals dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
    BicategoricalCoherence.iso]
  all_goals bicategory

end Canon.SymmetricMonoidalBicategoryData
