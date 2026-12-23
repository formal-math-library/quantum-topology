import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowSlide
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# The slide past an elbow in layers

The slide of a factor past a removed pair is the pasting of three squares: the exchange with both
members is the exchange with their product, exchanges are natural, and the exchange with the unit
is invisible after the left unitor. Two factors slide layer by layer.

## Main definitions

* `swapPair`: the exchange of a factor with two factors, one after the other.
* `swapPairSquare`, `swapElbowSquare`, `swapUnitSquare`: the three squares of a slide.
* `BicatSquare.secondFirst`: two squares of factors in front, one above the other.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M] {a b : M}

/-- A factor exchanged with two factors, one after the other. -/
abbrev swapPair (x a b z : M) :
    tensorObj x (tensorObj a (tensorObj b z)) ⟶ tensorObj a (tensorObj b (tensorObj x z)) :=
  swapHead x a (tensorObj b z) ≫ tensorHom (𝟙 a) (swapHead x b z)

/-- Rebracketing carries the exchanges with two factors to the exchange with their product. -/
def swapPairSquare (x a b z : M) :
    BicatSquare (tensorHom (𝟙 x) (associator a b z).inv) (associator a b (tensorObj x z)).inv
      (swapPair x a b z) (swapHead x (tensorObj a b) z) :=
  whiskerRightIso (blockExchange x a b z) _ ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 x) (associator a b z).inv ≫ swapHead x (tensorObj a b) z)
      (associator a b (tensorObj x z)).unit.symm ≪⊗≫ Iso.refl _

/-- The exchange carries a 1-morphism past the exchanged factor. -/
def swapElbowSquare {p q : M} (e : p ⟶ q) (x z : M) :
    BicatSquare (tensorHom (𝟙 x) (tensorHom e (𝟙 z))) (tensorHom e (𝟙 (tensorObj x z)))
      (swapHead x p z) (swapHead x q z) :=
  whiskerLeftIso _ (tensorIso (Iso.refl e) (tensorId x z).symm) ≪≫
    (swapHeadNat (𝟙 x) e (𝟙 z)).symm

/-- The exchange with the unit is invisible after the left unitor. -/
def swapUnitSquare (x z : M) :
    BicatSquare (tensorHom (𝟙 x) (leftUnitor z).hom) (leftUnitor (tensorObj x z)).hom
      (swapHead x unit z) (𝟙 (tensorObj x z)) :=
  swapHeadLeftUnitor x z ≪≫ (ρ_ _).symm

/-- The slide past a removed pair is the pasting of its three squares. -/
theorem evHeadSlide_eq (e : tensorObj a b ⟶ unit) (x z : M) :
    evHeadSlide e x z =
      (α_ _ _ _).symm ≪≫
        BicatSquare.paste (swapPairSquare x a b z)
          (BicatSquare.paste (swapElbowSquare e x z) (swapUnitSquare x z)) ≪≫
        ρ_ _ ≪≫ comp₃TensorLeft x _ _ _ := by
  simp only [evHeadSlide, swapPairSquare, swapElbowSquare, swapUnitSquare]
  generalize blockExchange x a b z = β, (associator a b (tensorObj x z)).unit = η,
    swapHeadNat (𝟙 x) e (𝟙 z) = σ, swapHeadLeftUnitor x z = μ,
    tensorIso (Iso.refl e) (tensorId x z).symm = τ,
    comp₃TensorLeft x (associator a b z).inv (tensorHom e (𝟙 z)) (leftUnitor z).hom = γ
  ext
  dsimp [bicategoricalIsoComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso,
    BicategoricalCoherence.iso]
  bicategory

/-- A tensored square with an identity side, through the comparison of composites. -/
theorem tensor_id_rightUnitor (y : M) {p q r : M} {T : p ⟶ q} {v : q ⟶ r} {h : p ⟶ r}
    (s : BicatSquare h v T (𝟙 r)) :
    (BicatSquare.tensor (BicatSquare.id (𝟙 y)) s).hom ≫
        tensorHom (𝟙 y) h ◁ (tensorId y r).hom ≫ (ρ_ _).hom =
      (compTensorLeft y T v).hom ≫ tensorHom₂ (𝟙 (𝟙 y)) (s.hom ≫ (ρ_ h).hom) := by
  have k : tensorHom₂ (ρ_ (𝟙 y)).hom (ρ_ h).hom =
      (tensorComp (𝟙 y) h (𝟙 y) (𝟙 r)).inv ≫
        tensorHom (𝟙 y) h ◁ (tensorId y r).hom ≫ (ρ_ _).hom :=
    tensor.map₂_right_unitor (𝟙 y ×ₘ h : (y, p) ⟶ (y, r))
  change ((tensorComp _ _ _ _).hom ≫
      tensorHom₂ ((ρ_ (𝟙 y)).hom ≫ (λ_ (𝟙 y)).inv) s.hom ≫ (tensorComp _ _ _ _).inv) ≫ _ =
    ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (λ_ (𝟙 y)).hom (𝟙 _)) ≫ _
  simp only [Category.assoc]
  rw [← k, ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
  simp [unitors_equal]

end Canon.SymmetricMonoidalBicategoryData

namespace Canon.BicatSquare

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]

/-- A square behind a factor `y`, followed by a square of `y`: two factors, the second first. -/
abbrev secondFirst (y : M) {p p' q q' r r' : M} {h : p ⟶ p'} {k : q ⟶ q'} {l : r ⟶ r'}
    {T : p ⟶ q} {T' : p' ⟶ q'} {U : tensorObj y q ⟶ r} {U' : tensorObj y q' ⟶ r'}
    (s : BicatSquare h k T T') (t : BicatSquare (tensorHom (𝟙 y) k) l U U') :
    BicatSquare (tensorHom (𝟙 y) h) l (tensorHom (𝟙 y) T ≫ U) (tensorHom (𝟙 y) T' ≫ U') :=
  comp (tensor (BicatSquare.id (𝟙 y)) s) t

end Canon.BicatSquare
