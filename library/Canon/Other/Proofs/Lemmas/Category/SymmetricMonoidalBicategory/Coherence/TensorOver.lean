import Canon.Other.Proofs.Lemmas.Category.Bicategory.Over
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# Tensor products of 2-cells over an object

Cells over two objects give one over their tensor product, and the comparisons of the tensor
product with composites and identities lie over the target. A square followed by a cell over an
object gives a cell over it, and naturality of squares passes to these cells.
-/

namespace Canon.BicatOver

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u

variable {M : Type u} [Bicategory.{w, v} M]

/-- A square followed by a cell over an object. -/
abbrev ofSquare {a a' b b' t : M} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    {R : b' ⟶ t} {P : b ⟶ t} (s : BicatSquare u v f g) (r : g ≫ R ≅ P) : f ≫ v ≫ R ≅ u ≫ P :=
  (α_ f v R).symm ≪≫ whiskerRightIso s R ≪≫ α_ u g R ≪≫ whiskerLeftIso u r

/-- Naturality of squares passes to the cells over an object. -/
theorem IsOver.ofSquare {a a' b b' t : M} {u : a ⟶ b} {v : a' ⟶ b'} {f f₁ : a ⟶ a'}
    {g g₁ : b ⟶ b'} {R : b' ⟶ t} {P : b ⟶ t} {s : BicatSquare u v f g}
    {s₁ : BicatSquare u v f₁ g₁} {r : g ≫ R ≅ P} {r₁ : g₁ ≫ R ≅ P} {p : f ⟶ f₁} {q : g ⟶ g₁}
    (h : BicatSquare.IsNatural s s₁ p q) (hq : IsOver q r r₁) :
    IsOver p (BicatOver.ofSquare s r) (BicatOver.ofSquare s₁ r₁) := by
  simp only [IsOver, BicatSquare.IsNatural] at h hq ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, ← hq]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h]
  simp

variable [SymmetricMonoidalBicategoryData M] {a b c a' b' c' t t' : M}

/-- The tensor product of two cells over objects. -/
abbrev tensor {f : a ⟶ b} {f' : a' ⟶ b'} {Q : b ⟶ t} {P : a ⟶ t} {Q' : b' ⟶ t'} {P' : a' ⟶ t'}
    (r : f ≫ Q ≅ P) (r' : f' ≫ Q' ≅ P') :
    tensorHom f f' ≫ tensorHom Q Q' ≅ tensorHom P P' :=
  tensorComp f f' Q Q' ≪≫ tensorIso r r'

/-- A cell over an object with a factor in front. -/
abbrev tensorLeft (c : M) {f : a ⟶ b} {Q : b ⟶ t} {P : a ⟶ t} (r : f ≫ Q ≅ P) :
    tensorHom (𝟙 c) f ≫ tensorHom (𝟙 c) Q ≅ tensorHom (𝟙 c) P :=
  tensor (λ_ (𝟙 c)) r

/-- A cell over an object with a factor behind. -/
abbrev tensorRight {f : a ⟶ b} {Q : b ⟶ t} {P : a ⟶ t} (r : f ≫ Q ≅ P) (c : M) :
    tensorHom f (𝟙 c) ≫ tensorHom Q (𝟙 c) ≅ tensorHom P (𝟙 c) :=
  tensor r (λ_ (𝟙 c))

variable {f f₁ : a ⟶ b} {g g₁ : a' ⟶ b'} {Q : b ⟶ t} {P : a ⟶ t} {Q' : b' ⟶ t'} {P' : a' ⟶ t'}
  {r : f ≫ Q ≅ P} {r₁ : f₁ ≫ Q ≅ P} {s : g ≫ Q' ≅ P'} {s₁ : g₁ ≫ Q' ≅ P'}

/-- The tensor product of 2-cells over objects lies over their tensor product. -/
theorem IsOver.tensor {η : f ⟶ f₁} {θ : g ⟶ g₁} (h : IsOver η r r₁) (h' : IsOver θ s s₁) :
    IsOver (tensorHom₂ η θ) (BicatOver.tensor r s) (BicatOver.tensor r₁ s₁) :=
  IsOver.map (B := M × M) SymmetricMonoidalBicategoryData.tensor
    (P := P ×ₘ P') (Q := Q ×ₘ Q') (f := f ×ₘ g) (f' := f₁ ×ₘ g₁)
    (r := Iso.prod r s) (s := Iso.prod r₁ s₁) (η := η ×ₘ θ) (Prod.ext h h')

/-- The tensor product with an identity in front keeps a 2-cell over the target. -/
theorem IsOver.tensorLeft (c : M) {η : f ⟶ f₁} (h : IsOver η r r₁) :
    IsOver (tensorHom₂ (𝟙 (𝟙 c)) η) (BicatOver.tensorLeft c r) (BicatOver.tensorLeft c r₁) :=
  (isOver_refl _).tensor h

/-- The tensor product with an identity behind keeps a 2-cell over the target. -/
theorem IsOver.tensorRight (c : M) {η : f ⟶ f₁} (h : IsOver η r r₁) :
    IsOver (tensorHom₂ η (𝟙 (𝟙 c))) (BicatOver.tensorRight r c) (BicatOver.tensorRight r₁ c) :=
  h.tensor (isOver_refl _)

/-- The comparison of tensor products with composites lies over the target. -/
theorem isOver_tensorComp {f' : b ⟶ c} {g' : b' ⟶ c'} {R : c ⟶ t} {R' : c' ⟶ t'}
    {Q : b ⟶ t} {Q' : b' ⟶ t'} {P : a ⟶ t} {P' : a' ⟶ t'} (r : f ≫ Q ≅ P) (r' : f' ≫ R ≅ Q)
    (s : g ≫ Q' ≅ P') (s' : g' ≫ R' ≅ Q') :
    IsOver (tensorComp f g f' g').hom (comp (tensor r s) (tensor r' s'))
      (tensor (comp r r') (comp s s')) :=
  (isOver_mapComp (B := M × M) SymmetricMonoidalBicategoryData.tensor (P := P ×ₘ P')
    (Q := Q ×ₘ Q') (R := R ×ₘ R') (f := f ×ₘ g)
    (g := f' ×ₘ g') (Iso.prod r s) (Iso.prod r' s')).inv_cells

/-- The comparison of tensor products with identities lies over the target. -/
theorem isOver_tensorId (P : a ⟶ t) (P' : a' ⟶ t') :
    IsOver (tensorId a a').hom (tensor (λ_ P) (λ_ P')) (λ_ (tensorHom P P')) :=
  isOver_mapId (B := M × M) SymmetricMonoidalBicategoryData.tensor (P ×ₘ P')

/-- The comparison of composites tensored on the left lies over the target. -/
theorem isOver_compTensorLeft (k : M) {f' : b ⟶ c} {R : c ⟶ t} {Q : b ⟶ t} {P : a ⟶ t}
    (r : f ≫ Q ≅ P) (r' : f' ≫ R ≅ Q) :
    IsOver (compTensorLeft k f f').hom (comp (tensorLeft k r) (tensorLeft k r'))
      (tensorLeft k (comp r r')) :=
  (isOver_tensorComp _ _ r r').trans ((isOver_leftUnitor _).tensor (isOver_refl _))

/-- The comparison of composites tensored on the right lies over the target. -/
theorem isOver_compTensorRight (k : M) {f' : b ⟶ c} {R : c ⟶ t} {Q : b ⟶ t} {P : a ⟶ t}
    (r : f ≫ Q ≅ P) (r' : f' ≫ R ≅ Q) :
    IsOver (compTensorRight f f' k).hom (comp (tensorRight r k) (tensorRight r' k))
      (tensorRight (comp r r') k) :=
  (isOver_tensorComp r r' _ _).trans ((isOver_refl _).tensor (isOver_leftUnitor _))

end Canon.BicatOver
