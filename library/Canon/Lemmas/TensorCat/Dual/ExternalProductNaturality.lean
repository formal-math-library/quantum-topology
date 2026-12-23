/-
Naturality of the structure isomorphisms of an external product in the acting objects.
-/
import Canon.TensorCat.TC.Product

/-!
# Naturality in the acting objects

The isomorphisms `(a₁ ⊙ₗ m) ⊠ (a₂ ⊙ₗ n) ≅ (a₁ ⊠ a₂) ⊙ₗ (m ⊠ n)` of an external product of
finite bimodule categories, and the inverses of the corresponding isomorphisms for the right
actions, are natural in the acting objects and in the objects acted on.

* `TensorCat.FinBimodCat.ExternalProduct.leftIso_hom_naturality_acting`,
  `TensorCat.FinBimodCat.ExternalProduct.rightIso_inv_naturality_acting`: in both acting
  objects.
* `TensorCat.FinBimodCat.ExternalProduct.leftIso_hom_naturality_fst`,
  `TensorCat.FinBimodCat.ExternalProduct.rightIso_inv_naturality_fst`: in the first one.
* `TensorCat.FinBimodCat.ExternalProduct.leftIso_hom_naturality_obj`,
  `TensorCat.FinBimodCat.ExternalProduct.rightIso_hom_naturality_obj`: in the first object
  acted on.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

namespace FinBimodCat.ExternalProduct

variable {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A₁ B₁}
  {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
  {TB : FinTensorCat.Product B₁ B₂ B} {X : FinBimodCat k A B}

/-- The left isomorphism of an external product is natural in the two acting objects. -/
theorem leftIso_hom_naturality_acting (e : ExternalProduct M N TA TB X) {a₁ a₁' : A₁.carrier}
    {a₂ a₂' : A₂.carrier} (f₁ : a₁ ⟶ a₁') (f₂ : a₂ ⟶ a₂') (m : M.carrier) (n : N.carrier) :
    (e.functor.map (f₁ ⊵ₗ m)).app (a₂ ⊙ₗ n) ≫ (e.functor.obj (a₁' ⊙ₗ m)).map (f₂ ⊵ₗ n) ≫
        (e.leftIso a₁' a₂' m n).hom =
      (e.leftIso a₁ a₂ m n).hom ≫
        (TA.functor.map (Prod.mkHom f₁ f₂) ⊵ₗ (e.functor.obj m).obj n) := by
  simpa using e.leftIso_naturality f₁ f₂ (𝟙 m) (𝟙 n)

/-- The inverse of the right isomorphism of an external product is natural in the two acting
objects. -/
theorem rightIso_inv_naturality_acting (e : ExternalProduct M N TA TB X) (m : M.carrier)
    (n : N.carrier) {b₁ b₁' : B₁.carrier} {b₂ b₂' : B₂.carrier} (f₁ : b₁ ⟶ b₁')
    (f₂ : b₂ ⟶ b₂') :
    (e.functor.obj m).obj n ⊴ᵣ TB.functor.map (Prod.mkHom f₁ f₂) ≫
        (e.rightIso m n b₁' b₂').inv =
      (e.rightIso m n b₁ b₂).inv ≫ (e.functor.map (m ⊴ᵣ f₁)).app (n ⊙ᵣ b₂) ≫
        (e.functor.obj (m ⊙ᵣ b₁')).map (n ⊴ᵣ f₂) := by
  have h := e.rightIso_naturality (𝟙 m) (𝟙 n) f₁ f₂
  simp at h
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, Category.assoc, h]

/-- The left isomorphism of an external product is natural in the first acting object. -/
theorem leftIso_hom_naturality_fst (e : ExternalProduct M N TA TB X) {a₁ a₁' : A₁.carrier}
    (f : a₁ ⟶ a₁') (a₂ : A₂.carrier) (m : M.carrier) (n : N.carrier) :
    (e.functor.map (f ⊵ₗ m)).app (a₂ ⊙ₗ n) ≫ (e.leftIso a₁' a₂ m n).hom =
      (e.leftIso a₁ a₂ m n).hom ≫
        (TA.functor.map (Prod.mkHom f (𝟙 a₂)) ⊵ₗ (e.functor.obj m).obj n) := by
  simpa using e.leftIso_hom_naturality_acting f (𝟙 a₂) m n

/-- The left isomorphism of an external product is natural in the first object acted on. -/
theorem leftIso_hom_naturality_obj (e : ExternalProduct M N TA TB X) (a₁ : A₁.carrier)
    (a₂ : A₂.carrier) {m m' : M.carrier} (g : m ⟶ m') (n : N.carrier) :
    (e.functor.map (a₁ ⊴ₗ g)).app (a₂ ⊙ₗ n) ≫ (e.leftIso a₁ a₂ m' n).hom =
      (e.leftIso a₁ a₂ m n).hom ≫ TA.functor.obj (a₁, a₂) ⊴ₗ (e.functor.map g).app n := by
  have h := e.leftIso_naturality (𝟙 a₁) (𝟙 a₂) g (𝟙 n)
  rw [show Prod.mkHom (𝟙 a₁) (𝟙 a₂) = 𝟙 (a₁, a₂) from rfl,
    CategoryTheory.Functor.map_id TA.functor] at h
  simpa using h

/-- The right isomorphism of an external product is natural in the first object acted on. -/
theorem rightIso_hom_naturality_obj (e : ExternalProduct M N TA TB X) {m m' : M.carrier}
    (g : m ⟶ m') (n : N.carrier) (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    (e.functor.map (g ⊵ᵣ b₁)).app (n ⊙ᵣ b₂) ≫ (e.rightIso m' n b₁ b₂).hom =
      (e.rightIso m n b₁ b₂).hom ≫ (e.functor.map g).app n ⊵ᵣ TB.functor.obj (b₁, b₂) := by
  have h := e.rightIso_naturality g (𝟙 n) (𝟙 b₁) (𝟙 b₂)
  rw [show Prod.mkHom (𝟙 b₁) (𝟙 b₂) = 𝟙 (b₁, b₂) from rfl,
    CategoryTheory.Functor.map_id TB.functor] at h
  simpa using h

/-- The inverse of the right isomorphism of an external product is natural in the first
acting object. -/
theorem rightIso_inv_naturality_fst (e : ExternalProduct M N TA TB X) (m : M.carrier)
    (n : N.carrier) {b₁ b₁' : B₁.carrier} (f : b₁ ⟶ b₁') (b₂ : B₂.carrier) :
    (e.functor.obj m).obj n ⊴ᵣ TB.functor.map (Prod.mkHom f (𝟙 b₂)) ≫
        (e.rightIso m n b₁' b₂).inv =
      (e.rightIso m n b₁ b₂).inv ≫ (e.functor.map (m ⊴ᵣ f)).app (n ⊙ᵣ b₂) := by
  simpa using e.rightIso_inv_naturality_acting m n f (𝟙 b₂)

end FinBimodCat.ExternalProduct

end TensorCat
