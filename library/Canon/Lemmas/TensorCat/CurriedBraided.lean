/-
Monoidal functors on a product category and tensoring on the right, in curried form.
-/
import Canon.Lemmas.TensorCat.CurriedMonoidal
import Canon.TensorCat.ProdBraided

/-!
# Monoidal functors on a product category and tensoring on the right

Let `F : C × D ⥤ E` be a monoidal functor, the product `C × D` carrying the componentwise
tensor product. Tensoring on the right with `F (v, w)` is compared with tensoring on the
right with `v` and with `w` by the multiplication of `F`.

* `TensorCat.curry_μ_associativity`: the comparison commutes with the associators that move
  an object acting on the left inside.
* `TensorCat.μ_braiding_of_map_eq`, `TensorCat.curry_μ_braiding`: if `F` carries the pairs of
  braidings to the braiding, the comparison commutes with the isomorphisms
  `(m ⊗ b) ⊗ v ≅ (m ⊗ v) ⊗ b` that move an object acting on the right past `v` by the
  braiding.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  (F : C × D ⥤ E) [F.Monoidal]

/-- The associativity law of the multiplication of a monoidal functor on a product category,
in curried form, with the comultiplication on the pair that acts on the left: the
multiplication with `F (v, w)` on the right commutes with the associators. -/
theorem curry_μ_associativity (a₁ m v : C) (a₂ n w : D) :
    (δ F (a₁, a₂) (m, n) ▷ F.obj (v, w)) ≫
        (α_ (F.obj (a₁, a₂)) (F.obj (m, n)) (F.obj (v, w))).hom ≫
          F.obj (a₁, a₂) ◁ μ F (m, n) (v, w) =
      μ F (a₁ ⊗ m, a₂ ⊗ n) (v, w) ≫
        ((Functor.curry.obj F).map (α_ a₁ m v).hom).app ((a₂ ⊗ n) ⊗ w) ≫
          ((Functor.curry.obj F).obj (a₁ ⊗ m ⊗ v)).map (α_ a₂ n w).hom ≫
            δ F (a₁, a₂) (m ⊗ v, n ⊗ w) := by
  have h1 := Functor.LaxMonoidal.associativity F (a₁, a₂) (m, n) (v, w)
  simp only [Functor.curry_obj_map_app, Functor.curry_obj_obj_map]
  rw [← Category.assoc (F.map _), map_mkHom_comp]
  have h2 : F.map (Prod.mkHom (α_ a₁ m v).hom (α_ a₂ n w).hom) =
      F.map (α_ ((a₁, a₂) : C × D) (m, n) (v, w)).hom := rfl
  rw [h2, ← cancel_mono (μ F (a₁, a₂) (m ⊗ v, n ⊗ w))]
  simp only [Category.assoc]
  erw [Functor.Monoidal.δ_μ]
  erw [Category.comp_id, ← h1]
  rw [← Category.assoc, ← comp_whiskerRight, Functor.Monoidal.δ_μ, id_whiskerRight,
    Category.id_comp]
  rfl

variable [BraidedCategory E]

/-- For a monoidal functor `G` to a braided category and a morphism `βb : b ⊗ v ⟶ v ⊗ b` that
`G` carries to the braiding, the multiplication with `G v` on the right commutes with the
isomorphisms `(x ⊗ b) ⊗ v ≅ (x ⊗ v) ⊗ b` given by `βb` and by the braiding. -/
theorem μ_braiding_of_map_eq (G : C ⥤ E) [G.Monoidal] (x : C) {b v : C}
    (βb : b ⊗ v ⟶ v ⊗ b)
    (h : μ G b v ≫ G.map βb = (β_ (G.obj b) (G.obj v)).hom ≫ μ G v b) :
    (δ G x b ▷ G.obj v) ≫
        ((α_ (G.obj x) (G.obj b) (G.obj v)).hom ≫
          G.obj x ◁ (β_ (G.obj b) (G.obj v)).hom ≫
            (α_ (G.obj x) (G.obj v) (G.obj b)).inv) ≫
          μ G x v ▷ G.obj b =
      μ G (x ⊗ b) v ≫ G.map ((α_ x b v).hom ≫ x ◁ βb ≫ (α_ x v b).inv) ≫ δ G (x ⊗ v) b := by
  rw [← cancel_mono (μ G (x ⊗ v) b)]
  simp only [Category.assoc, Functor.map_comp, Functor.Monoidal.δ_μ, Category.comp_id]
  rw [← Functor.LaxMonoidal.associativity_inv G x v b,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← h, MonoidalCategory.whiskerLeft_comp_assoc,
    μ_natural_right_assoc, ← Functor.LaxMonoidal.associativity_assoc,
    ← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp]

variable [BraidedCategory C] [BraidedCategory D]

/-- A monoidal functor on a product category that carries the pairs of braidings to the
braiding, in curried form: the multiplication with `F (v, w)` on the right commutes with the
isomorphisms that move a pair acting on the right past `v`, `w` and `F (v, w)` by the
braidings. -/
theorem curry_μ_braiding (h : IsProdBraided F) (m b₁ v : C) (n b₂ w : D) :
    (δ F (m, n) (b₁, b₂) ▷ F.obj (v, w)) ≫
        ((α_ (F.obj (m, n)) (F.obj (b₁, b₂)) (F.obj (v, w))).hom ≫
          F.obj (m, n) ◁ (β_ (F.obj (b₁, b₂)) (F.obj (v, w))).hom ≫
            (α_ (F.obj (m, n)) (F.obj (v, w)) (F.obj (b₁, b₂))).inv) ≫
          μ F (m, n) (v, w) ▷ F.obj (b₁, b₂) =
      μ F (m ⊗ b₁, n ⊗ b₂) (v, w) ≫
        ((Functor.curry.obj F).map
            ((α_ m b₁ v).hom ≫ m ◁ (β_ b₁ v).hom ≫ (α_ m v b₁).inv)).app ((n ⊗ b₂) ⊗ w) ≫
          ((Functor.curry.obj F).obj ((m ⊗ v) ⊗ b₁)).map
              ((α_ n b₂ w).hom ≫ n ◁ (β_ b₂ w).hom ≫ (α_ n w b₂).inv) ≫
            δ F (m ⊗ v, n ⊗ w) (b₁, b₂) := by
  have h1 := μ_braiding_of_map_eq F ((m, n) : C × D) (b := (b₁, b₂)) (v := (v, w))
    (Prod.mkHom (β_ b₁ v).hom (β_ b₂ w).hom) (h b₁ v b₂ w)
  simp only [Functor.curry_obj_map_app, Functor.curry_obj_obj_map]
  rw [← Category.assoc (F.map _), map_mkHom_comp]
  exact h1

end TensorCat
