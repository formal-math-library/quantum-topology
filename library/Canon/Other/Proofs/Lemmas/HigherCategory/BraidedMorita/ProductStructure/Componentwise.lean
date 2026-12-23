import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.RightAction

/-!
# Pairs acting componentwise on pairs

For a functor on pairs of two monoidal categories and a functor on pairs of two categories they
act on: isomorphisms by which pairs act componentwise, with their naturality and coherence. On
Deligne–Kelly products such actions exist.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 2.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u₁ u₂ u₃ u₄ u₅ u₆

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D]
  {P : Type u₃} [Category.{v} P] [MonoidalCategory P]
  {M : Type u₄} [Category.{v} M] {N : Type u₅} [Category.{v} N] {Z : Type u₆} [Category.{v} Z]

/-- Pairs act from the left componentwise on the values of `box`. -/
structure ComponentwiseLeft [MonoidalLeftAction C M] [MonoidalLeftAction D N]
    [MonoidalLeftAction P Z] (b : C × D ⥤ P) [b.Monoidal] (box : M × N ⥤ Z) where
  /-- The isomorphism. -/
  iso (p : C × D) (m : M) (n : N) : b.obj p ⊙ₗ box.obj (m, n) ≅ box.obj (p.1 ⊙ₗ m, p.2 ⊙ₗ n)
  naturality {p p' : C × D} (f : p ⟶ p') {m m' : M} (g : m ⟶ m') {n n' : N} (h : n ⟶ n') :
    (b.map f ⊙ₗₘ box.map (g ×ₘ h)) ≫ (iso p' m' n').hom =
      (iso p m n).hom ≫ box.map ((f.1 ⊙ₗₘ g) ×ₘ (f.2 ⊙ₗₘ h))
  assoc (p p' : C × D) (m : M) (n : N) :
    (iso (p ⊗ p') m n).hom ≫ box.map ((αₗ p.1 p'.1 m).hom ×ₘ (αₗ p.2 p'.2 n).hom) =
      δ b p p' ⊵ₗ _ ≫ (αₗ (b.obj p) (b.obj p') _).hom ≫
        b.obj p ⊴ₗ (iso p' m n).hom ≫ (iso p _ _).hom
  unit (m : M) (n : N) :
    (iso (𝟙_ _) m n).hom ≫ box.map ((λₗ m).hom ×ₘ (λₗ n).hom) = η b ⊵ₗ _ ≫ (λₗ _).hom

/-- Pairs act from the right componentwise on the values of `box`. -/
structure ComponentwiseRight [MonoidalRightAction C M] [MonoidalRightAction D N]
    [MonoidalRightAction P Z] (b : C × D ⥤ P) [b.Monoidal] (box : M × N ⥤ Z) where
  /-- The isomorphism. -/
  iso (m : M) (n : N) (q : C × D) : box.obj (m, n) ⊙ᵣ b.obj q ≅ box.obj (m ⊙ᵣ q.1, n ⊙ᵣ q.2)
  naturality {m m' : M} (g : m ⟶ m') {n n' : N} (h : n ⟶ n') {q q' : C × D} (f : q ⟶ q') :
    (box.map (g ×ₘ h) ⊙ᵣₘ b.map f) ≫ (iso m' n' q').hom =
      (iso m n q).hom ≫ box.map ((g ⊙ᵣₘ f.1) ×ₘ (h ⊙ᵣₘ f.2))
  assoc (m : M) (n : N) (q q' : C × D) :
    (iso m n (q ⊗ q')).hom ≫ box.map ((αᵣ m q.1 q'.1).hom ×ₘ (αᵣ n q.2 q'.2).hom) =
      _ ⊴ᵣ δ b q q' ≫ (αᵣ _ (b.obj q) (b.obj q')).hom ≫
        (iso m n q).hom ⊵ᵣ b.obj q' ≫ (iso _ _ q').hom
  unit (m : M) (n : N) :
    (iso m n (𝟙_ _)).hom ≫ box.map ((ρᵣ m).hom ×ₘ (ρᵣ n).hom) = _ ⊴ᵣ η b ≫ (ρᵣ _).hom

namespace ComponentwiseLeft

variable [MonoidalLeftAction C M] [MonoidalLeftAction D N] [MonoidalLeftAction P Z]
  {b : C × D ⥤ P} [b.Monoidal] {box : M × N ⥤ Z} (L : ComponentwiseLeft b box)

@[reassoc]
theorem naturality_left {p p' : C × D} (f : p ⟶ p') (m : M) (n : N) :
    b.map f ⊵ₗ box.obj (m, n) ≫ (L.iso p' m n).hom =
      (L.iso p m n).hom ≫ box.map ((f.1 ⊵ₗ m) ×ₘ (f.2 ⊵ₗ n)) := by
  have h := L.naturality f (𝟙 m) (𝟙 n)
  simpa [← prod_id] using h

@[reassoc]
theorem naturality_right (p : C × D) {m m' : M} (g : m ⟶ m') {n n' : N} (h : n ⟶ n') :
    b.obj p ⊴ₗ box.map (g ×ₘ h) ≫ (L.iso p m' n').hom =
      (L.iso p m n).hom ≫ box.map ((p.1 ⊴ₗ g) ×ₘ (p.2 ⊴ₗ h)) := by
  simpa using L.naturality (𝟙 p) g h

end ComponentwiseLeft

namespace ComponentwiseRight

variable [MonoidalRightAction C M] [MonoidalRightAction D N] [MonoidalRightAction P Z]
  {b : C × D ⥤ P} [b.Monoidal] {box : M × N ⥤ Z} (R : ComponentwiseRight b box)

@[reassoc]
theorem naturality_right (m : M) (n : N) {q q' : C × D} (f : q ⟶ q') :
    box.obj (m, n) ⊴ᵣ b.map f ≫ (R.iso m n q').hom =
      (R.iso m n q).hom ≫ box.map ((m ⊴ᵣ f.1) ×ₘ (n ⊴ᵣ f.2)) := by
  have h := R.naturality (𝟙 m) (𝟙 n) f
  simpa [← prod_id] using h

@[reassoc]
theorem naturality_left {m m' : M} (g : m ⟶ m') {n n' : N} (h : n ⟶ n') (q : C × D) :
    box.map (g ×ₘ h) ⊵ᵣ b.obj q ≫ (R.iso m' n' q).hom =
      (R.iso m n q).hom ≫ box.map ((g ⊵ᵣ q.1) ×ₘ (h ⊵ᵣ q.2)) := by
  simpa using R.naturality g h (𝟙 q)

end ComponentwiseRight

end Canon
