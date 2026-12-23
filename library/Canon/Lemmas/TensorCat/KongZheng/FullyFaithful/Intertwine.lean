/-
Morphisms commuting with exchanges of two objects.
-/
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Morphisms commuting with exchanges

An exchange of two objects `A` and `G` of a monoidal category is a morphism
`A ⊗ G ⟶ G ⊗ A`; a half-braiding is a family of them. Two morphisms *intertwine* two exchanges
when their tensor products in the two orders commute with them.

* `TensorCat.KongZheng.Intertwines`: the notion, closed under composition, with cancellation;
* `TensorCat.KongZheng.exchangeImage`: the image of an exchange under a monoidal functor, with
  `Intertwines.image`, `Intertwines.of_image` and `intertwines_natTrans`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace TensorCat.KongZheng

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

/-- The morphisms `f` and `g` intertwine the exchanges `s` and `t`. -/
def Intertwines {A B G H : C} (f : A ⟶ B) (g : G ⟶ H) (s : A ⊗ G ⟶ G ⊗ A)
    (t : B ⊗ H ⟶ H ⊗ B) : Prop :=
  s ≫ (g ⊗ₘ f) = (f ⊗ₘ g) ≫ t

/-- The image of an exchange under a monoidal functor. -/
def exchangeImage (F : C ⥤ D) [F.Monoidal] {A G : C} (s : A ⊗ G ⟶ G ⊗ A) :
    F.obj A ⊗ F.obj G ⟶ F.obj G ⊗ F.obj A :=
  μ F A G ≫ F.map s ≫ δ F G A

namespace Intertwines

variable {A B B' G H H' : C} {f : A ⟶ B} {g : G ⟶ H} {f' : B ⟶ B'} {g' : H ⟶ H'}
  {s : A ⊗ G ⟶ G ⊗ A} {t : B ⊗ H ⟶ H ⊗ B} {u : B' ⊗ H' ⟶ H' ⊗ B'}

/-- Intertwining morphisms compose. -/
theorem comp (h : Intertwines f g s t) (h' : Intertwines f' g' t u) :
    Intertwines (f ≫ f') (g ≫ g') s u := by
  unfold Intertwines at h h' ⊢
  rw [← tensorHom_comp_tensorHom, reassoc_of% h, h', ← Category.assoc, tensorHom_comp_tensorHom]

/-- The second of two intertwining pairs cancels. -/
theorem of_comp_right [Mono f'] [Mono (g' ⊗ₘ f')] (h : Intertwines (f ≫ f') (g ≫ g') s u)
    (h' : Intertwines f' g' t u) : Intertwines f g s t := by
  unfold Intertwines at h h' ⊢
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, ← h',
    ← Category.assoc, ← Category.assoc, cancel_mono] at h
  exact h

/-- The first of two intertwining pairs cancels. -/
theorem of_comp_left [Epi (f ⊗ₘ g)] (h : Intertwines (f ≫ f') (g ≫ g') s u)
    (h' : Intertwines f g s t) : Intertwines f' g' t u := by
  unfold Intertwines at h h' ⊢
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, reassoc_of% h', Category.assoc,
    cancel_epi] at h
  exact h

/-- The images of intertwining morphisms intertwine the images. -/
theorem image (F : C ⥤ D) [F.Monoidal] (h : Intertwines f g s t) :
    Intertwines (F.map f) (F.map g) (exchangeImage F s) (exchangeImage F t) := by
  unfold Intertwines at h ⊢
  simp only [exchangeImage, Category.assoc]
  rw [μ_natural_assoc, δ_natural, ← F.map_comp_assoc, h, F.map_comp_assoc]

/-- A faithful monoidal functor reflects intertwining. -/
theorem of_image (F : C ⥤ D) [F.Monoidal] [F.Faithful]
    (h : Intertwines (F.map f) (F.map g) (exchangeImage F s) (exchangeImage F t)) :
    Intertwines f g s t := by
  unfold Intertwines at h ⊢
  simp only [exchangeImage, Category.assoc] at h
  rw [μ_natural_assoc, δ_natural, cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono,
    ← F.map_comp, ← F.map_comp] at h
  exact F.map_injective h

end Intertwines

/-- The image under a composite functor. -/
theorem exchangeImage_comp (F : C ⥤ D) [F.Monoidal] (G : D ⥤ E) [G.Monoidal] {A B : C}
    (s : A ⊗ B ⟶ B ⊗ A) :
    exchangeImage (F ⋙ G) s = exchangeImage G (exchangeImage F s) := by
  simp [exchangeImage]

/-- The components of a monoidal transformation intertwine the two images of an exchange. -/
theorem intertwines_natTrans {F F' : C ⥤ D} [F.Monoidal] [F'.Monoidal] (τ : F ⟶ F')
    [NatTrans.IsMonoidal τ] {A G : C} (s : A ⊗ G ⟶ G ⊗ A) :
    Intertwines (τ.app A) (τ.app G) (exchangeImage F s) (exchangeImage F' s) := by
  unfold Intertwines exchangeImage
  rw [← cancel_mono (μ F' G A)]
  simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
  rw [← NatTrans.IsMonoidal.tensor (τ := τ) G A, Functor.Monoidal.δ_μ_assoc, τ.naturality,
    NatTrans.IsMonoidal.tensor_assoc]

end TensorCat.KongZheng
