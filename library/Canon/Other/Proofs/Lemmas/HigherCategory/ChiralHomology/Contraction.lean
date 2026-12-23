import Canon.Other.Proofs.HigherCategory.Quasicategory.Section
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Products.Basic

/-!
# Sections moved along the contraction to an initial object

A category with an initial object is contracted to it by a functor on its product with an arrow.
A section moved along a natural transformation of functors to the base is again a section.

## Main definitions

* `Canon.contraction`, `Canon.contractionTo`
* `Canon.NerveSection.pushTransform`
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

section Contraction

variable {D : Type} [SmallCategory D] {ι : D} (hι : IsInitial ι)

/-- The contraction to an initial object: at `0` the initial object, at `1` the identity. -/
def contraction : Fin 2 × D ⥤ D where
  obj z := match z with
    | (0, _) => ι
    | (1, d) => d
  map {z z'} f := match z, z', f with
    | (0, _), (0, _), _ => 𝟙 ι
    | (0, _), (1, d'), _ => hι.to d'
    | (1, _), (0, _), f => absurd (leOfHom f.1) (show ¬(1 : Fin 2) ≤ 0 by decide)
    | (1, _), (1, _), f => f.2
  map_id z := by
    obtain ⟨e, d⟩ := z
    fin_cases e <;> rfl
  map_comp {x y z} f g := by
    obtain ⟨a, d⟩ := x; obtain ⟨b, d'⟩ := y; obtain ⟨c, d''⟩ := z
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
        | exact absurd (leOfHom f.1) (show ¬(1 : Fin 2) ≤ 0 by decide)
        | exact absurd (leOfHom g.1) (show ¬(1 : Fin 2) ≤ 0 by decide)
        | exact hι.hom_ext _ _
        | rfl

/-- The contraction maps to the projection. -/
def contractionTo : contraction hι ⟶ CategoryTheory.Prod.snd (Fin 2) D where
  app z := match z with
    | (0, d) => hι.to d
    | (1, d) => 𝟙 d
  naturality z z' f := by
    obtain ⟨a, d⟩ := z; obtain ⟨b, d'⟩ := z'
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd (leOfHom f.1) (show ¬(1 : Fin 2) ≤ 0 by decide)
        | exact hι.hom_ext _ _
        | exact (Category.comp_id _).trans (Category.id_comp _).symm

end Contraction

namespace NerveSection

variable {I D : Type} [SmallCategory I] [SmallCategory D] {X : SSet.{0}} {q : X ⟶ nerve D}
  {F : I ⥤ SSet.{u}} {G₀ G₁ : D ⥤ I}

/-- A section moved along a natural transformation of the functors to the base. -/
def pushTransform (s : NerveSection (q ≫ nerveMap G₀) F) (ε : G₀ ⟶ G₁) :
    NerveSection (q ≫ nerveMap G₁) F where
  app {m} x := (F.map (ε.app (show ComposableArrows D m.unop.len from q.app m x).right)).app m
    (s.app x)
  compat {m m'} g x := by
    have key : ∀ (σ : ComposableArrows D m'.unop.len) (G : ComposableArrows D m.unop.len)
        (_ : σ = (nerve D).map g G) (a₀ : G₀.obj σ.right ⟶ G₀.obj G.right)
        (a₁ : G₁.obj σ.right ⟶ G₁.obj G.right) (y : (F.obj (G₀.obj σ.right)).obj m'),
        a₀ ≫ ε.app G.right = ε.app σ.right ≫ a₁ →
        (F.map a₁).app m' ((F.map (ε.app σ.right)).app m' y) =
          (F.map (ε.app G.right)).app m' ((F.map a₀).app m' y) := by
      intro σ G _ a₀ a₁ y h
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← F.map_comp, ← h, F.map_comp]
      rfl
    refine (key _ (q.app m x) (NatTrans.naturality_apply q g x)
      (lastHom (q ≫ nerveMap G₀) g x) (lastHom (q ≫ nerveMap G₁) g x) _ ?_).trans
      ((congrArg ((F.map _).app m') (s.compat g x)).trans (NatTrans.naturality_apply (F.map _) g _))
    suffices h : ∀ (σ : ComposableArrows D m'.unop.len) (G : ComposableArrows D m.unop.len)
        (e : σ = (nerve D).map g G) (e₀ : G₀.obj σ.right = G₀.obj (G.obj _))
        (e₁ : G₁.obj σ.right = G₁.obj (G.obj _)),
        (eqToHom e₀ ≫ G₀.map (G.map (homOfLE (Fin.le_last (g.unop.toOrderHom
          (Fin.last m'.unop.len)))))) ≫ ε.app G.right =
          ε.app σ.right ≫ eqToHom e₁ ≫ G₁.map (G.map (homOfLE (Fin.le_last _))) from
      h _ (q.app m x) (NatTrans.naturality_apply q g x) _ _
    rintro σ G rfl e₀ e₁
    show (𝟙 _ ≫ G₀.map _) ≫ _ = _ ≫ 𝟙 _ ≫ G₁.map _
    rw [Category.id_comp, Category.id_comp]
    exact ε.naturality _

end NerveSection

end Canon
