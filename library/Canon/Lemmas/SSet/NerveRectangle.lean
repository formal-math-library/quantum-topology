import Canon.Lemmas.SSet.NerveSquare

/-!
# Rectangles of commutative squares in the nerve of a category

A functor on `Fin 3 × Fin 2` gives a rectangle `Δ² × Δ¹ ⟶ N D`.

## Main definitions

* `SSet.NerveSquare.rectangleMap`: the rectangle of a functor on `Fin 3 × Fin 2`.
* `SSet.NerveSquare.rectangleFunctor`: the functor of two adjacent commutative squares.
-/

noncomputable section

namespace SSet.NerveSquare

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

variable {D : Type u} [SmallCategory D]

/-- The rectangle `Δ² × Δ¹ ⟶ N D` of a functor on `Fin 3 × Fin 2`. -/
def rectangleMap (G : Fin 3 × Fin 2 ⥤ D) : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ nerve D where
  app _ := ↾fun p ↦ Functor.prod' (stdSimplex.asOrderHom p.1).monotone.functor
    (stdSimplex.asOrderHom p.2).monotone.functor ⋙ G
  naturality _ _ _ := rfl

/-- The functor of two adjacent commutative squares, the first variable running from left to
right. -/
def rectangleFunctor {X Y U V Z W : D} {t : X ⟶ Y} {t' : Y ⟶ U} {l : X ⟶ V} {m : Y ⟶ Z}
    {r : U ⟶ W} {b : V ⟶ Z} {b' : Z ⟶ W} (w : t ≫ m = l ≫ b) (w' : t' ≫ r = m ≫ b') :
    Fin 3 × Fin 2 ⥤ D :=
  Functor.uncurry.obj (ComposableArrows.mk₂
    (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ l) (G := ComposableArrows.mk₁ m) t b w.symm)
    (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ m) (G := ComposableArrows.mk₁ r) t' b'
      w'.symm))

end SSet.NerveSquare
