/-
Two ways to adjoin the image of an idempotent to the boundary conditions.
-/
import Canon.Lemmas.Frobenius.OpenClosed.BoundaryKaroubi
import Canon.Published3.OpenClosed.BoundaryImage

/-!
# Adjoining the image of an idempotent to the boundary conditions

Both enlarged categories are made of the objects of the category of boundary conditions and of the
image of the idempotent, inside the idempotent completion.
-/

open CategoryTheory OpenClosed

universe u v u₁ w

namespace Published3.Links.BoundaryImage

variable {k : Type u₁} [Field k] {C : CommFrobeniusAlgebra.{u₁, w} k} {B : Type u}
  [Category.{v} B] [Preadditive B] [Linear k B] {a : B} {p : a ⟶ a} {hp : p ≫ p = p}

/-- The two enlarged categories of boundary conditions are one and the same linear category, and the
theories on it that extend `T` are equal. -/
theorem enlarge_eq_adjoinImage (T : BoundaryTheory C B) :
    T.enlarge (p := p) (hp := hp) = Published3.OpenClosed.adjoinImage T p hp :=
  rfl

end Published3.Links.BoundaryImage
