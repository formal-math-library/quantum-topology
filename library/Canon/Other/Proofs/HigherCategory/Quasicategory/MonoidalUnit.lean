import Canon.Other.Proofs.HigherCategory.Quasicategory.HigherMonoidal

/-!
# Monoidal units of symmetric monoidal higher categories

The value at the finite pointed set with no further point is the empty tensor product: its objects
are the monoidal units.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.SymmetricMonoidalHigherCategory

/-- A monoidal unit of a symmetric monoidal higher category: an object of `C⟨0⟩`, whose image
under the map to `C⟨1⟩` is the unit object `1` of the tensor product.


-/
def MonoidalUnit {m : ℕ} (C : SymmetricMonoidalHigherCategory.{u} m) : Type u :=
  (C.diagram.obj (SegalGamma.mk 0, op (MultiSimplex.zero m))) _⦋0⦌

end Canon.SymmetricMonoidalHigherCategory
