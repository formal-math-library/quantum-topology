import Canon.Other.Proofs.HigherCategory.EnAlgebra.EnMonoidal
import Canon.Other.Proofs.HigherCategory.Quasicategory.Section
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# `E_n`-algebras

An `E_n`-algebra in an `E_n`-monoidal quasicategory is an algebra for the operad `(Δ^op)^n`: a
section of the relative nerve which turns inert maps into equivalences.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

/-- The arrows of `(Δ^op)^n` opposite to inert maps. -/
def inert (n : ℕ) : MorphismProperty (MultiSimplex n)ᵒᵖ :=
  fun _ _ f ↦ IsInert f.unop

end MultiSimplex

/-- An `E_n`-algebra in a diagram of quasicategories on `(Δ^op)^n`, meant to be an `E_n`-monoidal
one: a section over the whole of `(Δ^op)^n` sending inert maps to coCartesian edges, that is to
equivalences after pushing forward.


-/
def EnAlgebra {n : ℕ} (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) : Type u :=
  {s : NerveSection (nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) F //
    s.PreservesCocartesian (MultiSimplex.inert n)}

namespace EnAlgebra

/-- The object of the underlying quasicategory: the value at `([1], …, [1])`. -/
def underlyingObject {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (A : EnAlgebra F) :
    (F.obj (op (MultiSimplex.one n))) _⦋0⦌ :=
  A.1.app (m := op ⦋0⦌) (ComposableArrows.mk₀ (op (MultiSimplex.one n)))

end EnAlgebra

end Canon
