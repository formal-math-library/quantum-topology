import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.Frame
import Canon.Lemmas.MainEquivalence.Irregular.ActionFields

/-!
# Integrable modules over differential operators

A reductive group acts on an affine scheme.  The vectors of its Lie algebra give derivations of the
functions, so the Lie algebra acts on the modules over the differential operators.  A module is
integrable for a Borel subgroup if this comes from an action of the subgroup: the torus acts
through integral weights, and long products of the simple root vectors kill each element.

## Main definitions

* `HopfAlgebra.TriangularFrame.IsIntegrable`
-/

noncomputable section

open DerivedGeometry HopfAlgebra

namespace HopfAlgebra.TriangularFrame

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {X ι Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : RootDatum ι X Y} {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {b : D.Base} (F : TriangularFrame φ b) {R : Type*} [CommRing R] [Algebra k R]
  {P : RightComodule k H R} (hP : P.IsAlgebraCoaction)

/-- **Integrable modules**: the Borel subgroup of the vectors `F.e i` acts on a module over the
operators, through the fields of an action. -/
structure IsIntegrable (L : Type*) [AddCommGroup L] [Module (differentialOperators k R) L] :
    Prop where
  /-- Every element is a sum of vectors with integral weights. -/
  weight (x : L) : x ∈ AddSubgroup.closure {x : L | ∃ χ : X, ∀ l : X →+ k,
    (hP.field (torusLie φ l)).toOperator • x = algebraMap k (differentialOperators k R) (l χ) • x}
  /-- Long products of the simple root vectors kill every element. -/
  nilpotent (x : L) : ∃ N : ℕ, ∀ w : List b.support, N ≤ w.length →
    (w.map fun i => (hP.field (F.e i)).toOperator).prod • x = 0

end HopfAlgebra.TriangularFrame

end
