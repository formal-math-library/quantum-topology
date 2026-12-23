import Canon.ClassicalLanglands.DModule.TopForm

/-!
# The invariant frame of the vector fields of a group scheme

A group scheme over a field, locally of finite type, has global vector fields `P₁, …, Pₙ` whose
restrictions to every open `U` are a basis of the vector fields on `U` over the functions. For a
commutative group they commute. So de Rham complexes on it are iterated cones of `n` commuting
operators.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TrivSqZeroExt
  TensorProduct

open scoped MonObj

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] {G : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- The evaluation of a vector field on an affine open as a derivation. -/
def vectorFieldDerivation {U : G.left.Opens} (P : vectorFields G U) :
    Derivation k Γ(G.left, U) Γ(G.left, U) :=
  Derivation.mk' (P.1.1 ⟨U, le_rfl⟩) fun a b => by
    rw [vectorFields_leibniz P ⟨U, le_rfl⟩ a b]
    rfl

end SatakePackage.ClassicalLanglands

end
