import Canon.Bridge.Proofs.StateSum.Category
import Canon.Other.Proofs.QuantumInvariant.StateSum.BarrettWestbury
import Canon.Published3.StateSum.TetrahedronForm

/-!
# The functional of a labelled tetrahedron

The proofs on the state sum of Barrett and Westbury define for themselves the functionals of a
positively and of a negatively oriented labelled tetrahedron and their value on a state of an
oriented manifold.  They are the official functionals `Published3.posTetrahedronForm` and
`Published3.negTetrahedronForm`.

The pivotal structures of the two sides are over the same right duals and have the same
isomorphisms `X ≅ Xᘁᘁ` (hypothesis `hp`).

## Main results

* `Published3.Links.TetrahedronForm.tetrahedronPos_eq`
* `Published3.Links.TetrahedronForm.tetrahedronNeg_eq`
* `Published3.Links.TetrahedronForm.tetrahedronValue_eq`
-/

universe w v u t

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Published3.Links.TetrahedronForm

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [Canon.PivotalCategory C]
  [Canon.IsFiniteSemisimpleSpherical k C]
  (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X)

include hp

/-- The functional of the positively oriented tetrahedron of the proofs is the official one. -/
theorem tetrahedronPos_eq {a b c d e f : C} (α : d ⊗ c ⟶ e) (β : f ⟶ d ⊗ b) (γ : e ⊗ a ⟶ f)
    (δ : b ⟶ c ⊗ a) :
    Canon.StateSum.tetrahedronPos k β δ α γ =
      posTetrahedronForm k a b c d e f ((α ⊗ₜ[k] β) ⊗ₜ[k] (γ ⊗ₜ[k] δ)) :=
  StateSum.endScalar_catTrace_eq_sphericalTrace hp _

/-- The functional of the negatively oriented tetrahedron of the proofs is the official one. -/
theorem tetrahedronNeg_eq {a b c d e f : C} (α : e ⟶ d ⊗ c) (β : d ⊗ b ⟶ f) (γ : f ⟶ e ⊗ a)
    (δ : c ⊗ a ⟶ b) :
    Canon.StateSum.tetrahedronNeg k α γ β δ =
      negTetrahedronForm k a b c d e f ((α ⊗ₜ[k] β) ⊗ₜ[k] (γ ⊗ₜ[k] δ)) :=
  StateSum.endScalar_catTrace_eq_sphericalTrace hp _

/-- The value of a tetrahedron of an oriented singular manifold on a choice `x` of states and `y` of
dual states of the triangles is the value of an official functional: of the positively oriented
tetrahedron if the sign of the tetrahedron is `1`, and of the negatively oriented one otherwise. -/
theorem tetrahedronValue_eq {V : Type t} [DecidableEq V] [Fintype V]
    (M : Canon.OrientedSingularManifold V) (l : M.Simplex 1 → C)
    (x : ∀ s, Canon.StateSum.faceSpace M l s) (y : ∀ s, Canon.StateSum.dualFaceSpace M l s)
    (τ : M.Simplex 3) :
    Canon.StateSum.tetrahedronValue k M l x y τ =
      if M.sign τ = 1 then
        posTetrahedronForm k (l (τ.edge 0 1 (by decide))) (l (τ.edge 0 2 (by decide)))
          (l (τ.edge 1 2 (by decide))) (l (τ.edge 2 3 (by decide))) (l (τ.edge 1 3 (by decide)))
          (l (τ.edge 0 3 (by decide)))
          ((y (τ.face 0) ⊗ₜ[k] x (τ.face 1)) ⊗ₜ[k] (y (τ.face 2) ⊗ₜ[k] x (τ.face 3)))
      else
        negTetrahedronForm k (l (τ.edge 0 1 (by decide))) (l (τ.edge 0 2 (by decide)))
          (l (τ.edge 1 2 (by decide))) (l (τ.edge 2 3 (by decide))) (l (τ.edge 1 3 (by decide)))
          (l (τ.edge 0 3 (by decide)))
          ((x (τ.face 0) ⊗ₜ[k] y (τ.face 1)) ⊗ₜ[k] (x (τ.face 2) ⊗ₜ[k] y (τ.face 3))) := by
  unfold Canon.StateSum.tetrahedronValue
  split_ifs
  · exact tetrahedronPos_eq hp _ _ _ _
  · exact tetrahedronNeg_eq hp _ _ _ _

end Published3.Links.TetrahedronForm
