import Canon.Surface.IdealTriangulation.EdgeForm
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Lemmas on the edge form of a side labelling

Basic properties of `Surface.edgeForm`: its formula, antisymmetry, its values on basis weights,
invariance under relabelling of the faces, and additivity over a decomposition of the set of
faces (the property behind the gluing of Chekhov–Fock algebras).
-/

namespace Surface

variable {F E : Type*} [Fintype F]

/-- The value of the edge form on two weights: the sum over the corners of all triangles. -/
theorem edgeForm_apply (side : F → Fin 3 → E) (a b : E → ℤ) :
    edgeForm side a b = ∑ f, ∑ k : Fin 3,
      (a (side f (k + 1)) * b (side f k) - a (side f k) * b (side f (k + 1))) :=
  rfl

/-- The edge form is antisymmetric. -/
theorem edgeForm_antisymm (side : F → Fin 3 → E) (a b : E → ℤ) :
    edgeForm side a b = -edgeForm side b a := by
  simp only [edgeForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The edge form vanishes on the diagonal. -/
theorem edgeForm_self (side : F → Fin 3 → E) (a : E → ℤ) : edgeForm side a a = 0 := by
  have h := edgeForm_antisymm side a a
  omega

/-- Pulling weights back along a map of edges: the edge form of `ψ ∘ side` at `a`, `b` is the
edge form of `side` at `a ∘ ψ`, `b ∘ ψ`. -/
theorem edgeForm_comp {E' : Type*} (side : F → Fin 3 → E) (ψ : E → E') (a b : E' → ℤ) :
    edgeForm (fun f k => ψ (side f k)) a b = edgeForm side (a ∘ ψ) (b ∘ ψ) :=
  rfl

/-- The edge form does not change when the faces are relabelled by a bijection. -/
theorem edgeForm_equiv {F' : Type*} [Fintype F'] (side : F → Fin 3 → E) (φ : F' ≃ F)
    (a b : E → ℤ) : edgeForm (fun f k => side (φ f) k) a b = edgeForm side a b := by
  simp only [edgeForm_apply]
  exact Equiv.sum_comp φ fun f => ∑ k : Fin 3,
    (a (side f (k + 1)) * b (side f k) - a (side f k) * b (side f (k + 1)))

/-- The edge form of a labelling of a disjoint union of two families of triangles is the sum of
the edge forms of the two families. -/
theorem edgeForm_sum {F₁ F₂ : Type*} [Fintype F₁] [Fintype F₂] (side : F₁ ⊕ F₂ → Fin 3 → E)
    (a b : E → ℤ) :
    edgeForm side a b =
      edgeForm (fun f k => side (Sum.inl f) k) a b +
        edgeForm (fun f k => side (Sum.inr f) k) a b := by
  simp only [edgeForm_apply, Fintype.sum_sum_type]

/-- The edge form does not change when the sides of every face are renumbered by a rotation:
`side f k` is replaced by `side f (k + c f)`. -/
theorem edgeForm_rotate (side : F → Fin 3 → E) (c : F → Fin 3) (a b : E → ℤ) :
    edgeForm (fun f k => side f (k + c f)) a b = edgeForm side a b := by
  simp only [edgeForm_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h : ∀ k : Fin 3, k + 1 + c f = k + c f + 1 := fun k => add_right_comm k 1 (c f)
  simp only [h]
  exact Fintype.sum_equiv (Equiv.addRight (c f)) _
    (fun k => a (side f (k + 1)) * b (side f k) - a (side f k) * b (side f (k + 1)))
    (fun k => rfl)

end Surface
