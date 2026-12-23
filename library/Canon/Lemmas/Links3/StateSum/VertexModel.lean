/-
Computing the state sum of a vertex model with numbered edges.
-/
import Canon.Published3.StateSum.VertexModel
import Mathlib.Algebra.BigOperators.Fin

/-!
# Computing the state sum of a vertex model

* `Published3.VertexModel.stateSum_numbering`: the state sum as a sum over the labels of numbered
  edges.
* `Published3.VertexModel.sum_two`, `Published3.VertexModel.sum_four`: sums over pairs and over
  quadruples.
-/

open Diagram

namespace Published3.VertexModel

/-- The state sum of a vertex model, computed by numbering the edges of the diagram: `E j` is the
edge number `j`, and `r d` is the number of the edge that ends at the dart `d`. -/
theorem stateSum_numbering {R : Type*} [CommSemiring R] (D : PD) {S : Type*} [Fintype S] {m : ℕ}
    {E : Fin m → D.Edge} (hE : Function.Bijective E) {r : D.Dart → Fin m}
    (hr : ∀ d, E (r d) = D.edgeOf d) (W : D.Crossing → (ZMod 4 → S) → R) (w : D.Edge → S → R) :
    vertexStateSum D (S := fun _ => S) W w =
      ∑ g : Fin m → S, (∏ c, W c fun i => g (r (c, i))) * ∏ j, w (E j) (g j) := by
  refine Fintype.sum_equiv ((Equiv.ofBijective E hE).symm.arrowCongr (Equiv.refl S)) _ _ fun ℓ => ?_
  have h : ∀ j, (Equiv.ofBijective E hE).symm.arrowCongr (Equiv.refl S) ℓ j = ℓ (E j) := fun j => rfl
  simp only [vertexStateWeight, h, hr]
  rw [← (Equiv.ofBijective E hE).prod_comp fun e => w e (ℓ e)]
  rfl

/-- A sum over pairs. -/
theorem sum_two {S M : Type*} [Fintype S] [AddCommMonoid M] (f : (Fin 2 → S) → M) :
    ∑ g, f g = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv S).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over quadruples. -/
theorem sum_four {S M : Type*} [Fintype S] [AddCommMonoid M] (f : (Fin 4 → S) → M) :
    ∑ g, f g = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ => sum_two _

end Published3.VertexModel
