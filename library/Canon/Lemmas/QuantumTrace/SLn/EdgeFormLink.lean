/-
For `n = 2` the form of the `n`-triangulation is the Chekhov–Fock form of the triangulation.
-/
import Canon.QuantumTrace.SLn.NTriangulation
import Canon.Surface.IdealTriangulation.EdgeForm

/-!
# The `2`-triangulation and the edges

The small vertices of the `2`-triangulation are the midpoints of the sides.  Read on the edges,
its form is twice `Surface.edgeForm`.

## Main results

* `Surface.IdealTriangulation.nForm_two_eq_edgeForm`: the two forms agree up to the factor `2`.
-/

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]
  (lam : IdealTriangulation S F E)

/-- Twice the Chekhov–Fock form is the form of the `2`-triangulation: the functions `a'`, `b'` on
the edges are to take at each side the values of `a`, `b` at its midpoint, the small vertex `v`
with `v (k + 2) = 0` for the side `k`. -/
theorem nForm_two_eq_edgeForm (a b : lam.smallVertices 2 → ℤ) (a' b' : E → ℤ)
    (ha : ∀ f k v, (v.1 (k + 2) : ℕ) = 0 → a (lam.smallVertex f v) = a' (lam.side f k))
    (hb : ∀ f k v, (v.1 (k + 2) : ℕ) = 0 → b (lam.smallVertex f v) = b' (lam.side f k)) :
    lam.nForm 2 a b = 2 * edgeForm lam.side a' b' := by
  simp only [nForm, edgeForm, AddMonoidHom.mk'_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hU : (Finset.univ : Finset (SmallVertex 2)) =
      {⟨![1, 1, 0], by decide⟩, ⟨![0, 1, 1], by decide⟩, ⟨![1, 0, 1], by decide⟩} := by
    decide
  have h3 : ∀ g : SmallVertex 2 → ℤ, ∑ v, g v = g ⟨![1, 1, 0], by decide⟩ +
      g ⟨![0, 1, 1], by decide⟩ + g ⟨![1, 0, 1], by decide⟩ := fun g => by
    rw [hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    exact (add_assoc _ _ _).symm
  simp only [h3, Fin.sum_univ_three]
  rw [ha f 0 ⟨![1, 1, 0], by decide⟩ rfl, hb f 0 ⟨![1, 1, 0], by decide⟩ rfl,
    ha f 1 ⟨![0, 1, 1], by decide⟩ rfl, hb f 1 ⟨![0, 1, 1], by decide⟩ rfl,
    ha f 2 ⟨![1, 0, 1], by decide⟩ rfl, hb f 2 ⟨![1, 0, 1], by decide⟩ rfl]
  simp [triangleQuiver, SmallVertex.IsArrow, SmallVertex.weight, Fin.sum_univ_three]
  ring

end Surface.IdealTriangulation

end
