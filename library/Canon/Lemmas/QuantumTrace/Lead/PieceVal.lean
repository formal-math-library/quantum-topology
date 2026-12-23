/-
The triangle trace of a product of corner generators without the states `(-, +)`.
-/
import Canon.Lemmas.QuantumTrace.FaceTrace
import Canon.Lemmas.QuantumTrace.TriangleDegree

/-!
# The triangle trace of a product of corner generators without the states `(-, +)`

The triangle trace of Lê's presented algebra of the triangle sends a generator to its corner
value, a Weyl ordered monomial unless the states are `(-, +)`, and it reverses products.  Hence
it sends a product of generators none of which has the states `(-, +)` to a unit multiple of a
monomial.

## Main results

* `Skein.TriangleAlgebra.exists_unit_cornerHom_op_wordProd`: the triangle trace of a word in
  the generators without the states `(-, +)` is a unit multiple of the monomial of its weight.
-/

open MulOpposite

namespace Skein

namespace TriangleAlgebra

variable {R : Type*} [CommRing R] {F E : Type*} [Fintype F] [Subsingleton F] (w : Rˣ)
  (side : F → Fin 3 → E) (f : F) (hf : Function.Injective (side f))

/-- **The triangle trace of a monomial in corner arcs without the states `(-, +)` is a unit
multiple of a monomial**: of the Weyl ordered monomial whose exponent on every side is the sum
of the states of the arcs on that side. -/
theorem exists_unit_cornerHom_op_wordProd {u : List TriangleGen}
    (h : ∀ g ∈ u, ¬(g.2.1 = -1 ∧ g.2.2 = 1)) :
    ∃ c : Rˣ, (cornerHom w side f hf (op (wordProd R w⁻¹ u)) : ChekhovFock R w side) =
      (c : R) • ChekhovFock.monomial w side (IsQuantumTrace.faceWeight side f (wordWeight u)) := by
  induction u with
  | nil =>
    refine ⟨1, ?_⟩
    rw [wordProd_nil, op_one, map_one, wordWeight_nil, IsQuantumTrace.monomial_faceWeight_zero,
      Units.val_one, one_smul]
    rfl
  | cons g u ih =>
    obtain ⟨c, hc⟩ := ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    obtain ⟨k, ε, ε'⟩ := g
    have hg : ¬(ε = -1 ∧ ε' = 1) := h (k, ε, ε') List.mem_cons_self
    refine ⟨c * w ^ IsQuantumTrace.triangleForm (wordWeight u)
      (Pi.single (k + 1) (ε : ℤ) + Pi.single k (ε' : ℤ)), ?_⟩
    rw [wordProd_cons, op_mul, map_mul, Subalgebra.coe_mul, hc, cornerHom_op_gen,
      IsQuantumTrace.cornerValue, if_neg hg, wordWeight_cons,
      ← IsQuantumTrace.faceWeight_single side f (k + 1),
      ← IsQuantumTrace.faceWeight_single side f k, ← map_add, smul_mul_assoc,
      IsQuantumTrace.monomial_faceWeight_mul side f w hf, smul_smul, add_comm (wordWeight u),
      Units.val_mul, IsQuantumTrace.unitPow]

end TriangleAlgebra

end Skein
