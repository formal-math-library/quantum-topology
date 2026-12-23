/-
The triangle trace of a monomial in the corner arcs.
-/
import Canon.Lemmas.QuantumTrace.TrianglePresentation

/-!
# The triangle trace of a monomial in the corner arcs

The triangle trace `Skein.TriangleAlgebra.cornerHom` sends a product of corner arcs to a scalar
multiple of one Weyl ordered monomial: its exponent on each side of the triangle is the sum of
the states that the arcs of the product carry on that side.  This is the homogeneity of the
quantum trace of a triangle for the sums of the states (Bonahon–Wong, Lemma 25, for one
triangle; Lê, *Triangular decomposition of skein algebras*, Section 5.3).

## Main definitions

* `Skein.TriangleAlgebra.wordWeight u`: the sums of the states of a word on the three sides.

## Main results

* `Skein.TriangleAlgebra.exists_cornerHom_op_wordProd`: the triangle trace of the monomial of
  a word `u` is a scalar multiple of the Weyl ordered monomial of the weight `wordWeight u`.
-/

open MulOpposite

noncomputable section

namespace Skein

namespace TriangleAlgebra

/-- The sums of the states of a word in the corner arcs on the three sides of the triangle: the
arc `α_k(ε, ε')` carries the state `ε` on the side `k + 1` and the state `ε'` on the side `k`. -/
def wordWeight (u : List TriangleGen) : Fin 3 → ℤ :=
  (u.map fun g => (Pi.single (g.1 + 1) (g.2.1 : ℤ) + Pi.single g.1 (g.2.2 : ℤ) : Fin 3 → ℤ)).sum

@[simp]
theorem wordWeight_nil : wordWeight [] = 0 := rfl

@[simp]
theorem wordWeight_cons (g : TriangleGen) (u : List TriangleGen) :
    wordWeight (g :: u) =
      Pi.single (g.1 + 1) (g.2.1 : ℤ) + Pi.single g.1 (g.2.2 : ℤ) + wordWeight u := by
  simp [wordWeight]

@[simp]
theorem wordWeight_append (u v : List TriangleGen) :
    wordWeight (u ++ v) = wordWeight u + wordWeight v := by
  simp [wordWeight]

variable {R : Type*} [CommRing R] {F E : Type*} [Fintype F] [Subsingleton F] (w : Rˣ)
  (side : F → Fin 3 → E) (f : F) (hf : Function.Injective (side f))

/-- **The triangle trace of a monomial in the corner arcs is homogeneous**: it is a scalar
multiple of the Weyl ordered monomial whose exponent on every side is the sum of the states of
the arcs on that side. -/
theorem exists_cornerHom_op_wordProd (u : List TriangleGen) :
    ∃ c : R, (cornerHom w side f hf (op (wordProd R w⁻¹ u)) : ChekhovFock R w side) =
      c • ChekhovFock.monomial w side (IsQuantumTrace.faceWeight side f (wordWeight u)) := by
  induction u with
  | nil =>
    refine ⟨1, ?_⟩
    rw [wordProd_nil, op_one, map_one, wordWeight_nil, IsQuantumTrace.monomial_faceWeight_zero,
      one_smul]
    rfl
  | cons g u ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨k, ε, ε'⟩ := g
    rw [wordProd_cons, op_mul, map_mul, Subalgebra.coe_mul, hc, cornerHom_op_gen,
      IsQuantumTrace.cornerValue]
    split_ifs with h
    · exact ⟨0, by rw [mul_zero, zero_smul]⟩
    · refine ⟨c * IsQuantumTrace.unitPow w (IsQuantumTrace.triangleForm (wordWeight u)
        (Pi.single (k + 1) (ε : ℤ) + Pi.single k (ε' : ℤ))), ?_⟩
      rw [wordWeight_cons, ← IsQuantumTrace.faceWeight_single side f (k + 1),
        ← IsQuantumTrace.faceWeight_single side f k, ← map_add, smul_mul_assoc,
        IsQuantumTrace.monomial_faceWeight_mul side f w hf, smul_smul, add_comm (wordWeight u)]

end TriangleAlgebra

end Skein
