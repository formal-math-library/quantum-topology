import Canon.Lemmas.MatrixFactorization.Degree
import Canon.Lemmas.MatrixFactorization.OfMatrixSummands
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Rank-one factorizations with a constant entry

A graded factorization of rank one whose first map is a nonzero rational number is
contractible: the homotopy divides the basis element of parity `1` by that number.  So every
additive functor that identifies homotopic homomorphisms takes it to a zero object.

* `MatrixFactorization.GradedFactorization.homotopic_id_zero_rankOne`: contractibility.
* `MatrixFactorization.GradedFactorization.isZero_map_rankOne`: the image is a zero object.
-/

open CategoryTheory

namespace MatrixFactorization

namespace GradedFactorization

variable {κ : Type} {n : ℕ} {w : MvPolynomial κ ℚ}

/-- A nonzero constant is homogeneous of degree `0` only. -/
theorem eq_zero_of_hasDegree_C {u : ℚ} (hu : u ≠ 0) {k : ℤ}
    (h : HasDegree (MvPolynomial.C u : MvPolynomial κ ℚ) k) : k = 0 := by
  have h0 := @h 0 (by rwa [MvPolynomial.coeff_zero_C])
  rw [← h0]
  exact map_zero _

/-- A rank-one factorization whose first map is a nonzero constant is contractible. -/
theorem homotopic_id_zero_rankOne (x₀ x₁ : ℤ) (a b : MvPolynomial κ ℚ)
    (ha : HasDegree a (x₀ + (n + 1) - x₁)) (hb : HasDegree b (x₁ + (n + 1) - x₀))
    (hab : a * b = w) (u : ℚ) (hu : u ≠ 0) (e : a = MvPolynomial.C u) :
    Homotopic (𝟙 (rankOne x₀ x₁ a b ha hb hab)) 0 := by
  subst e
  have hk : x₀ + (n + 1) - x₁ = 0 := eq_zero_of_hasDegree_C hu ha
  have hgr : IsGradedMap (Pi.basisFun (MvPolynomial κ ℚ) (Unit ⊕ Unit))
      (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.elim (fun _ => x₀) (fun _ => x₁))
      (Pi.basisFun (MvPolynomial κ ℚ) (Unit ⊕ Unit)) (Sum.elim (fun _ => 0) (fun _ => 1))
      (Sum.elim (fun _ => x₀) (fun _ => x₁))
      (Matrix.toLin' (Matrix.fromBlocks 0 (scalarUnit (MvPolynomial.C u⁻¹)) 0 0)) 1
      (-(n + 1)) := by
    rw [isGradedMap_matrix_iff]
    rintro (g | g) (h | h)
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
    · exact ⟨fun hne => absurd (show (0 : ZMod 2) = 1 + 1 by decide) hne,
        (HasDegree.C u⁻¹).congr (by
          change (0 : ℤ) = x₁ + -(n + 1) - x₀
          linarith)⟩
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
  have hu' : (MvPolynomial.C u⁻¹ : MvPolynomial κ ℚ) * MvPolynomial.C u = 1 := by
    rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hu, MvPolynomial.C_1]
  have hu'' : (MvPolynomial.C u : MvPolynomial κ ℚ) * MvPolynomial.C u⁻¹ = 1 := by
    rw [mul_comm, hu']
  have hid : (LinearMap.id : (Unit ⊕ Unit → MvPolynomial κ ℚ) →ₗ[MvPolynomial κ ℚ]
        (Unit ⊕ Unit → MvPolynomial κ ℚ)) - 0
      = Matrix.toLin' (Matrix.fromBlocks 0 (scalarUnit (MvPolynomial.C u⁻¹)) 0 0) ∘ₗ
          Matrix.toLin' (Matrix.fromBlocks 0 (scalarUnit b) (scalarUnit (MvPolynomial.C u)) 0)
        + Matrix.toLin' (Matrix.fromBlocks 0 (scalarUnit b) (scalarUnit (MvPolynomial.C u)) 0) ∘ₗ
          Matrix.toLin' (Matrix.fromBlocks 0 (scalarUnit (MvPolynomial.C u⁻¹)) 0 0) := by
    rw [sub_zero, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_add,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, scalarUnit_mul, hu', hu'',
      scalarUnit_one, Matrix.fromBlocks_one, Matrix.toLin'_one]
  exact ⟨_, hgr, hid⟩

universe u v

/-- A rank-one factorization whose first map is a nonzero constant is contractible, so every
additive functor that identifies homotopic homomorphisms takes it to a zero object. -/
theorem isZero_map_rankOne {C : Type u} [Category.{v} C] [Preadditive C]
    (Φ : GradedFactorization κ n w ⥤ C) [Φ.Additive]
    (hΦ : ∀ {M N : GradedFactorization κ n w} (f g : M ⟶ N), Homotopic f g → Φ.map f = Φ.map g)
    (x₀ x₁ : ℤ) (a b : MvPolynomial κ ℚ) (ha : HasDegree a (x₀ + (n + 1) - x₁))
    (hb : HasDegree b (x₁ + (n + 1) - x₀)) (hab : a * b = w) (u : ℚ) (hu : u ≠ 0)
    (e : a = MvPolynomial.C u) :
    Limits.IsZero (Φ.obj (rankOne x₀ x₁ a b ha hb hab)) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← Φ.map_id,
    hΦ _ _ (homotopic_id_zero_rankOne x₀ x₁ a b ha hb hab u hu e), Φ.map_zero]

end GradedFactorization

end MatrixFactorization
