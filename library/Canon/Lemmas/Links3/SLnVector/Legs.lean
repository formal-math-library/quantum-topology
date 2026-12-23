/-
Operators on two neighbouring factors of three.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.RMatrix

/-!
# Operators on two neighbouring factors of three

An invertible matrix on `V ⊗ V`, for `V = R^n`, acts on the first two and on the last two factors
of `V ⊗ V ⊗ V`.

* `Published3.SLnVector.onFirst`, `Published3.SLnVector.onLast`: the two actions, as homomorphisms
  of groups.
* `Published3.SLnVector.leg12_mul_leg23_mul_leg12_apply`,
  `Published3.SLnVector.leg23_mul_leg12_mul_leg23_apply`: the entries of the products in the
  Yang–Baxter equation.
-/

open Matrix

namespace Published3.SLnVector

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The entries of a product of operators on the first two, the last two and the first two of three
factors. -/
theorem leg12_mul_leg23_mul_leg12_apply (A B C : Matrix (Fin n × Fin n) (Fin n × Fin n) R)
    (i j k i' j' k' : Fin n) :
    (QuantumGroup.leg12 A * QuantumGroup.leg23 B * QuantumGroup.leg12 C) (i', j', k') (i, j, k) =
      ∑ s, ∑ t, ∑ u, A (i', j') (s, u) * B (u, k') (t, k) * C (s, t) (i, j) := by
  simp only [mul_apply, QuantumGroup.leg12, QuantumGroup.leg23, of_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- The entries of a product of operators on the last two, the first two and the last two of three
factors. -/
theorem leg23_mul_leg12_mul_leg23_apply (A B C : Matrix (Fin n × Fin n) (Fin n × Fin n) R)
    (i j k i' j' k' : Fin n) :
    (QuantumGroup.leg23 A * QuantumGroup.leg12 B * QuantumGroup.leg23 C) (i', j', k') (i, j, k) =
      ∑ s, ∑ t, ∑ u, A (j', k') (u, t) * B (i', u) (i, s) * C (s, t) (j, k) := by
  simp only [mul_apply, QuantumGroup.leg12, QuantumGroup.leg23, of_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- Operators on the first two of three factors, as units. -/
def onFirst (n : ℕ) : (Matrix (Fin n × Fin n) (Fin n × Fin n) R)ˣ →*
    (Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) R)ˣ :=
  Units.map
    { toFun := QuantumGroup.leg12
      map_one' := by
        ext ⟨i, j, k⟩ ⟨i', j', k'⟩
        simp only [QuantumGroup.leg12, of_apply, one_apply, Prod.mk.injEq]
        grind
      map_mul' := fun A B => by
        ext ⟨i, j, k⟩ ⟨i', j', k'⟩
        simp [QuantumGroup.leg12, mul_apply, Fintype.sum_prod_type, Finset.sum_ite_irrel] }

/-- Operators on the last two of three factors, as units. -/
def onLast (n : ℕ) : (Matrix (Fin n × Fin n) (Fin n × Fin n) R)ˣ →*
    (Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) R)ˣ :=
  Units.map
    { toFun := QuantumGroup.leg23
      map_one' := by
        ext ⟨i, j, k⟩ ⟨i', j', k'⟩
        simp only [QuantumGroup.leg23, of_apply, one_apply, Prod.mk.injEq]
        grind
      map_mul' := fun A B => by
        ext ⟨i, j, k⟩ ⟨i', j', k'⟩
        simp [QuantumGroup.leg23, mul_apply, Fintype.sum_prod_type, Finset.sum_ite_irrel] }

theorem onFirst_val (A : (Matrix (Fin n × Fin n) (Fin n × Fin n) R)ˣ) :
    (onFirst n A).val = QuantumGroup.leg12 A.val := rfl

theorem onLast_val (A : (Matrix (Fin n × Fin n) (Fin n × Fin n) R)ˣ) :
    (onLast n A).val = QuantumGroup.leg23 A.val := rfl

end Published3.SLnVector
