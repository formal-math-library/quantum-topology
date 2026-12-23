/-
The product of two quantum matrices in one algebra whose entries commute with each other.
-/
import Canon.Lemmas.QuantumMatrix.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Products of quantum matrices with commuting entries

If `X` and `Y` are quantum matrices over one algebra and every entry of `X` commutes with every
entry of `Y`, their product is a quantum matrix.  Rectangular matrices are square ones padded by
zeros.  A matrix supported on a staircase `(k, k)`, `(k + 1, k)` is a quantum matrix as soon as
its neighbouring entries `q`-commute and the others commute.
-/

open scoped TensorProduct

namespace QuantumGroup

variable {R : Type*} [CommRing R] {n : ℕ} {B : Type*} [Ring B] [Algebra R B] {q : Rˣ}

/-- The product of two quantum matrices whose entries commute with each other is a quantum
matrix. -/
theorem IsQMatrix.mul_of_commute {X Y : Fin n → Fin n → B} (hX : IsQMatrix q X)
    (hY : IsQMatrix q Y) (h : ∀ i j k l, Commute (X i j) (Y k l)) :
    IsQMatrix q fun i j => ∑ k, X i k * Y k j := by
  let SX := Algebra.adjoin R (Set.range fun p : Fin n × Fin n => X p.1 p.2)
  let SY := Algebra.adjoin R (Set.range fun p : Fin n × Fin n => Y p.1 p.2)
  have h1 : ∀ p : Fin n × Fin n, X p.1 p.2 ∈ Subalgebra.centralizer R (SY : Set B) := by
    intro p
    rw [Subalgebra.mem_centralizer_iff]
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨p', rfl⟩ := hy
      exact (h p.1 p.2 p'.1 p'.2).symm.eq
    | algebraMap r => exact Algebra.commutes r _
    | add y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
    | mul y z _ _ hy hz =>
      rw [mul_assoc, hz, ← mul_assoc, hy, mul_assoc]
  have hle : SX ≤ Subalgebra.centralizer R (SY : Set B) :=
    Algebra.adjoin_le (by rintro _ ⟨p, rfl⟩; exact h1 p)
  let f : SX ⊗[R] SY →ₐ[R] B := Algebra.TensorProduct.lift SX.val SY.val fun x y =>
    ((Subalgebra.mem_centralizer_iff R).1 (hle x.2) y.1 y.2).symm
  let X' : Fin n → Fin n → SX := fun i j => ⟨X i j, Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩
  let Y' : Fin n → Fin n → SY := fun i j => ⟨Y i j, Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩
  have hX' : IsQMatrix q X' :=
    ⟨fun i k l hkl => Subtype.ext (hX.row i hkl), fun i j k hij => Subtype.ext (hX.col hij k),
      fun i j k l hij hkl => Subtype.ext (hX.anti hij hkl),
      fun i j k l hij hkl => Subtype.ext (hX.diag hij hkl)⟩
  have hY' : IsQMatrix q Y' :=
    ⟨fun i k l hkl => Subtype.ext (hY.row i hkl), fun i j k hij => Subtype.ext (hY.col hij k),
      fun i j k l hij hkl => Subtype.ext (hY.anti hij hkl),
      fun i j k l hij hkl => Subtype.ext (hY.diag hij hkl)⟩
  have hf : ∀ (a : SX) (b : SY), f (a ⊗ₜ[R] b) = (a : B) * b := fun a b => by
    exact Algebra.TensorProduct.lift_tmul SX.val SY.val _ a b
  have := (hX'.tmul hY').map f
  simp only [map_sum, hf] at this
  exact this

/-- A staircase matrix is a quantum matrix as soon as the two entries of each row and of each
column `q`-commute and the entries of different rows and columns commute. -/
theorem isQMatrix_of_staircase {X : Fin n → Fin n → B}
    (hsupp : ∀ i k : Fin n, (i : ℕ) ≠ k → (i : ℕ) ≠ k + 1 → X i k = 0)
    (hrow : ∀ i k : Fin n, (i : ℕ) = k + 1 → X i i * X i k = (q : R) • (X i k * X i i))
    (hcol : ∀ i k : Fin n, (i : ℕ) = k + 1 → X i k * X k k = (q : R) • (X k k * X i k))
    (hcomm : ∀ i j k l : Fin n, i < j → k < l → Commute (X i k) (X j l)) : IsQMatrix q X := by
  refine ⟨fun i k l hkl => ?_, fun i j k hij => ?_, fun i j k l hij hkl => ?_,
    fun i j k l hij hkl => ?_⟩
  · by_cases hc : (i : ℕ) = l ∧ (i : ℕ) = k + 1
    · obtain rfl : i = l := Fin.ext hc.1
      exact hrow i k hc.2
    · have hkl' : (k : ℕ) < l := hkl
      have h0 : X i k = 0 ∨ X i l = 0 := by
        by_cases hk : (i : ℕ) = k ∨ (i : ℕ) = k + 1
        · exact Or.inr (hsupp i l (by omega) (by omega))
        · exact Or.inl (hsupp i k (by omega) (by omega))
      rcases h0 with h0 | h0 <;> simp [h0]
  · by_cases hc : (i : ℕ) = k ∧ (j : ℕ) = k + 1
    · obtain rfl : i = k := Fin.ext hc.1
      exact hcol j i hc.2
    · have hij' : (i : ℕ) < j := hij
      have h0 : X i k = 0 ∨ X j k = 0 := by
        by_cases hk : (i : ℕ) = k ∨ (i : ℕ) = k + 1
        · exact Or.inr (hsupp j k (by omega) (by omega))
        · exact Or.inl (hsupp i k (by omega) (by omega))
      rcases h0 with h0 | h0 <;> simp [h0]
  · have hij' : (i : ℕ) < j := hij
    have hkl' : (k : ℕ) < l := hkl
    by_cases hil : (i : ℕ) = l ∨ (i : ℕ) = l + 1
    · simp [hsupp j k (by omega) (by omega)]
    · simp [hsupp i l (by omega) (by omega)]
  · have hij' : (i : ℕ) < j := hij
    have hkl' : (k : ℕ) < l := hkl
    have h0 : X i l * X j k = 0 := by
      by_cases hil : (i : ℕ) = l ∨ (i : ℕ) = l + 1
      · simp [hsupp j k (by omega) (by omega)]
      · simp [hsupp i l (by omega) (by omega)]
    rw [h0, smul_zero, add_zero, (hcomm i j k l hij hkl).eq]

end QuantumGroup
