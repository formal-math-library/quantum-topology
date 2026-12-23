import Canon.Lemmas.SLnSkein.VectorBraiding
import Canon.Published3.SLnSkein.VectorModel

/-!
# The braiding of the vector representation of quantum `sl_n`

The proofs list the ends of a crossing from the top to the bottom and the official matrices from the
bottom to the top.  So the crossings, the cups and the braidings agree when the two ends on each
side are exchanged.

## Main results

* `crossing_hom_apply`, `crossing_inv_apply`: the crossings and their inverses.
* `cupMat_apply`: the cups.
* `vectorBraiding_b`, `vectorBraiding_t`: the crossings and the twists of the braidings.
-/

open CategoryTheory MonoidalCategory SLnSkein

namespace Published3.Links.SLnVector

universe u

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ)

/-- **The crossings** agree. -/
theorem crossing_hom_apply (x y : Bool) (p q : Fin n × Fin n) :
    (SLnSkein.crossing v x y : strandObj R n ⊗ strandObj R n ≅ _).hom p q =
      (Published3.SLnVector.crossing v n x y).val p.swap q.swap := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  change crossWeight v x y a b c d = Published3.SLnVector.crossingMatrix v n x y (b, a) (d, c)
  by_cases h : x = y
  · rw [crossWeight, if_pos h, Published3.SLnVector.crossingMatrix, if_pos h, rPos, posSwap,
      posStay]
    simp only [Matrix.smul_apply, Matrix.submatrix_apply, QuantumGroup.glRMatrix, Matrix.of_apply,
      Prod.swap_prod_mk, id, Prod.mk.injEq, smul_eq_mul, qParam, inv_pow]
    have h1 : (d = a ∧ c = b) ↔ (c = b ∧ d = a) := and_comm
    have h2 : (d < a ∧ b = d ∧ c = a) ↔ ((c = a ∧ d = b) ∧ b < a) := by
      constructor
      · rintro ⟨h, rfl, rfl⟩
        exact ⟨⟨rfl, rfl⟩, h⟩
      · rintro ⟨⟨rfl, rfl⟩, h⟩
        exact ⟨h, rfl, rfl⟩
    simp only [h1, h2, ite_and, mul_add, mul_ite, mul_zero, mul_one]
  · rw [crossWeight, if_neg h, Published3.SLnVector.crossingMatrix, if_neg h, mixNeg_apply]
    simp only [Matrix.smul_apply, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq, smul_eq_mul,
      qParam]
    have h1 : (a = d ∧ b = c) ↔ (b = c ∧ a = d) := and_comm
    have h2 : (d < a ∧ d = c.rev ∧ a = b.rev) ↔ (d = c.rev ∧ a = b.rev ∧ b < c) := by
      constructor
      · rintro ⟨h, rfl, rfl⟩
        exact ⟨rfl, rfl, Fin.rev_lt_rev.1 h⟩
      · rintro ⟨rfl, rfl, h⟩
        exact ⟨Fin.rev_lt_rev.2 h, rfl, rfl⟩
    simp only [h1, h2, mul_ite, mul_zero]

/-- **The inverse crossings** agree. -/
theorem crossing_inv_apply (x y : Bool) (p q : Fin n × Fin n) :
    (SLnSkein.crossing v x y : strandObj R n ⊗ strandObj R n ≅ _).inv p q =
      (Published3.SLnVector.crossing v n x y)⁻¹.val p.swap q.swap := by
  let M := Published3.SLnVector.crossing v n x y
  let f : strandObj R n ⊗ strandObj R n ≅ strandObj R n ⊗ strandObj R n := SLnSkein.crossing v x y
  let P : Matrix (Fin n × Fin n) (Fin n × Fin n) R := f.hom
  let Q : Matrix (Fin n × Fin n) (Fin n × Fin n) R := f.inv
  have h1 : M⁻¹.val.submatrix Prod.swap Prod.swap * P = 1 := by
    rw [show P = M.val.submatrix Prod.swap Prod.swap from Matrix.ext (crossing_hom_apply v x y),
      ← Matrix.submatrix_mul _ _ _ _ _ Prod.swap_bijective, Units.inv_mul]
    exact Matrix.submatrix_one _ Prod.swap_injective
  have h2 : P * Q = 1 := f.hom_inv_id
  exact congrFun (congrFun (left_inv_eq_right_inv h1 h2).symm p) q

/-- **The cups** agree. -/
theorem cupMat_apply (q : Fin n × Fin n) :
    (cupMat v : 𝟙_ (RMat R) ⟶ strandObj R n ⊗ strandObj R n) PUnit.unit q =
      Published3.SLnVector.cup v n q.swap :=
  rfl

/-- **The crossings of the braidings** agree. -/
theorem vectorBraiding_b (x y : Bool) (p q : Fin n × Fin n) :
    ((SLnSkein.vectorBraiding n v).b x y).hom p q =
      ((Published3.SLnVector.vectorBraiding v n).crossing x y).val p.swap q.swap :=
  crossing_hom_apply v x y p q

/-- **The twists of the braidings** agree. -/
theorem vectorBraiding_t (x : Bool) :
    ((SLnSkein.vectorBraiding n v).t x).hom =
      ((Published3.SLnVector.vectorBraiding v n).twist x : R) • 𝟙 (strandObj R n) := by
  rcases n with _ | n
  · exact RMat.hom_ext fun p => Fin.elim0 p
  · refine congrArg (fun c : Rˣ => (c : R) • 𝟙 (strandObj R (n + 1))) ?_
    change (-1) ^ n * v ^ (2 * (((n + 1 : ℕ) : ℤ) ^ 2 - 1)) = (-1) ^ n * v ^ (2 * ((n + 1) ^ 2 - 1))
    rw [← zpow_natCast v]
    congr 2
    rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ n.succ_pos)]
    push_cast
    rfl

end Published3.Links.SLnVector
