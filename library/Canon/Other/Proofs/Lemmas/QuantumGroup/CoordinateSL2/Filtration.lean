import Canon.Other.Proofs.Lemmas.QuantumGroup.CoordinateSL2.Basis
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The filtration of the quantum coordinate algebra of SL(2) by the number of factors

The combinations of products of at most `k` generators of `O_q(SL(2))` are the combinations of the
basis monomials of degree at most `k`, and there are `(k + 1) ^ 2` monomials of degree `k`.
-/

noncomputable section

namespace Canon.CoordinateSL2

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The number of factors of a basis monomial. -/
def monomialDegree (i : ℤ × ℕ × ℕ) : ℕ := i.1.natAbs + i.2.1 + i.2.2

/-- The combinations of the basis monomials with at most `k` factors. -/
def degreeSpan (k : ℕ) : Submodule R (CoordinateSL2 q) :=
  Submodule.span R (basisMonomial '' {i | monomialDegree i ≤ k})

variable {q}

/-- The monomials with at most `k` factors are the basis monomials of degree at most `k`. -/
theorem monomialsUpTo_eq_image (k : ℕ) :
    monomialsUpTo q k = basisMonomial '' {i | monomialDegree i ≤ k} := by
  ext x
  constructor
  · rintro ⟨l, m, n, hk, rfl | ⟨hm, rfl⟩⟩
    · exact ⟨(m, l, n), by simp only [monomialDegree, Set.mem_ofPred_eq]; omega,
        by simp [basisMonomial]⟩
    · refine ⟨(-(m : ℤ), l, n), by simp only [monomialDegree, Set.mem_ofPred_eq]; omega, ?_⟩
      rw [basisMonomial, if_neg (by simp only; omega)]
      simp
  · rintro ⟨⟨m, l, n⟩, hk, rfl⟩
    simp only [monomialDegree, Set.mem_ofPred_eq] at hk
    unfold basisMonomial
    split_ifs with h
    · exact monomial_a_mem_upTo (by simp only; omega)
    · exact monomial_d_mem_upTo (by simp only; omega)

/-- Larger bounds give larger spans. -/
theorem degreeSpan_mono : Monotone (degreeSpan q) := fun _ _ h =>
  Submodule.span_mono (Set.image_mono fun _ hi => le_trans hi h)

/-- A basis monomial lies in the span of its degree. -/
theorem basisMonomial_mem_degreeSpan (i : ℤ × ℕ × ℕ) :
    basisMonomial i ∈ degreeSpan q (monomialDegree i) :=
  Submodule.subset_span ⟨i, le_refl (monomialDegree i), rfl⟩

/-- The unit has no factor. -/
theorem one_mem_degreeSpan : (1 : CoordinateSL2 q) ∈ degreeSpan q 0 :=
  Submodule.subset_span ⟨0, le_refl 0, by simp [basisMonomial]⟩

/-- One more generator on the right raises the degree by at most one. -/
theorem mul_gen_mem_degreeSpan {k : ℕ} {x : CoordinateSL2 q} (hx : x ∈ degreeSpan q k)
    (e : Entry) : x * gen e ∈ degreeSpan q (k + 1) := by
  refine (show degreeSpan q k ≤
    (degreeSpan q (k + 1)).comap (LinearMap.mulRight R (gen e)) from
      Submodule.span_le.2 fun y hy => ?_) hx
  rw [← monomialsUpTo_eq_image] at hy
  refine (AddSubmonoid.closure_le (S := ((degreeSpan q (k + 1)).toAddSubmonoid :
    AddSubmonoid (CoordinateSL2 q)))).2 ?_ (mul_gen_mem_positiveSpan_upTo (R := R) hy e)
  rintro _ ⟨j, b, hb, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span (monomialsUpTo_eq_image (q := q)
    (k + 1) ▸ hb))

/-- Degrees add under products. -/
theorem mul_mem_degreeSpan {i j : ℕ} {x y : CoordinateSL2 q} (hx : x ∈ degreeSpan q i)
    (hy : y ∈ degreeSpan q j) : x * y ∈ degreeSpan q (i + j) := by
  have hpow : ∀ (e : Entry) (n k : ℕ) z, z ∈ degreeSpan q k →
      z * gen e ^ n ∈ degreeSpan q (k + n) := fun e n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro k z hz
      rw [pow_succ, ← mul_assoc]
      exact mul_gen_mem_degreeSpan (ih k z hz) e
  refine (show degreeSpan q j ≤ (degreeSpan q (i + j)).comap (LinearMap.mulLeft R x) from
    Submodule.span_le.2 fun y hy => ?_) hy
  rw [← monomialsUpTo_eq_image] at hy
  change x * y ∈ degreeSpan q (i + j)
  obtain ⟨l, m, n, hk, rfl | ⟨-, rfl⟩⟩ := hy <;> rw [← mul_assoc, ← mul_assoc] <;>
    exact degreeSpan_mono (by omega) (hpow _ n _ _ (hpow _ m _ _ (hpow _ l i x hx)))

/-- A generator has degree one. -/
theorem gen_mem_degreeSpan (e : Entry) : gen e ∈ degreeSpan q 1 := by
  simpa using mul_gen_mem_degreeSpan (one_mem_degreeSpan (q := q)) e

/-- There are `(k + 1) ^ 2` monomials of degree `k`: the numbers of factors in the first row and
in the first column are arbitrary. -/
theorem natCard_monomialDegree (k : ℕ) :
    Nat.card {i : ℤ × ℕ × ℕ // monomialDegree i = k} = (k + 1) ^ 2 := by
  have e : {i : ℤ × ℕ × ℕ // monomialDegree i = k} ≃ Fin (k + 1) × Fin (k + 1) :=
    { toFun := fun i => (⟨i.1.1.toNat + i.1.2.2, by
          have := i.2; simp only [monomialDegree] at this; omega⟩,
        ⟨i.1.1.toNat + i.1.2.1, by have := i.2; simp only [monomialDegree] at this; omega⟩)
      invFun := fun P => ⟨((P.1 : ℕ) + (P.2 : ℕ) - (k : ℤ),
        min (P.2 : ℕ) (k - P.1), min (P.1 : ℕ) (k - P.2)), by
          have h₁ := P.1.isLt
          have h₂ := P.2.isLt
          simp only [monomialDegree]
          omega⟩
      left_inv := fun i => by
        obtain ⟨⟨m, l, n⟩, hi⟩ := i
        simp only [monomialDegree] at hi
        refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega
      right_inv := fun P => by
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := P
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only <;> omega }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin, sq]

end Canon.CoordinateSL2

end
