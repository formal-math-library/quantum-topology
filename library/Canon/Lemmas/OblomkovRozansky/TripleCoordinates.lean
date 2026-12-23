import Canon.OblomkovRozansky.FreeHilbert

/-!
# The space of triples is an affine space

The triples `(X, Y, v)` of an upper triangular matrix, a strictly upper triangular one and a vector
are given by the entries of `X` on and above the diagonal, those of `Y` above it and those of `v`.
The regular functions are the polynomials in these coordinates.

* `OblomkovRozansky.exists_coordinates_freeTripleSpace`: the coordinates, the functions and the
  action of `B × T_sc`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

/-- **The space `𝔟 × 𝔫 × ℂⁿ` of the triples `(X, Y, v)`.** The entries of `X` on and above the
diagonal, those of `Y` above it and those of `v` are independent coordinates, the regular functions
are the polynomials in them, and `(b, λ, μ)` moves `(X, Y, v)` to
`(λ⁻² b X b⁻¹, λ² μ² b Y b⁻¹, λ b v)`. -/
theorem exists_coordinates_freeTripleSpace (n : ℕ) :
    ∃ e : (freeTripleSpace n).Point ≃
        ({q : Fin n × Fin n // q.1 ≤ q.2} ⊕ {q : Fin n × Fin n // q.1 < q.2} ⊕ Fin n → ℂ),
      (∀ p : FreeTriple n, (∀ q, e p (.inl q) = p.X q.1.1 q.1.2) ∧
        (∀ q, e p (.inr (.inl q)) = p.Y q.1.1 q.1.2) ∧ ∀ i, e p (.inr (.inr i)) = p.v i) ∧
      (∀ f, f ∈ (freeTripleSpace n).ring ↔
        ∃ P : MvPolynomial _ ℂ, ∀ p, f p = MvPolynomial.eval (e p) P) ∧
      ∀ (h : EquivGroup Unit n 1) (p q : FreeTriple n), (h • p : (freeTripleSpace n).Point) = q →
        q.X = ((h.2.2.1 : ℂ) ^ 2)⁻¹ • ((matrixPart h).1 * p.X * (matrixPart h)⁻¹.1) ∧
          q.Y = ((h.2.2.1 : ℂ) ^ 2 * (h.2.2.2 : ℂ) ^ 2) •
              ((matrixPart h).1 * p.Y * (matrixPart h)⁻¹.1) ∧
            q.v = (h.2.2.1 : ℂ) • (matrixPart h).1 *ᵥ p.v := by
  let e : FreeTriple n ≃
      ({q : Fin n × Fin n // q.1 ≤ q.2} ⊕ {q : Fin n × Fin n // q.1 < q.2} ⊕ Fin n → ℂ) :=
    { toFun := fun p => Sum.elim (fun q => p.X q.1.1 q.1.2)
        (Sum.elim (fun q => p.Y q.1.1 q.1.2) p.v)
      invFun := fun c =>
        { X := fun i j => if h : i ≤ j then c (.inl ⟨(i, j), h⟩) else 0
          Y := fun i j => if h : i < j then c (.inr (.inl ⟨(i, j), h⟩)) else 0
          v := fun i => c (.inr (.inr i))
          upper := fun i j h => dif_neg h.not_ge
          strictlyUpper := fun i j h => dif_neg h.not_gt }
      left_inv := fun p => FreeTriple.ext
        (Matrix.ext fun i j => by
          by_cases h : i ≤ j
          · exact dif_pos h
          · exact (dif_neg h).trans (p.upper (not_le.1 h)).symm)
        (Matrix.ext fun i j => by
          by_cases h : i < j
          · exact dif_pos h
          · exact (dif_neg h).trans (p.strictlyUpper (not_lt.1 h)).symm) rfl
      right_inv := fun c => by
        funext i
        rcases i with i | i | i
        · exact dif_pos i.2
        · exact dif_pos i.2
        · rfl }
  have hring : functions n = Algebra.adjoin ℂ (Set.range fun i p => e p i) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
    · have hzero {f : FreeTriple n → ℂ} (h : ∀ p, f p = 0) :
          f ∈ Algebra.adjoin ℂ (Set.range fun i p => e p i) :=
        (funext h : f = 0) ▸ zero_mem _
      rintro _ (⟨⟨a, i, j⟩, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases a
        · by_cases h : i ≤ j
          · exact Algebra.subset_adjoin ⟨.inl ⟨(i, j), h⟩, rfl⟩
          · exact hzero fun p => p.upper (not_le.1 h)
        · by_cases h : i < j
          · exact Algebra.subset_adjoin ⟨.inr (.inl ⟨(i, j), h⟩), rfl⟩
          · exact hzero fun p => p.strictlyUpper (not_lt.1 h)
      · exact Algebra.subset_adjoin ⟨.inr (.inr i), rfl⟩
    · rintro _ ⟨i | i | i, rfl⟩
      · exact Or.inl ⟨(0, i.1.1, i.1.2), rfl⟩
      · exact Or.inl ⟨(1, i.1.1, i.1.2), rfl⟩
      · exact Or.inr ⟨i, rfl⟩
  have heval (P : MvPolynomial _ ℂ) (p : FreeTriple n) :
      MvPolynomial.aeval (fun i p => e p i) P p = MvPolynomial.eval (e p) P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => simp [hP, hQ]
    | mul_X P i hP => simp [hP]
  have hfun (f : FreeTriple n → ℂ) : f ∈ functions n ↔
      ∃ P : MvPolynomial _ ℂ, ∀ p, f p = MvPolynomial.eval (e p) P := by
    rw [hring, Algebra.adjoin_range_eq_range_aeval]
    exact exists_congr fun P => ⟨fun h p => by rw [← heval, ← h]; rfl, fun h => funext fun p => by
      rw [h, ← heval]; rfl⟩
  refine ⟨e, fun p => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, hfun, ?_⟩
  rintro h p _ rfl
  refine ⟨?_, ?_, rfl⟩
  · change pairFactor h 0 • conj (matrixPart h) p.pair 0 = _
    simp [pairFactor, conj, pair]
  · change pairFactor h 1 • conj (matrixPart h) p.pair 1 = _
    simp [pairFactor, conj, pair]

end OblomkovRozansky
