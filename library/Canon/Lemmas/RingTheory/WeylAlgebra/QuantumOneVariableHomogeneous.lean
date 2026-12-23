import Canon.Lemmas.RingTheory.WeylAlgebra.QuantumOneVariable

/-!
# The q-Weyl algebra in one variable: products of exactly `m` generators

In `A_1 = QWeylAlgebra K p (Fin 1)` over a field the products of exactly `m` of the generators
`Q`, `E` span the space of the ordered monomials `Q^a E^b` with `a + b = m`
(`span_generators_pow`), of dimension `m + 1` (`finrank_span_generators_pow`): a filtration by
these spaces, in place of the spaces of the products of at most `m` generators, gives `A_1` linear
growth instead of quadratic growth.
-/

noncomputable section

namespace QWeylAlgebra

namespace OneVariable

variable {K : Type*} [Field K] {p : Kˣ}

/-- The relation `E^b Q = p^b Q E^b` in `A_1`. -/
theorem E_pow_mul_Q (b : ℕ) :
    (E 0 : QWeylAlgebra K p (Fin 1)) ^ b * Q 0 = ((p : K) ^ b) • (Q 0 * E 0 ^ b) := by
  have hbase : (E 0 : QWeylAlgebra K p (Fin 1)) * Q 0 = (p : K) • (Q 0 * E 0) := by
    have := RingQuot.mkAlgHom_rel K (QWeylAlgebra.Rel.EQ (R := K) (q := p) (0 : Fin 1))
    simp only [map_mul, AlgHom.commutes] at this
    rw [Algebra.smul_def]
    exact this
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, mul_assoc, hbase, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ, ← pow_succ']

/-- The products of exactly `m` generators of `A_1` span the space of the ordered monomials
`Q^a E^(m - a)`, `a ≤ m`. -/
theorem span_generators_pow (m : ℕ) :
    (Submodule.span K (Set.range Q ∪ Set.range E) : Submodule K (QWeylAlgebra K p (Fin 1))) ^ m =
      Submodule.span K (Set.range fun a : Fin (m + 1) =>
        (Q 0 ^ (a : ℕ) * E 0 ^ (m - a) : QWeylAlgebra K p (Fin 1))) := by
  set V : Submodule K (QWeylAlgebra K p (Fin 1)) :=
    Submodule.span K (Set.range Q ∪ Set.range E) with hV
  have hQ : (Q 0 : QWeylAlgebra K p (Fin 1)) ∈ V := Submodule.subset_span (Or.inl ⟨0, rfl⟩)
  have hE : (E 0 : QWeylAlgebra K p (Fin 1)) ∈ V := Submodule.subset_span (Or.inr ⟨0, rfl⟩)
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction m with
    | zero =>
      rw [pow_zero, Submodule.one_le]
      exact Submodule.subset_span ⟨0, by simp⟩
    | succ m ih =>
      rw [pow_succ]
      refine (mul_le_mul' ih le_rfl).trans ?_
      rw [hV, Submodule.span_mul_span]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, ⟨a, rfl⟩, y, hy, rfl⟩
      rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> obtain rfl := Subsingleton.elim i 0
      · simp only
        rw [mul_assoc, E_pow_mul_Q, mul_smul_comm, ← mul_assoc, ← pow_succ]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a + 1, by omega⟩, ?_⟩)
        simp only
        congr 2
        omega
      · simp only
        rw [mul_assoc, ← pow_succ]
        refine Submodule.subset_span ⟨⟨a, by omega⟩, ?_⟩
        simp only
        congr 2
        omega
  · rintro _ ⟨a, rfl⟩
    have := Submodule.mul_mem_mul (Submodule.pow_mem_pow V hQ a)
      (Submodule.pow_mem_pow V hE (m - a))
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 a.2)] at this
    exact this

/-- The space of the products of exactly `m` generators of `A_1` has dimension `m + 1`. -/
theorem finrank_span_generators_pow (m : ℕ) :
    Module.finrank K ↥((Submodule.span K (Set.range Q ∪ Set.range E) :
      Submodule K (QWeylAlgebra K p (Fin 1))) ^ m) = m + 1 := by
  rw [span_generators_pow]
  have hli : LinearIndependent K fun a : Fin (m + 1) =>
      (Q 0 ^ (a : ℕ) * E 0 ^ (m - a) : QWeylAlgebra K p (Fin 1)) :=
    (linearIndependent_monomial p).comp (fun a : Fin (m + 1) => ((a : ℕ), m - (a : ℕ)))
      (fun a b h => Fin.ext (Prod.mk.inj h).1)
  exact (finrank_span_eq_card hli).trans (Fintype.card_fin _)

/-- The image in `A_1 / 0` of the space of the products of exactly `m` generators of `A_1` has
dimension `m + 1`. -/
theorem finrank_map_span_generators_pow (m : ℕ) :
    Module.finrank K (((Submodule.span K (Set.range Q ∪ Set.range E) :
      Submodule K (QWeylAlgebra K p (Fin 1))) ^ m).map
        ((⊥ : Ideal (QWeylAlgebra K p (Fin 1))).restrictScalars K).mkQ) = m + 1 := by
  have hinj : Function.Injective
      ((⊥ : Ideal (QWeylAlgebra K p (Fin 1))).restrictScalars K).mkQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ]; rfl
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _).symm,
    finrank_span_generators_pow]

end OneVariable

end QWeylAlgebra
