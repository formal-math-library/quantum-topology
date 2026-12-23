import Canon.Lemmas.MainEquivalence.Frame.CharacteristicCriterion

/-!
# Operators changed by functions

Let an endomorphism of a ring with a differential frame keep functions and change the derivations
of the frame by functions. It changes operators by operators of lower order, so it keeps symbols,
and a module restricted along it has the same characteristic variety.

## Main results

* `DifferentialFrame.exists_map_op_eq`: derivations change by functions if only functions commute
  with functions.
* `DifferentialFrame.map_sub_mem_orderLT`: the change is of lower order.
* `DifferentialFrame.exists_mem_orderLT_map_eq`: the endomorphism is surjective.
* `DifferentialFrame.characteristicPrimes_eq_of_semilinear`: the characteristic variety.
-/

noncomputable section

namespace DifferentialFrame

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n} {σ : D →+* D}
  (hσ : ∀ r, σ (Φ.coeff r) = Φ.coeff r)

include hσ

/-- **Derivations change by functions** if only functions commute with functions. -/
theorem exists_map_op_eq (h : ∀ P, (∀ r, Commute P (Φ.coeff r)) → ∃ a, P = Φ.coeff a) (i : Fin n) :
    ∃ a, σ (Φ.op i) = Φ.op i + Φ.coeff a := by
  obtain ⟨a, ha⟩ := h (σ (Φ.op i) - Φ.op i) fun r => by
    have h1 := congrArg σ (Φ.op_coeff i r)
    rw [map_add, map_mul, map_mul, hσ, hσ] at h1
    rw [commute_iff_eq, sub_mul, mul_sub, h1, Φ.op_coeff]
    abel
  exact ⟨a, by rw [← ha, add_sub_cancel]⟩

variable {a : Fin n → R} (ha : ∀ i, σ (Φ.op i) = Φ.op i + Φ.coeff (a i))

include ha

/-- **Operators change by operators of lower order.** -/
theorem map_sub_mem_orderLT {d : ℕ} {P : D} (hP : P ∈ Φ.orderLT (d + 1)) :
    σ P - P ∈ Φ.orderLT d := by
  have h (e : ℕ) : ∀ α : Fin n →₀ ℕ, α.degree = e →
      σ (Φ.opMonomial α) - Φ.opMonomial α ∈ Φ.orderLT e := by
    induction e with
    | zero =>
      intro α hα
      rw [(Finsupp.degree_eq_zero_iff α).1 hα, opMonomial_zero, map_one, sub_self]
      exact zero_mem _
    | succ e ih =>
      intro α hα
      obtain ⟨β, i, rfl⟩ := exists_eq_add_single (α := α) (by rintro rfl; simp at hα)
      rw [map_add, Finsupp.degree_single] at hα
      have h1 := ih β (by omega)
      have h2 : σ (Φ.opMonomial β) ∈ Φ.orderLT (e + 1) := by
        rw [← sub_add_cancel (σ _) (Φ.opMonomial β)]
        exact add_mem (Φ.orderLT_mono e.le_succ h1)
          (Φ.orderLT_mono (by omega) (Filtration.opMonomial_mem_orderLT β))
      have h3 : σ (Φ.opMonomial β * Φ.op i) - Φ.opMonomial β * Φ.op i =
          (σ (Φ.opMonomial β) - Φ.opMonomial β) * Φ.op i +
            σ (Φ.opMonomial β) * Φ.coeff (a i) := by
        rw [map_mul, ha]
        noncomm_ring
      rw [opMonomial_add, opMonomial_single, h3]
      exact add_mem (Φ.mul_op_mem_orderLT h1 i) (Φ.mul_mem_orderLT h2 (Φ.coeff_mem_orderLT _))
  obtain ⟨s, hs, rfl⟩ := hP
  refine polyLT_induction (P := fun s => σ (Φ.nf s) - Φ.nf s ∈ Φ.orderLT d) (by simp)
    (fun p q hp hq => ?_) (fun α c hα => ?_) hs
  · rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hp hq
  · rw [nf_monomial, map_mul, hσ, ← mul_sub]
    exact Φ.coeff_mul_mem_orderLT (Φ.orderLT_mono (by omega) (h _ α rfl)) c

/-- Operators keep their order. -/
theorem map_mem_orderLT {d : ℕ} {P : D} (hP : P ∈ Φ.orderLT (d + 1)) : σ P ∈ Φ.orderLT (d + 1) := by
  rw [← sub_add_cancel (σ P) P]
  exact add_mem (Φ.orderLT_mono d.le_succ (map_sub_mem_orderLT hσ ha hP)) hP

/-- **Operators keep their symbols.** -/
theorem symbol_map {d : ℕ} {P : D} (hP : P ∈ Φ.orderLT (d + 1)) :
    Φ.symbol d (σ P) = Φ.symbol d P := by
  rw [← sub_eq_zero, ← map_sub, Φ.symbol_eq_zero (map_sub_mem_orderLT hσ ha hP)]

/-- **All operators are images** of operators of the same order. -/
theorem exists_mem_orderLT_map_eq {d : ℕ} {Q : D} (hQ : Q ∈ Φ.orderLT d) :
    ∃ P ∈ Φ.orderLT d, σ P = Q := by
  induction d generalizing Q with
  | zero =>
    rw [orderLT_zero, AddSubgroup.mem_bot] at hQ
    exact ⟨0, zero_mem _, by rw [map_zero, hQ]⟩
  | succ d ih =>
    obtain ⟨P, hP, h⟩ := ih (map_sub_mem_orderLT hσ ha hQ)
    exact ⟨Q - P, sub_mem hQ (Φ.orderLT_mono d.le_succ hP), by rw [map_sub, h, sub_sub_cancel]⟩

/-- **A module restricted along the endomorphism** has the same characteristic variety. -/
theorem characteristicPrimes_eq_of_semilinear {M N : Type*} [AddCommGroup M] [Module D M]
    [AddCommGroup N] [Module D N] (e : M ≃+ N) (he : ∀ (P : D) (x : M), e (P • x) = σ P • e x) :
    Φ.characteristicPrimes M = Φ.characteristicPrimes N := by
  ext θ
  rw [← not_iff_not, notMem_characteristicPrimes_iff, notMem_characteristicPrimes_iff]
  constructor
  · intro h y
    obtain ⟨d, P, hP, hPθ, hPy⟩ := h (e.symm y)
    refine ⟨d, σ P, map_mem_orderLT hσ ha hP, by rwa [symbol_map hσ ha hP], ?_⟩
    rw [← e.apply_symm_apply y, ← he, hPy, map_zero]
  · intro h x
    obtain ⟨d, Q, hQ, hQθ, hQx⟩ := h (e x)
    obtain ⟨P, hP, rfl⟩ := exists_mem_orderLT_map_eq hσ ha hQ
    exact ⟨d, P, hP, by rwa [← symbol_map hσ ha hP], e.injective (by rw [he, hQx, map_zero])⟩

end DifferentialFrame

end
