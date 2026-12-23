import Canon.Other.Proofs.Lemmas.CharacterVariety.FiniteOrderTrace

/-!
# Eigenvalues of elements of finite order of `SL₂(ℂ)` and the count of their traces

For `N > 0` and a sign `ε`, a matrix of trace `μ + μ⁻¹` has `N`-th power `ε` exactly when
`μ ^ N = ε`, provided that `μ ≠ μ⁻¹`. The traces `μ + μ⁻¹` of the roots `μ ≠ ±1` of `X ^ N = ε`
form the set `traceRoots N ε`, of which the size is computed.
-/

open Matrix Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety

/-- The inverse in `SL₂` has the same trace. -/
lemma trace_inv_eq {R : Type*} [CommRing R] (M : SL(2, R)) : (M⁻¹).1.trace = M.1.trace := by
  simp [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm]

/-- A sign in `SL₂` is the scalar matrix of that sign. -/
lemma coe_neg_one_zpow (q : ℤ) :
    ((-1 : SL(2, ℂ)) ^ q).1 = (-1 : ℂ) ^ q • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rcases Int.even_or_odd q with h | h
  · simp [h.neg_one_zpow]
  · simp [h.neg_one_zpow]

/-- Every complex number is `μ + μ⁻¹` for some `μ ≠ 0`. -/
lemma exists_add_inv_eq (t : ℂ) : ∃ μ : ℂ, μ ≠ 0 ∧ μ + μ⁻¹ = t := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4) two_pos
  have hne : (t + s) / 2 ≠ 0 := fun h => by
    have : s = -t := by linear_combination 2 * h
    rw [this] at hs
    exact absurd (show (4 : ℂ) = 0 by linear_combination hs) (by norm_num)
  refine ⟨(t + s) / 2, hne, ?_⟩
  rw [show ((t + s) / 2)⁻¹ = (t - s) / 2 from
    inv_eq_of_mul_eq_one_right (by linear_combination -hs / 4)]
  ring

section Spectrum

variable {M : SL(2, ℂ)} {μ ε : ℂ} {N : ℕ}

/-- A complex matrix in `SL₂` whose eigenvalues `μ ≠ μ⁻¹` satisfy `μ ^ N = ε = μ ^ (-N)` has
`N`-th power `ε`. -/
lemma pow_eq_smul_of_trace_eq (hμ0 : μ ≠ 0) (hμ : μ * μ ≠ 1) (hN : 0 < N)
    (htr : M.1.trace = μ + μ⁻¹) (hpow : μ ^ N = ε) (hε : ε * ε = 1) :
    (M ^ N).1 = ε • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  have h1 := pow_succ_eq_chebyshev_mul_sub (μ := μ) (t := μ + μ⁻¹) (by field_simp; ring) j
  have h2 := pow_succ_eq_chebyshev_mul_sub (μ := μ⁻¹) (t := μ + μ⁻¹) (by field_simp; ring) j
  rw [inv_pow, hpow, inv_eq_of_mul_eq_one_right hε] at h2
  rw [hpow] at h1
  set S := (Chebyshev.S ℂ j).eval (μ + μ⁻¹) with hS
  set S' := (Chebyshev.S ℂ (j - 1)).eval (μ + μ⁻¹) with hS'
  have hS0 : S = 0 := by
    have hSd : S * (μ - μ⁻¹) = 0 := by linear_combination h2 - h1
    refine (mul_eq_zero.1 hSd).resolve_right fun h => hμ ?_
    field_simp at h
    linear_combination h
  rw [SpecialLinearGroup.coe_pow, pow_succ_eq_chebyshev_smul_sub M.2, htr, ← hS, ← hS', hS0,
    zero_smul, zero_sub, ← neg_smul]
  congr 1
  linear_combination -h1 - μ * hS0

/-- If the `N`-th power of an element of `SL₂(ℂ)` is a scalar `c`, each eigenvalue `μ` has
`μ ^ N = c`, and the element is the scalar `μ` if `μ = μ⁻¹`. -/
lemma root_pow_eq_of_pow_eq_smul {c : ℂ} (hμ0 : μ ≠ 0) (hN : 0 < N)
    (htr : M.1.trace = μ + μ⁻¹) (hpow : (M ^ N).1 = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    μ ^ N = c ∧ (μ * μ = 1 → M.1 = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  rw [pow_succ_eq_chebyshev_mul_sub (μ := μ) (t := μ + μ⁻¹) (by field_simp; ring) j]
  rw [SpecialLinearGroup.coe_pow, pow_succ_eq_chebyshev_smul_sub M.2, htr] at hpow
  set S := (Chebyshev.S ℂ j).eval (μ + μ⁻¹) with hS
  set S' := (Chebyshev.S ℂ (j - 1)).eval (μ + μ⁻¹) with hS'
  rcases eq_or_ne S 0 with h0 | h0
  · refine ⟨?_, fun h1 => ?_⟩
    · have h := congrFun (congrFun hpow 0) 0
      simp [h0] at h
      rw [h0]
      linear_combination h
    · exfalso
      rw [inv_eq_of_mul_eq_one_right h1] at hS
      rcases mul_self_eq_one_iff.1 h1 with rfl | rfl
      · rw [show (1 : ℂ) + 1 = 2 by norm_num, Chebyshev.S_eval_two] at hS
        rw [h0] at hS
        exact absurd hS.symm (by norm_cast)
      · rw [show (-1 : ℂ) + -1 = -2 by norm_num, Chebyshev.S_eval_neg_two, h0] at hS
        simp at hS
        exact absurd hS (by norm_cast)
  · have hM : M.1 = ((c + S') / S) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [div_eq_inv_mul, ← smul_smul, add_smul, ← hpow, sub_add_cancel, smul_smul,
        inv_mul_cancel₀ h0, one_smul]
    set e := (c + S') / S with he
    have hd : e * e = 1 := by
      have h := M.2
      rw [hM, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h
      rw [← pow_two]; exact h
    have ht : μ + μ⁻¹ = 2 * e := by
      rw [← htr, hM]
      simp [Matrix.trace_one, mul_comm]
    have hμe : μ = e := by
      field_simp at ht
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (show (μ - e) ^ 2 = 0 by linear_combination ht + hd))
    refine ⟨?_, fun _ => hμe ▸ hM⟩
    rw [hμe, he]
    field_simp
    ring

end Spectrum

/-- A set of nonzero numbers closed under inversion has twice as many values of `μ + μ⁻¹` as it
has elements, the fixed points of inversion counted twice. -/
lemma two_mul_card_image_add_inv {s : Finset ℂ} (h0 : ∀ μ ∈ s, μ ≠ 0)
    (hinv : ∀ μ ∈ s, μ⁻¹ ∈ s) :
    2 * (s.image fun μ => μ + μ⁻¹).card = s.card + (s.filter fun μ => μ * μ = 1).card := by
  classical
  set f : ℂ → ℂ := fun μ => μ + μ⁻¹
  rw [Finset.card_eq_sum_card_fiberwise (s := s) (f := f) (t := s.image f)
      fun x hx => Finset.mem_image_of_mem f hx,
    Finset.card_eq_sum_card_fiberwise (s := s.filter fun μ => μ * μ = 1) (f := f) (t := s.image f)
      fun x hx => Finset.mem_image_of_mem f (Finset.mem_filter.1 hx).1,
    ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hy
  have hf : (s.filter fun x => f x = f μ) = {μ, μ⁻¹} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hx := h0 x h.1
      have hm := h0 μ hμ
      have h2 : (x - μ) * (x * μ - 1) = 0 := by
        have e := h.2
        simp only [f] at e
        field_simp at e
        linear_combination e
      rcases mul_eq_zero.1 h2 with h2 | h2
      · exact Or.inl (sub_eq_zero.1 h2)
      · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.1 h2))
    · rcases h with rfl | rfl
      · exact ⟨hμ, rfl⟩
      · exact ⟨hinv μ hμ, by simp [f, add_comm]⟩
  rw [Finset.filter_comm, hf]
  by_cases h1 : μ * μ = 1
  · rw [inv_eq_of_mul_eq_one_right h1]
    simp [Finset.filter_singleton, h1]
  · have hne : μ ≠ μ⁻¹ := fun e => h1 (by nth_rw 2 [e]; exact mul_inv_cancel₀ (h0 μ hμ))
    have h1' : ¬μ⁻¹ * μ⁻¹ = 1 := fun h => h1 (by rw [← mul_inv] at h; exact inv_eq_one.1 h)
    simp [Finset.filter_insert, Finset.filter_singleton, h1, h1', hne]

/-- The traces `μ + μ⁻¹` of the solutions `μ ≠ ±1` of `μ ^ N = ε`. -/
noncomputable def traceRoots (N : ℕ) (ε : ℂ) : Finset ℂ :=
  ((nthRootsFinset N ε).filter fun μ => μ * μ ≠ 1).image fun μ => μ + μ⁻¹

/-- The members of `traceRoots N ε`. -/
lemma mem_traceRoots {N : ℕ} (hN : 0 < N) {ε t : ℂ} :
    t ∈ traceRoots N ε ↔ ∃ μ, μ ^ N = ε ∧ μ * μ ≠ 1 ∧ μ + μ⁻¹ = t := by
  simp [traceRoots, mem_nthRootsFinset hN, and_assoc]

/-- A nonzero number has `N` roots of order `N` in `ℂ`. -/
lemma card_nthRootsFinset_complex {N : ℕ} (hN : 0 < N) {ε : ℂ} (hε : ε ≠ 0) :
    (nthRootsFinset N ε).card = N := by
  classical
  have hζ := Complex.isPrimitiveRoot_exp N hN.ne'
  rw [nthRootsFinset_def, Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup hε),
    hζ.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq ε hN)]

/-- The solutions of `μ ^ N = ε` that are their own inverses. -/
lemma filter_mul_self_nthRootsFinset {N : ℕ} (hN : 0 < N) (ε : ℂ) :
    ((nthRootsFinset N ε).filter fun μ => μ * μ = 1) =
      ({1, -1} : Finset ℂ).filter fun μ => μ ^ N = ε := by
  ext μ
  simp [mem_nthRootsFinset hN, mul_self_eq_one_iff, and_comm]

/-- The size of `traceRoots N ε` for a sign `ε`. -/
lemma two_mul_card_traceRoots {N : ℕ} (hN : 0 < N) {ε : ℂ} (hε : ε * ε = 1) :
    2 * (traceRoots N ε).card + (({1, -1} : Finset ℂ).filter fun μ => μ ^ N = ε).card = N := by
  classical
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  rw [traceRoots, two_mul_card_image_add_inv ?_ ?_, ← filter_mul_self_nthRootsFinset hN,
    Finset.filter_filter, Finset.filter_false_of_mem (fun μ _ (h : μ * μ ≠ 1 ∧ μ * μ = 1) =>
        h.1 h.2), Finset.card_empty,
    add_zero, add_comm, Finset.card_filter_add_card_filter_not,
    card_nthRootsFinset_complex hN hε0]
  · intro μ hμ h
    rw [Finset.mem_filter, mem_nthRootsFinset hN, h, zero_pow hN.ne'] at hμ
    exact hε0 hμ.1.symm
  · intro μ hμ
    rw [Finset.mem_filter, mem_nthRootsFinset hN] at hμ ⊢
    exact ⟨by rw [inv_pow, hμ.1, inv_eq_of_mul_eq_one_right hε],
      fun h => hμ.2 (by rw [← mul_inv] at h; exact inv_eq_one.1 h)⟩

/-- The traces of the elements of finite order dividing `N`: `N / 2 + 1` numbers. -/
lemma card_image_add_inv_nthRootsFinset_one {N : ℕ} (hN : 0 < N) :
    ((nthRootsFinset N (1 : ℂ)).image fun μ => μ + μ⁻¹).card = N / 2 + 1 := by
  classical
  have h := two_mul_card_image_add_inv (s := nthRootsFinset N (1 : ℂ)) ?_ ?_
  · rw [card_nthRootsFinset_complex hN one_ne_zero, filter_mul_self_nthRootsFinset hN] at h
    rcases Nat.even_or_odd N with he | ho
    · simp [Finset.filter_insert, Finset.filter_singleton, he.neg_one_pow] at h
      norm_num at h
      obtain ⟨e, rfl⟩ := he
      omega
    · simp [Finset.filter_insert, Finset.filter_singleton, ho.neg_one_pow] at h
      norm_num at h
      obtain ⟨e, rfl⟩ := ho
      omega
  · intro μ hμ h0
    rw [mem_nthRootsFinset hN, h0, zero_pow hN.ne'] at hμ
    exact zero_ne_one hμ
  · intro μ hμ
    rw [mem_nthRootsFinset hN] at hμ ⊢
    rw [inv_pow, hμ, inv_one]

end Canon.CharacterVariety
