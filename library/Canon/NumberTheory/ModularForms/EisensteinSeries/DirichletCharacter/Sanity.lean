import Canon.NumberTheory.ModularForms.EisensteinSeries.DirichletCharacter
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.ModularForms.NormTrace

open scoped MatrixGroups ModularForm

open UpperHalfPlane CongruenceSubgroup PowerSeries ModularForm EisensteinSeries

noncomputable section

/-- The trivial character mod `1` is `1` everywhere (every class mod `1` is a unit). -/
lemma one_apply_levelOne (a : ZMod 1) : (1 : DirichletCharacter ℂ 1) a = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton a)

/-- `χ₄` with values in `ℂ`. -/
def chi4C : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma chi4C_apply (a : ZMod 4) : chi4C a = ((ZMod.χ₄ a : ℤ) : ℂ) := rfl

lemma chi4C_two : chi4C 2 = 0 := by rw [chi4C_apply, show ZMod.χ₄ 2 = 0 by decide, Int.cast_zero]

lemma chi4C_three : chi4C 3 = -1 := by
  rw [chi4C_apply, show ZMod.χ₄ 3 = -1 by decide, Int.cast_neg, Int.cast_one]

lemma chi4C_four : chi4C 4 = 0 := by rw [chi4C_apply, show ZMod.χ₄ 4 = 0 by decide, Int.cast_zero]

/-- `((e^x - 1)/x)⁻¹ · e^x = Σ B'ₙ xⁿ/n!` over a field of characteristic `0`. -/
lemma expSubOneDivX_inv_mul_exp (K : Type*) [Field K] [Algebra ℚ K] :
    (mk fun n ↦ (1 : K) / (n + 1).factorial)⁻¹ * exp K = bernoulli'PowerSeries K := by
  set u : K⟦X⟧ := mk fun n ↦ (1 : K) / (n + 1).factorial with hu
  have hu0 : constantCoeff u ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hu, coeff_mk]
    simp
  have hX : X * u = exp K - 1 := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp [hu, coeff_succ_X_mul]
  have hBu : bernoulli'PowerSeries K * u = exp K := by
    apply mul_left_cancel₀ (X_ne_zero (R := K))
    rw [← mul_assoc, mul_comm X, mul_assoc, hX, bernoulli'PowerSeries_mul_exp_sub_one]
  rw [← hBu, mul_comm, mul_assoc, PowerSeries.mul_inv_cancel _ hu0, mul_one]

lemma bernoulli_of_level_eq_one {M : ℕ} (hM : M = 1) (ψ : DirichletCharacter ℂ M) (k : ℕ) :
    ψ.bernoulli k = (1 : DirichletCharacter ℂ 1).bernoulli k := by
  subst hM
  rw [Subsingleton.elim ψ 1]

lemma charPairQExpansion_of_level_eq_one {L R : ℕ} (hL : L = 1) (hR : R = 1) (k : ℕ)
    (χ : DirichletCharacter ℂ L) (ψ : DirichletCharacter ℂ R) :
    charPairQExpansion k χ ψ =
      charPairQExpansion k (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) := by
  subst hL hR
  rw [Subsingleton.elim χ 1, Subsingleton.elim ψ 1]

/-- For the trivial character mod `1`, `B_{k,1} = B'_k` for every `k` (`B_{1,1} = +1/2`).
Catalogue: nt-def-generalized-bernoulli-numbers-2. -/
theorem DirichletCharacter.bernoulli_one_levelOne (k : ℕ) :
    (1 : DirichletCharacter ℂ 1).bernoulli k = bernoulli' k := by
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  simp only [DirichletCharacter.bernoulli, Finset.sum_range_one, zero_add, Nat.cast_one, one_pow,
    map_one, one_smul, rescale_one, RingHom.id_apply]
  rw [mul_comm (exp ℂ), expSubOneDivX_inv_mul_exp, bernoulli'PowerSeries, coeff_mk, map_div₀,
    map_natCast, eq_ratCast]
  field_simp

/-- `B_{1,χ₄} = -1/2` for the nontrivial character `χ₄` mod `4`.
Catalogue: nt-def-generalized-bernoulli-numbers-2. -/
theorem DirichletCharacter.bernoulli_one_chi4 : chi4C.bernoulli 1 = -1 / 2 := by
  simp only [DirichletCharacter.bernoulli]
  set S : ℂ⟦X⟧ := ∑ a ∈ Finset.range 4, chi4C ((a + 1 : ℕ) : ZMod 4) •
    rescale ((a + 1 : ℕ) : ℂ) (exp ℂ) with hS
  set v : ℂ⟦X⟧ := (mk fun n ↦ ((4 : ℕ) : ℂ) ^ (n + 1) / (n + 1).factorial)⁻¹ with hv
  have hS0 : coeff 0 S = 0 := by
    rw [hS, map_sum]
    simp only [coeff_smul, coeff_rescale, coeff_exp, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [chi4C_two, chi4C_three, chi4C_four]
  have hS1 : coeff 1 S = -2 := by
    rw [hS, map_sum]
    simp only [coeff_smul, coeff_rescale, coeff_exp, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [chi4C_two, chi4C_three, chi4C_four]
  have hv0 : coeff 0 v = 1 / 4 := by
    rw [hv, coeff_zero_eq_constantCoeff_apply, constantCoeff_inv,
      ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    norm_num
  have hA : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [coeff_mul, hA, Finset.sum_pair (by decide), hS0, hS1, hv0]
  norm_num

/-- Algorithm 5.2 for the trivial character mod `1` returns `B'_0, …, B'_k`.
Catalogue: nt-con-algorithm-to-compute-generalized-bernoulli-numbers. -/
theorem DirichletCharacter.bernoulliUpTo_one_levelOne (k : ℕ) (j : Fin (k + 1)) :
    (1 : DirichletCharacter ℂ 1).bernoulliUpTo k j = bernoulli' j := by
  have hj : ((j : ℕ).factorial : ℂ) ≠ 0 := by exact_mod_cast (j : ℕ).factorial_ne_zero
  have hu : (mk fun n ↦ coeff (n + 1) (exp ℚ)) = mk fun n ↦ (1 : ℚ) / (n + 1).factorial := by
    ext n
    simp
  simp only [DirichletCharacter.bernoulliUpTo, Finset.sum_range_one, zero_add, Nat.cast_one,
    map_one, one_mul, rescale_one, RingHom.id_apply]
  rw [hu, expSubOneDivX_inv_mul_exp, PowerSeries.coeff_trunc, if_pos j.isLt, bernoulli'PowerSeries,
    coeff_mk]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Rat.cast_div, Rat.cast_natCast]
  field_simp

/-- Algorithm 5.2 for `χ₄` and `k = 1` returns `B_{1,χ₄} = -1/2` in position `1`.
Catalogue: nt-con-algorithm-to-compute-generalized-bernoulli-numbers. -/
theorem DirichletCharacter.bernoulliUpTo_chi4 : chi4C.bernoulliUpTo 1 1 = -1 / 2 := by
  simp only [DirichletCharacter.bernoulliUpTo]
  set g : ℚ⟦X⟧ := (mk fun n ↦ coeff (n + 1) (rescale ((4 : ℕ) : ℚ) (exp ℚ)))⁻¹ with hg
  have hg0 : coeff 0 g = 1 / 4 := by
    rw [hg, coeff_zero_eq_constantCoeff_apply, constantCoeff_inv,
      ← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_rescale, coeff_exp]
    norm_num
  have hA : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have hg0c : constantCoeff g = 1 / 4 := by rw [← coeff_zero_eq_constantCoeff_apply, hg0]
  have e2 : chi4C (1 + 1) = 0 := by rw [show (1 + 1 : ZMod 4) = 2 by decide]; exact chi4C_two
  have e3 : chi4C (2 + 1) = -1 := by rw [show (2 + 1 : ZMod 4) = 3 by decide]; exact chi4C_three
  have e4 : chi4C (3 + 1) = 0 := by rw [show (3 + 1 : ZMod 4) = 4 by decide]; exact chi4C_four
  simp [Finset.sum_range_succ, PowerSeries.coeff_trunc, coeff_mul, hA, coeff_rescale]
  simp only [e2, e3, e4, hg0c]
  push_cast
  ring

/-- `E_{4,1,1} = 1/240 + q + 9q² + …` is the normalised `E₄`: constant term `-B₄/8 = 1/240` and
`a₂ = σ₃(2) = 9`.
Catalogue: nt-def-eisenstein-series-e-k-q-attached-to-a-pair-of-dirichlet-char. -/
theorem EisensteinSeries.charPairQExpansion_four_levelOne :
    coeff 0 (charPairQExpansion 4 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)) =
      1 / 240 ∧
    coeff 2 (charPairQExpansion 4 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)) =
      9 := by
  have h2 : Nat.divisors 2 = {1, 2} := by decide
  refine ⟨?_, ?_⟩
  · rw [charPairQExpansion, coeff_mk, if_pos rfl, if_pos rfl,
      DirichletCharacter.bernoulli_one_levelOne, bernoulli'_four]
    norm_num
  · rw [charPairQExpansion, coeff_mk, if_neg (by norm_num), h2, Finset.sum_pair (by norm_num)]
    norm_num [one_apply_levelOne]

/-- `E_{3,χ₄,1}` has constant term `0` (`L = 4 ≠ 1`) and `a₃ = χ₄(3) + 3² χ₄(1) = 8`: the
character `χ` is read on `m/n`, `ψ` on `n`.
Catalogue: nt-def-eisenstein-series-e-k-q-attached-to-a-pair-of-dirichlet-char. -/
theorem EisensteinSeries.charPairQExpansion_three_chi4_one :
    coeff 0 (charPairQExpansion 3 chi4C (1 : DirichletCharacter ℂ 1)) = 0 ∧
    coeff 3 (charPairQExpansion 3 chi4C (1 : DirichletCharacter ℂ 1)) = 8 := by
  have h3 : Nat.divisors 3 = {1, 3} := by decide
  refine ⟨?_, ?_⟩
  · rw [charPairQExpansion, coeff_mk, if_pos rfl, if_neg (by norm_num)]
  · rw [charPairQExpansion, coeff_mk, if_neg (by norm_num), h3, Finset.sum_pair (by norm_num)]
    norm_num [one_apply_levelOne, chi4C_three]

/-- `E_{1,1,χ₄} = 1/4 + q + q² + …` (`θ²/4`): constant term `-B_{1,χ₄}/2 = 1/4`.
Catalogue: nt-def-eisenstein-series-e-k-q-attached-to-a-pair-of-dirichlet-char. -/
theorem EisensteinSeries.charPairQExpansion_one_one_chi4 :
    coeff 0 (charPairQExpansion 1 (1 : DirichletCharacter ℂ 1) chi4C) = 1 / 4 := by
  rw [charPairQExpansion, coeff_mk, if_pos rfl, if_pos rfl, DirichletCharacter.bernoulli_one_chi4]
  norm_num

lemma slash_eq_self_levelOne {k : ℤ} (f : ModularForm (Gamma1 1) k) (γ : SL(2, ℤ)) :
    ⇑f ∣[k] γ = ⇑f := by
  rw [SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _
    ((Gamma1_mem 1 γ).2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩))

/-- At level `1`, `E_k(Γ₁(1))` is `E_k(1, 1)`.
Catalogue: nt-def-eisenstein-subspace. -/
theorem ModularForm.eisensteinSubspace_levelOne (k : ℤ) :
    eisensteinSubspace 1 k = eisensteinWithCharacter 1 k 1 := by
  have hM : withCharacter 1 k (1 : DirichletCharacter ℂ 1) = ⊤ := by
    refine eq_top_iff.2 fun f _ γ _ ↦ ?_
    rw [slash_eq_self_levelOne, DirichletCharacter.onSL2, one_apply_levelOne, one_smul]
  have hS : cuspFormsWithCharacter 1 k (1 : DirichletCharacter ℂ 1) =
      cuspFormSubmodule (Gamma1 1) k := by
    rw [cuspFormsWithCharacter, hM, top_inf_eq]
  unfold eisensteinSubspace eisensteinWithCharacter
  congr 1
  ext W
  simp only [Set.mem_ofPred_eq, hS, hM]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h n f hf ↦ ?_, fun h ↦ ?_⟩
  · exact h.2 1 n f (Submodule.mem_inf.2 ⟨hf, hM ▸ Submodule.mem_top⟩)
  · refine ⟨fun γ _ f hf ↦ ⟨f, hf, (slash_eq_self_levelOne f γ).symm⟩, fun ε n f hf ↦ ?_⟩
    rw [Subsingleton.elim ε 1]
    exact h n f (Submodule.mem_inf.1 hf).1

lemma one_not_mem_cuspFormSubmodule (N : ℕ) :
    (1 : ModularForm (Gamma1 N) 0) ∉ cuspFormSubmodule (Gamma1 N) 0 := by
  rintro ⟨g, hg⟩
  have h1 : (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have h0 := CuspFormClass.qExpansion_coeff_zero g one_pos h1
  have hg' : ⇑g = (1 : ℍ → ℂ) := by
    ext τ
    simpa using congrArg (fun f : ModularForm _ 0 ↦ f τ) hg
  rw [hg', qExpansion_one] at h0
  simp at h0

/-- `1 ∈ E₀(Γ₁(N))` for `N ≥ 1`: weight-`0` forms are constant, so `S₀(Γ₁(N)) = 0` and all of
`M₀(Γ₁(N)) = ℂ · 1` is the `𝕋`-stable complement.
Catalogue: nt-def-eisenstein-subspace. -/
theorem ModularForm.one_mem_eisensteinSubspace (N : ℕ) [NeZero N] :
    (1 : ModularForm (Gamma1 N) 0) ∈ eisensteinSubspace N 0 := by
  have hconst (f : ModularForm (Gamma1 N) 0) : ∃ c : ℂ, f = c • 1 := by
    obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero f
    refine ⟨c, ?_⟩
    ext τ
    rw [hc, FunLike.coe_smul, ModularForm.one_coe_eq_one, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one, Function.const_apply]
  have hS : cuspFormSubmodule (Gamma1 N) 0 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
    obtain ⟨c, rfl⟩ := hconst f
    by_contra hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hc (zero_smul ℂ _)
    refine one_not_mem_cuspFormSubmodule N ?_
    have := Submodule.smul_mem _ c⁻¹ hf
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  have htop : (⊤ : Submodule ℂ (ModularForm (Gamma1 N) 0)) ≤ eisensteinSubspace N 0 := by
    refine le_sSup ⟨by rw [hS, inf_bot_eq], top_sup_eq _, ?_, ?_⟩
    · intro γ _ f _
      obtain ⟨c, rfl⟩ := hconst f
      refine ⟨c • 1, Submodule.mem_top, ?_⟩
      rw [FunLike.coe_smul, ModularForm.one_coe_eq_one, SL_smul_slash, is_invariant_one]
    · intro ε n f _
      obtain ⟨c, rfl⟩ := hconst f
      set F := heckeOperatorChar ε 0 n ⇑(c • 1 : ModularForm (Gamma1 N) 0)
      have hT (τ : ℍ) : F τ = F I := by
        simp only [F, heckeOperatorChar, Finset.sum_apply, Pi.smul_apply, slash_apply,
          FunLike.coe_smul, ModularForm.one_coe_eq_one, Pi.one_apply, neg_zero, zpow_zero, mul_one]
      refine ⟨F I • 1, Submodule.mem_top, ?_⟩
      ext τ
      rw [FunLike.coe_smul, ModularForm.one_coe_eq_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one, hT τ]
  exact htop Submodule.mem_top

/-- At level `1`, weight `3`, Algorithm 5.11 outputs nothing: the trivial character is even.
Catalogue: nt-con-algorithm-5-11-enumerating-eisenstein-series. -/
theorem EisensteinSeries.eisensteinBasisParams_levelOne_three :
    eisensteinBasisParams 3 (1 : DirichletCharacter ℂ 1) = ∅ := by
  rw [eisensteinBasisParams, if_pos]
  rw [one_apply_levelOne]
  norm_num

/-- At level `1`, weight `2`, Algorithm 5.11 outputs nothing (`E₂(SL(2, ℤ)) = 0`): step (1) runs
over the divisors `t ≠ 1` of `1`.
Catalogue: nt-con-algorithm-5-11-enumerating-eisenstein-series. -/
theorem EisensteinSeries.eisensteinBasisParams_levelOne_two :
    eisensteinBasisParams 2 (1 : DirichletCharacter ℂ 1) = ∅ := by
  rw [eisensteinBasisParams, if_neg (by simp [one_apply_levelOne])]
  exact Set.eq_empty_iff_forall_notMem.2 fun p hp ↦ hp.2.1 ⟨rfl, rfl, Prod.ext (Subsingleton.elim _ _)
    (PNat.coe_eq_one_iff.mp (Nat.dvd_one.mp (dvd_of_mul_left_dvd hp.1)))⟩

/-- At level `1`, weight `4`, Algorithm 5.11 has the single parameter `(χ, t) = (1, 1)`.
Catalogue: nt-con-algorithm-5-11-enumerating-eisenstein-series. -/
theorem EisensteinSeries.eisensteinBasisParams_levelOne_four :
    eisensteinBasisParams 4 (1 : DirichletCharacter ℂ 1) = {(1, 1)} := by
  rw [eisensteinBasisParams, if_neg (by
    rw [one_apply_levelOne]
    norm_num)]
  ext ⟨χ, t⟩
  obtain rfl : χ = 1 := Subsingleton.elim _ _
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, true_and, inv_one, mul_one,
    DirichletCharacter.conductor_one, one_mul]
  exact ⟨fun h ↦ PNat.coe_eq_one_iff.mp (Nat.dvd_one.mp h.1),
    fun h ↦ ⟨by rw [h, PNat.one_coe], fun h4 ↦ absurd h4.1 (by norm_num),
      fun h1 ↦ absurd h1 (by norm_num)⟩⟩

/-- At level `1`, weight `4`, the output series mod `q²` is `1/240 + q`, i.e. `E₄ mod q²`.
Catalogue: nt-con-algorithm-5-11-enumerating-eisenstein-series. -/
theorem EisensteinSeries.eisensteinBasisSeries_levelOne_four :
    (eisensteinBasisSeries 4 2 (1 : DirichletCharacter ℂ 1) (1, 1)).coeff 0 = 1 / 240 ∧
    (eisensteinBasisSeries 4 2 (1 : DirichletCharacter ℂ 1) (1, 1)).coeff 1 = 1 ∧
    (eisensteinBasisSeries 4 2 (1 : DirichletCharacter ℂ 1) (1, 1)).coeff 2 = 0 := by
  have hc : (1 : DirichletCharacter ℂ 1).conductor = 1 := DirichletCharacter.conductor_one
  have hc' : ((1 : DirichletCharacter ℂ 1) * (1 : DirichletCharacter ℂ 1)⁻¹).conductor = 1 := by
    rw [inv_one, mul_one, hc]
  have hE : eisensteinBasisSeries 4 2 (1 : DirichletCharacter ℂ 1) (1, 1) =
      trunc 2 (charPairQExpansion 4 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)) := by
    simp only [eisensteinBasisSeries]
    rw [if_neg (show ¬(4 = 2 ∧ True ∧ True) from fun h ↦ absurd h.1 (by norm_num)),
      charPairQExpansion_of_level_eq_one hc hc' 4]
    congr 1
    exact expand_one_apply _
  rw [hE]
  simp only [PowerSeries.coeff_trunc]
  refine ⟨?_, ?_, ?_⟩
  · rw [if_pos (by norm_num : (0 : ℕ) < 2)]
    exact charPairQExpansion_four_levelOne.1
  · rw [if_pos (by norm_num : (1 : ℕ) < 2), charPairQExpansion, coeff_mk, if_neg one_ne_zero,
      Nat.divisors_one, Finset.sum_singleton]
    norm_num [one_apply_levelOne]
  · exact if_neg (by norm_num)

lemma mem_eisensteinBasisParams_one {N : ℕ} {ε : DirichletCharacter ℂ N}
    {p : DirichletCharacter ℂ N × ℕ+} : p ∈ eisensteinBasisParams 1 ε ↔
      ε.Odd ∧ p.1.conductor * (ε * p.1⁻¹).conductor * p.2 ∣ N ∧ p.1.Even := by
  rw [eisensteinBasisParams, pow_one]
  split_ifs with h
  · exact ⟨fun h' ↦ h'.elim, fun h' ↦ (h h'.1).elim⟩
  · simpa using fun _ _ ↦ show ε.Odd from not_not.1 h

lemma xor_even {N : ℕ} {χ ψ : DirichletCharacter ℂ N} (h : (χ * ψ).Odd) : Xor χ.Even ψ.Even := by
  have h' : χ (-1) * ψ (-1) = -1 := (MulChar.mul_apply ..).symm.trans h
  rcases χ.even_or_odd with he | ho
  · refine Or.inl ⟨he, fun he' ↦ ?_⟩
    rw [he, he'] at h'
    norm_num at h'
  · refine Or.inr ⟨?_, fun he ↦ absurd (he.symm.trans ho) (by norm_num)⟩
    rwa [ho, neg_mul, one_mul, neg_inj] at h'

/-- In weight `1` the list has exactly one of `(χ, t)` and `(ψ, t)`, where `ψ = ε/χ` for the odd
character `ε`.
Catalogue: nt-con-algorithm-5-11-enumerating-eisenstein-series. -/
theorem EisensteinSeries.xor_mem_eisensteinBasisParams_one {N : ℕ} {ε : DirichletCharacter ℂ N}
    (hε : ε.Odd) (χ : DirichletCharacter ℂ N) (t : ℕ+)
    (h : χ.conductor * (ε * χ⁻¹).conductor * t ∣ N) :
    Xor ((χ, t) ∈ eisensteinBasisParams 1 ε) ((ε * χ⁻¹, t) ∈ eisensteinBasisParams 1 ε) := by
  have hψ : ε * (ε * χ⁻¹)⁻¹ = χ := by rw [mul_inv, inv_inv, mul_inv_cancel_left]
  have hx : Xor χ.Even (ε * χ⁻¹).Even :=
    xor_even (by rwa [mul_comm ε, mul_inv_cancel_left])
  simpa [mem_eisensteinBasisParams_one, hψ, h, hε, mul_comm (ε * χ⁻¹).conductor] using hx

/-- In weight `1` the character `ψ = ε/χ` of a parameter is odd. So it is not trivial, and equation
(5.3.1) gives the constant term of a modular form.
Catalogue: nt-con-algorithm-5-11-enumerating-eisenstein-series. -/
theorem EisensteinSeries.odd_of_mem_eisensteinBasisParams_one {N : ℕ} {ε : DirichletCharacter ℂ N}
    {p : DirichletCharacter ℂ N × ℕ+} (h : p ∈ eisensteinBasisParams 1 ε) :
    (ε * p.1⁻¹).Odd := by
  obtain ⟨hε, -, hp⟩ := mem_eisensteinBasisParams_one.1 h
  have hx : Xor p.1.Even (ε * p.1⁻¹).Even :=
    xor_even (by rwa [mul_comm ε, mul_inv_cancel_left])
  exact (ε * p.1⁻¹).even_or_odd.resolve_left (hx.resolve_right fun h' ↦ h'.2 hp).2

/-- The units mod `3` are `1` and `2`. -/
lemma units_three (a : (ZMod 3)ˣ) : (a : ZMod 3) = 1 ∨ (a : ZMod 3) = 2 := by
  revert a; decide

/-- A nontrivial character mod `3` is `-1` at `2`. -/
lemma apply_two_of_ne_one {χ : DirichletCharacter ℂ 3} (h : χ ≠ 1) : χ 2 = -1 := by
  have h4 : χ 2 * χ 2 = 1 := by rw [← map_mul, show (2 * 2 : ZMod 3) = 1 by decide, map_one]
  refine (mul_self_eq_one_iff.1 h4).resolve_left fun h2 ↦ h (MulChar.ext fun a ↦ ?_)
  rcases units_three a with ha | ha <;> rw [ha, MulChar.one_apply (by decide)]
  exacts [map_one χ, h2]

/-- The nontrivial character mod `3`. -/
def chi3C : DirichletCharacter ℂ 3 :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

lemma chi3C_ne_one : chi3C ≠ 1 := fun h ↦ by
  have h2 := congr($h 2)
  rw [MulChar.one_apply (by decide), chi3C, MulChar.ringHomComp_apply,
    show quadraticChar (ZMod 3) 2 = -1 by decide] at h2
  norm_num at h2

lemma eq_chi3C {χ : DirichletCharacter ℂ 3} (h : χ ≠ 1) : χ = chi3C :=
  MulChar.ext fun a ↦ by
    rcases units_three a with ha | ha
    · rw [ha, map_one, map_one]
    · rw [ha, apply_two_of_ne_one h, apply_two_of_ne_one chi3C_ne_one]

lemma conductor_eq_three {χ : DirichletCharacter ℂ 3} (h : χ ≠ 1) : χ.conductor = 3 :=
  ((Nat.dvd_prime Nat.prime_three).1 χ.conductor_dvd_level).resolve_left fun h1 ↦
    h (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h1)

/-- At level `9`, weight `2`, trivial character, Algorithm 5.11 has three parameters: `(1, 3)`,
`(1, 9)` and `(χ, 1)`, `χ` of conductor `3`. The dimension of `E₂(Γ₀(9))` is `3`, one less than the
number of cusps.
Catalogue: nt-con-algorithm-5-11-enumerating-eisenstein-series. -/
theorem EisensteinSeries.ncard_eisensteinBasisParams_nine_two :
    (eisensteinBasisParams 2 (1 : DirichletCharacter ℂ 9)).ncard = 3 := by
  have h3 : 3 ∣ 9 := by norm_num
  have d9 {c : ℕ} (h : c ∣ 9) : c = 1 ∨ c = 3 ∨ c = 9 := by
    have := Nat.mem_divisors.2 ⟨h, by norm_num⟩
    rwa [show Nat.divisors 9 = {1, 3, 9} by decide, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at this
  set χ := DirichletCharacter.changeLevel h3 chi3C
  have hχ : χ.conductor = 3 :=
    (DirichletCharacter.conductor_changeLevel _ h3).trans (conductor_eq_three chi3C_ne_one)
  have hχ1 : χ ≠ 1 := fun h ↦ by
    rw [h, DirichletCharacter.conductor_one] at hχ
    norm_num at hχ
  refine Set.ncard_eq_three.2 ⟨(1, 3), (1, 9), (χ, 1), by simp, by simp, by simp, ?_⟩
  rw [eisensteinBasisParams, if_neg (by simp [MulChar.one_apply])]
  ext ⟨ψ, t⟩
  simp only [one_mul, DirichletCharacter.conductor_inv, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Prod.mk.injEq, Set.mem_singleton_iff, true_and]
  constructor
  · rintro ⟨h, h1, -⟩
    rcases d9 ψ.conductor_dvd_level with hc | hc | hc <;> rw [hc] at h
    · obtain rfl := DirichletCharacter.eq_one_iff_conductor_eq_one.2 hc
      rcases d9 (dvd_of_mul_left_dvd h) with ht | ht | ht
      · exact absurd ⟨rfl, PNat.coe_eq_one_iff.1 ht⟩ h1
      · exact Or.inl ⟨rfl, PNat.eq ht⟩
      · exact Or.inr (Or.inl ⟨rfl, PNat.eq ht⟩)
    · obtain ⟨_, ψ', rfl⟩ := (ψ.mem_conductorSet_iff_conductor_dvd h3).2 hc.dvd
      have hψ' : ψ' ≠ 1 := fun h' ↦ by
        rw [h', map_one, DirichletCharacter.conductor_one] at hc
        norm_num at hc
      refine Or.inr (Or.inr ⟨by rw [eq_chi3C hψ'], PNat.coe_eq_one_iff.1 (Nat.dvd_one.1 ?_)⟩)
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 9) h
    · exact absurd (Nat.le_of_dvd (by norm_num) (dvd_of_mul_right_dvd h)) (by norm_num)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by rw [DirichletCharacter.conductor_one]; decide, by simp⟩
    · exact ⟨by rw [DirichletCharacter.conductor_one]; decide, by simp⟩
    · exact ⟨by rw [hχ]; decide, fun h ↦ hχ1 h.1, by simp⟩

/-- At level `3`, weight `1`, odd character, Algorithm 5.11 has the single parameter `(1, 1)`.
Catalogue: nt-con-algorithm-5-11-enumerating-eisenstein-series. -/
theorem EisensteinSeries.eisensteinBasisParams_three_one :
    eisensteinBasisParams 1 chi3C = {(1, 1)} := by
  have h2 : (-1 : ZMod 3) = 2 := by decide
  ext ⟨χ, t⟩
  rw [mem_eisensteinBasisParams_one, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, h, he⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hχ : χ = 1 := by
      by_contra hχ
      have := (congrArg χ h2).symm.trans he
      rw [apply_two_of_ne_one hχ] at this
      norm_num at this
    subst hχ
    rw [DirichletCharacter.conductor_one, one_mul, inv_one, mul_one,
      conductor_eq_three chi3C_ne_one] at h
    exact Prod.ext rfl (PNat.coe_eq_one_iff.1 (Nat.dvd_one.1
      (Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 3) h)))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨(congrArg chi3C h2).trans (apply_two_of_ne_one chi3C_ne_one), ?_,
      MulChar.one_apply (by decide)⟩
    rw [DirichletCharacter.conductor_one, one_mul, inv_one, mul_one,
      conductor_eq_three chi3C_ne_one]
    decide

/-- The primitive character of a character of conductor `3` is `-1` at `2`. -/
lemma primitiveCharacter_two {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ.conductor = 3) :
    χ.primitiveCharacter 2 = -1 := by
  have h := χ.primitiveCharacter_isPrimitive
  generalize χ.primitiveCharacter = ψ at h
  revert ψ
  rw [hχ]
  refine fun ψ h ↦ apply_two_of_ne_one fun h1 ↦ ?_
  rw [h1, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at h
  norm_num at h

/-- `B_{1,χ} = -1/3` for the nontrivial character `χ` mod `3`. -/
lemma bernoulli_one_of_apply_two {M : ℕ} (hM : M = 3) (χ : DirichletCharacter ℂ M)
    (h2 : χ 2 = -1) : χ.bernoulli 1 = -1 / 3 := by
  subst hM
  have h3 : χ (3 : ZMod 3) = 0 := MulChar.map_nonunit _ (by decide)
  rw [DirichletCharacter.bernoulli, coeff_mul, Finset.Nat.antidiagonal_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [coeff_exp, map_one χ, h2, h3, coeff_rescale]

/-- At level `3`, weight `1`, the output series is `1/6 + q + 0 q² + …`: the theta series
`1 + 6q + 0 q² + …` of the hexagonal lattice, divided by `6`.
Catalogue: nt-con-algorithm-5-11-enumerating-eisenstein-series. -/
theorem EisensteinSeries.eisensteinBasisSeries_three_one :
    (eisensteinBasisSeries 1 3 chi3C (1, 1)).coeff 0 = 1 / 6 ∧
    (eisensteinBasisSeries 1 3 chi3C (1, 1)).coeff 1 = 1 ∧
    (eisensteinBasisSeries 1 3 chi3C (1, 1)).coeff 2 = 0 := by
  have hψ : (chi3C * (1 : DirichletCharacter ℂ 3)⁻¹).conductor = 3 := by
    rw [inv_one, mul_one, conductor_eq_three chi3C_ne_one]
  have h2 : Nat.divisors 2 = {1, 2} := by decide
  have h1 (a : ZMod (1 : DirichletCharacter ℂ 3).conductor) :
      (1 : DirichletCharacter ℂ 3).primitiveCharacter a = 1 := by
    generalize (1 : DirichletCharacter ℂ 3).primitiveCharacter = φ
    revert a φ
    rw [DirichletCharacter.conductor_one]
    exact fun a φ ↦ by rw [Subsingleton.elim φ 1, one_apply_levelOne]
  rw [eisensteinBasisSeries, if_neg (fun h ↦ absurd h.1 (by norm_num))]
  simp only [PowerSeries.coeff_trunc, PNat.one_coe, expand_one_apply, charPairQExpansion, coeff_mk]
  refine ⟨?_, by simp, ?_⟩
  · rw [if_pos (by norm_num), if_pos trivial, if_pos DirichletCharacter.conductor_one,
      bernoulli_one_of_apply_two hψ _ (primitiveCharacter_two hψ)]
    norm_num
  · rw [if_pos (by norm_num), if_neg (by norm_num), h2, Finset.sum_pair (by norm_num)]
    norm_num [h1, primitiveCharacter_two hψ]

/-- At level `9`, weight `2`, the series of a `χ` of conductor `3` is `q - 3q² + …`, the twist
`Σ χ(m) σ₁(m) q^m` of `E₂`.
Catalogue: nt-con-algorithm-5-11-enumerating-eisenstein-series. -/
theorem EisensteinSeries.eisensteinBasisSeries_nine_two (χ : DirichletCharacter ℂ 9)
    (hχ : χ.conductor = 3) :
    (eisensteinBasisSeries 2 3 1 (χ, 1)).coeff 0 = 0 ∧
    (eisensteinBasisSeries 2 3 1 (χ, 1)).coeff 1 = 1 ∧
    (eisensteinBasisSeries 2 3 1 (χ, 1)).coeff 2 = -3 := by
  have hχ1 : χ ≠ 1 := fun h ↦ by
    rw [h, DirichletCharacter.conductor_one] at hχ
    norm_num at hχ
  have h2 : Nat.divisors 2 = {1, 2} := by decide
  have hψ : (1 * χ⁻¹).conductor = 3 := by rw [one_mul, DirichletCharacter.conductor_inv, hχ]
  rw [eisensteinBasisSeries, if_neg (fun h ↦ hχ1 h.2.2)]
  simp only [PowerSeries.coeff_trunc, PNat.one_coe, expand_one_apply, charPairQExpansion, coeff_mk]
  refine ⟨by simp [hχ], by simp, ?_⟩
  rw [if_pos (by norm_num), if_neg (by norm_num), h2, Finset.sum_pair (by norm_num)]
  norm_num [primitiveCharacter_two hχ, primitiveCharacter_two hψ]

/-- At level `9`, weight `2`, the series of `(1, 3)` is `E₂(q) - 3E₂(q³) = 1/12 + q + 3q² + q³ + …`.
Catalogue: nt-con-algorithm-5-11-enumerating-eisenstein-series. -/
theorem EisensteinSeries.eisensteinBasisSeries_nine_two_one :
    (eisensteinBasisSeries 2 4 (1 : DirichletCharacter ℂ 9) (1, 3)).coeff 0 = 1 / 12 ∧
    (eisensteinBasisSeries 2 4 (1 : DirichletCharacter ℂ 9) (1, 3)).coeff 3 = 1 := by
  have h3 : Nat.divisors 3 = {1, 3} := by decide
  set E₂ := charPairQExpansion 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) with hE
  have e0 : coeff 0 E₂ = -1 / 24 := by
    rw [hE, charPairQExpansion, coeff_mk, if_pos rfl, if_pos rfl,
      DirichletCharacter.bernoulli_one_levelOne, bernoulli'_two]
    norm_num
  have e1 : coeff 1 E₂ = 1 := by
    rw [hE, charPairQExpansion, coeff_mk, if_neg one_ne_zero, Nat.divisors_one,
      Finset.sum_singleton]
    norm_num [one_apply_levelOne]
  have e3 : coeff 3 E₂ = 4 := by
    rw [hE, charPairQExpansion, coeff_mk, if_neg (by norm_num), h3, Finset.sum_pair (by norm_num)]
    norm_num [one_apply_levelOne]
  rw [eisensteinBasisSeries, if_pos ⟨rfl, rfl, rfl⟩]
  simp only [PowerSeries.coeff_trunc, map_sub, coeff_smul, Polynomial.coeff_sub, coeff_expand, ← hE]
  norm_num [e0, e1, e3]

end
