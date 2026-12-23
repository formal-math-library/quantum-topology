/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean
  Copyright (c) 2025 Chris Birkbeck. Authors: Chris Birkbeck
-/
import Canon.NumberTheory.ModularForms.LevelOne.Miller
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

open Filter Topology UpperHalfPlane CongruenceSubgroup SlashInvariantForm EisensteinSeries
  ModularForm
open scoped MatrixGroups Real Manifold ArithmeticFunction.sigma

noncomputable section

namespace MillerSanity

/-- The trivial subgroup `{1}` of `SL(2, ℝ)`, as a subgroup of `GL(2, ℝ)`. -/
abbrev trivialGL : Subgroup (GL (Fin 2) ℝ) :=
  (⊥ : Subgroup SL(2, ℝ)).map Matrix.SpecialLinearGroup.toGL

private lemma not_isCusp_bot (c : OnePoint ℝ) : ¬ IsCusp c (⊥ : Subgroup (GL (Fin 2) ℝ)) := by
  rintro ⟨g, hg, hpar, -⟩
  rw [Subgroup.mem_bot] at hg
  subst hg
  exact hpar.1 ⟨1, by simp⟩

/-- The constant `1` as a modular form of weight `k` for `{1}` (which has no cusps). -/
def constOne (k : ℤ) : ModularForm trivialGL k where
  toFun := fun _ => 1
  slash_action_eq' := fun γ hγ => by
    simp only [trivialGL, Subgroup.map_bot, Subgroup.mem_bot] at hγ
    subst hγ
    exact SlashAction.slash_one _ _
  holo' := mdifferentiable_const
  bdd_at_cusps' := fun hc => by
    simp only [trivialGL, Subgroup.map_bot] at hc
    exact (not_isCusp_bot _ hc).elim

private lemma bernoulli_four' : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]

private lemma bernoulli_six' : bernoulli 6 = 1 / 42 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bernoulli'_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by norm_num), Nat.choose]
  norm_num

private lemma nonnormalizedG_eq {k : ℕ} (hk : 3 ≤ k) (z : ℍ) :
    nonnormalizedG k z = 2 * riemannZeta k * E hk z := by
  have h0 : eisSummand k 0 z = 0 := by
    simp only [eisSummand, Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
    exact zero_zpow _ (by omega)
  have hsupp : Function.support (fun v : Fin 2 → ℤ => eisSummand k v z) ⊆ ({0}ᶜ : Set _) := by
    intro v hv hv0
    exact hv ((Set.mem_singleton_iff.mp hv0) ▸ h0)
  rw [nonnormalizedG, tsum_subtype_eq_of_support_subset hsupp,
    tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk z,
    show E hk z = (1 / 2 : ℂ) • eisensteinSeriesSIF (N := 1) 0 k z from rfl,
    eisensteinSeriesSIF_apply, smul_eq_mul]
  ring

/-- Every element of Milne's `M(Γ)` has zero components in negative and in odd weight. -/
theorem evenWeightRing_apply_eq_zero {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetPlusMinusOne]
    {x : GradedRing Γ} (hx : x ∈ evenWeightRing Γ) (k : ℤ) (hk : k < 0 ∨ Odd k) : x k = 0 := by
  classical
  induction hx using Subring.closure_induction generalizing k with
  | mem x hx =>
    obtain ⟨n, f, rfl⟩ := Set.mem_iUnion.1 hx
    refine DirectSum.of_eq_of_ne _ _ _ ?_
    rintro rfl
    rcases hk with h | h
    · omega
    · exact (Int.not_even_iff_odd.2 h) ⟨n, by ring⟩
  | zero => exact DirectSum.zero_apply _
  | one =>
    rw [DirectSum.one_def]
    refine DirectSum.of_eq_of_ne _ _ _ ?_
    rintro rfl
    rcases hk with h | h
    · omega
    · exact (Int.not_even_iff_odd.2 h) ⟨0, rfl⟩
  | add x y _ _ hx hy => rw [DirectSum.add_apply, hx k hk, hy k hk, add_zero]
  | neg x _ hx => rw [DFinsupp.neg_apply, hx k hk, neg_zero]
  | mul x y _ _ hx hy =>
    rw [DirectSum.mul_eq_sum_support_ghas_mul, DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [Finset.mem_product, DFinsupp.mem_support_iff, DFinsupp.mem_support_iff] at hij
    refine DirectSum.of_eq_of_ne _ _ _ ?_
    intro hsum
    have h1 : ¬ (ij.1 < 0 ∨ Odd ij.1) := fun h => hij.1 (hx ij.1 h)
    have h2 : ¬ (ij.2 < 0 ∨ Odd ij.2) := fun h => hij.2 (hy ij.2 h)
    rw [not_or, Int.not_odd_iff_even] at h1 h2
    subst hsum
    rcases hk with h | h
    · omega
    · exact (Int.not_odd_iff_even.2 (h1.2.add h2.2)) h

/-- `E₄`, of weight `4 = 2 · 2`, lies in Milne's `M(SL(2, ℤ))`. -/
theorem of_E₄_mem_evenWeightRing :
    DirectSum.of (ModularForm 𝒮ℒ) 4 E₄ ∈ evenWeightRing 𝒮ℒ :=
  Subring.subset_closure (Set.mem_iUnion.2 ⟨2, E₄, rfl⟩)

/-- The nonzero constant of odd weight `1` on `{1}` is not in Milne's `M({1})`. -/
theorem of_weight_one_not_mem_evenWeightRing :
    DirectSum.of (ModularForm trivialGL) 1 (constOne 1) ∉ evenWeightRing trivialGL := by
  intro h
  have h0 := evenWeightRing_apply_eq_zero h 1 (Or.inr odd_one)
  rw [DirectSum.of_eq_same] at h0
  have h1 := congrArg (fun f : ModularForm trivialGL 1 => f UpperHalfPlane.I) h0
  exact one_ne_zero h1

/-- The nonzero constant of negative even weight `-2` on `{1}` is not in Milne's `M({1})`. -/
theorem of_weight_neg_two_not_mem_evenWeightRing :
    DirectSum.of (ModularForm trivialGL) (-2) (constOne (-2)) ∉ evenWeightRing trivialGL := by
  intro h
  have h0 := evenWeightRing_apply_eq_zero h (-2) (Or.inl (by norm_num))
  rw [DirectSum.of_eq_same] at h0
  have h1 := congrArg (fun f : ModularForm trivialGL (-2) => f UpperHalfPlane.I) h0
  exact one_ne_zero h1

private lemma mem_integralSubmodule_iff {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    f ∈ integralSubmodule k ↔
      ∃ p : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℂ) p = qExpansion 1 f :=
  Iff.rfl

/-- `E₄ = 1 + 240 Σ σ₃(n) qⁿ` has integral `q`-expansion. -/
theorem E₄_mem_integralSubmodule : E₄ ∈ integralSubmodule 4 := by
  rw [mem_integralSubmodule_iff]
  refine ⟨PowerSeries.mk fun m => if m = 0 then 1 else 240 * (σ 3 m : ℤ), ?_⟩
  ext m
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk,
    E_qExpansion_coeff (by norm_num) ⟨2, rfl⟩ m, bernoulli_four']
  split_ifs <;> push_cast <;> norm_num

/-- `E₆ = 1 - 504 Σ σ₅(n) qⁿ` has integral (negative) `q`-expansion coefficients. -/
theorem E₆_mem_integralSubmodule : E₆ ∈ integralSubmodule 6 := by
  rw [mem_integralSubmodule_iff]
  refine ⟨PowerSeries.mk fun m => if m = 0 then 1 else -504 * (σ 5 m : ℤ), ?_⟩
  ext m
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk,
    E_qExpansion_coeff (by norm_num) ⟨3, rfl⟩ m, bernoulli_six']
  split_ifs <;> push_cast <;> norm_num

/-- `½ E₄` (constant term `½`) does not have integral `q`-expansion. -/
theorem half_smul_E₄_not_mem_integralSubmodule : (1 / 2 : ℂ) • E₄ ∉ integralSubmodule 4 := by
  rw [mem_integralSubmodule_iff]
  rintro ⟨p, hp⟩
  have hs : (⇑((1 / 2 : ℂ) • E₄) : ℍ → ℂ) = (1 / 2 : ℂ) • ⇑E₄ := rfl
  rw [hs, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL] at hp
  have h0 := congrArg (fun s : PowerSeries ℂ => s.coeff 0) hp
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_smul, eq_intCast, smul_eq_mul] at h0
  rw [E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩, mul_one] at h0
  have h2 : ((2 * p.coeff 0 : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; rw [h0]; norm_num
  have h3 : 2 * p.coeff 0 = 1 := Int.cast_injective h2
  omega

/-- `γ₄(4) = 1/4`, `γ₄(6) = -1/4`, `γ₄(3) = 0`, `γ₄(-2) = -1/4`. -/
theorem cohenOesterleGammaFour_values :
    cohenOesterleGammaFour 4 = 1 / 4 ∧ cohenOesterleGammaFour 6 = -1 / 4 ∧
      cohenOesterleGammaFour 3 = 0 ∧ cohenOesterleGammaFour (-2) = -1 / 4 := by
  norm_num [cohenOesterleGammaFour, Int.odd_iff]

/-- `γ₃(3) = 1/3`, `γ₃(2) = -1/3`, `γ₃(4) = 0`, `γ₃(-1) = -1/3`. -/
theorem cohenOesterleGammaThree_values :
    cohenOesterleGammaThree 3 = 1 / 3 ∧ cohenOesterleGammaThree 2 = -1 / 3 ∧
      cohenOesterleGammaThree 4 = 0 ∧ cohenOesterleGammaThree (-1) = -1 / 3 := by
  norm_num [cohenOesterleGammaThree]

/-- Level one, `k ∈ {4, 6, 8, 10, 12}`: the Cohen–Oesterlé value
`(k - 1)/12 - 1/2 + γ₄(k) + γ₃(k)` is `dim S_k` (Mathlib's dimension formula). -/
theorem cohenOesterle_levelOne_eq_finrank (k : ℤ) (hk : k ∈ ({4, 6, 8, 10, 12} : Finset ℤ)) :
    ((k : ℚ) - 1) / 12 - 1 / 2 + cohenOesterleGammaFour k + cohenOesterleGammaThree k =
      Module.finrank ℂ (CuspForm 𝒮ℒ k) := by
  have h12 : Module.finrank ℂ (CuspForm 𝒮ℒ 12) = 1 :=
    Module.finrank_eq_of_rank_eq (by rw [CuspForm.rank_eq_one_of_weight_eq_twelve, Nat.cast_one])
  have hlt : ∀ w : ℤ, w < 12 → Module.finrank ℂ (CuspForm 𝒮ℒ w) = 0 := fun w hw =>
    Module.finrank_eq_of_rank_eq (by
      rw [CuspForm.rank_eq_zero_of_weight_lt_twelve hw, Nat.cast_zero])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  all_goals first | rw [h12] | rw [hlt _ (by norm_num)]
  all_goals norm_num [cohenOesterleGammaFour, cohenOesterleGammaThree, Int.odd_iff]

/-- Weight `4`, precision `q²`: the output is `E₄ = 1/240 + q + O(q²)` in Stein's normalisation. -/
theorem millerBasisAlgorithm_four :
    millerBasisAlgorithm 2 4 = [Polynomial.C (1 / 240) + Polynomial.X] := by
  rw [millerBasisAlgorithm, if_neg (by norm_num), if_neg (by norm_num [Int.odd_iff])]
  have hl : (List.range ((4 : ℤ).toNat / 6 + 1)).filter (fun b ↦ 4 ∣ (4 : ℤ).toNat - 6 * b) =
      [0] := by decide
  have he : (4 : ℤ).toNat = 4 := rfl
  rw [hl]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, he]
  ext m
  rcases m with _ | _ | m <;>
    norm_num [PowerSeries.coeff_trunc, Polynomial.coeff_X, bernoulli_four',
      ArithmeticFunction.sigma_apply]

/-- Weight `12`: the output has `dim M₁₂ = 2` elements (`E₄³`, `E₆²`), at every precision. -/
theorem millerBasisAlgorithm_twelve_length (n : ℕ) :
    (millerBasisAlgorithm n 12).length = Module.finrank ℂ (ModularForm 𝒮ℒ 12) := by
  have h : Module.finrank ℂ (ModularForm 𝒮ℒ 12) = 2 := by
    apply Module.finrank_eq_of_rank_eq
    have := ModularForm.rank_eq_one_add_rank_cuspForm (k := 12) (by norm_num) ⟨6, rfl⟩
    rw [show ((12 : ℕ) : ℤ) = 12 from rfl] at this
    rw [CuspForm.rank_eq_one_of_weight_eq_twelve] at this
    rw [this]
    norm_num
  rw [h, millerBasisAlgorithm, if_neg (by norm_num), if_neg (by norm_num [Int.odd_iff]),
    List.length_map]
  decide

/-- Weight `2`: the output is empty, and `dim M₂ = 0`. -/
theorem millerBasisAlgorithm_two_length (n : ℕ) :
    (millerBasisAlgorithm n 2).length = Module.finrank ℂ (ModularForm 𝒮ℒ 2) := by
  rw [Module.finrank_eq_of_rank_eq (by rw [levelOne_weight_two_rank_zero, Nat.cast_zero]),
    millerBasisAlgorithm, if_neg (by norm_num), if_pos (by norm_num)]
  rfl

/-- For even `k ≥ 4`, Stein's `E_k` is `-B_k/(2k)` times Mathlib's `E_k` (constant term `1`). -/
theorem heckeNormalizedE_eq_mul_E {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) (z : ℍ) :
    heckeNormalizedE k z = -((bernoulli k : ℂ) / (2 * k)) * E hk z := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * (j + 1) := ⟨k / 2 - 1, by obtain ⟨m, rfl⟩ := hk2; omega⟩
  rw [heckeNormalizedE, nonnormalizedG_eq hk z,
    show ((2 * (j + 1) : ℕ) : ℂ) = 2 * ((j + 1 : ℕ) : ℂ) by push_cast; ring,
    riemannZeta_two_mul_nat (k := j + 1) (by omega)]
  have e1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  have e2 : (2 * (j + 1)).factorial = (2 * j + 2) * (2 * j + 1).factorial := by
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.factorial_succ]
  have hI : (2 * (π : ℂ) * Complex.I) ^ (2 * (j + 1)) =
      (2 * π) ^ (2 * (j + 1)) * (-1) ^ (j + 1) := by
    rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
  rw [e1, e2, hI]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hf : ((2 * j + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hj2 : 2 * (j : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : 2 * j + 2 ≠ 0)
  push_cast
  field_simp
  ring

/-- Weight `4`: `E₄ = (1/240) E₄^{Mathlib}`, i.e. constant term `-B₄/8 = 1/240` and `a₁ = 1`. -/
theorem heckeNormalizedE_four (z : ℍ) : heckeNormalizedE 4 z = (1 / 240 : ℂ) * E₄ z := by
  rw [heckeNormalizedE_eq_mul_E (by norm_num) ⟨2, rfl⟩, bernoulli_four']
  push_cast
  norm_num

/-- Weight `6`: `E₆ = (-1/504) E₆^{Mathlib}` (constant term `-B₆/12 = -1/504`); the sign is that
of `(2πi)⁶ = -(2π)⁶`. -/
theorem heckeNormalizedE_six (z : ℍ) : heckeNormalizedE 6 z = (-1 / 504 : ℂ) * E₆ z := by
  rw [heckeNormalizedE_eq_mul_E (by norm_num) ⟨3, rfl⟩, bernoulli_six']
  push_cast
  norm_num

/-- Degenerate weight `0`: `G₀` sums the constant `1` over the infinite set `{0}ᶜ ⊆ ℤ²`, which is
not summable, so `G₀ = 0` and `E₀ = 0` (the documented junk value for `k ≤ 2`). -/
theorem heckeNormalizedE_zero (z : ℍ) : heckeNormalizedE 0 z = 0 := by
  have hinf : ({0}ᶜ : Set (Fin 2 → ℤ)).Infinite := (Set.finite_singleton 0).infinite_compl
  have hG : nonnormalizedG 0 z = 0 := by
    simp [nonnormalizedG, eisSummand, Set.Infinite.ncard hinf]
  simp [heckeNormalizedE, hG]

private lemma out_mk_trivialGL (w : ℍ) :
    Quotient.out (Quotient.mk (MulAction.orbitRel trivialGL ℍ) w) = w := by
  have h : Quotient.out (Quotient.mk (MulAction.orbitRel trivialGL ℍ) w) ∈
      MulAction.orbit trivialGL w :=
    Quotient.mk_out (s := MulAction.orbitRel trivialGL ℍ) w
  rw [MulAction.mem_orbit_iff] at h
  obtain ⟨⟨γ, hγ⟩, hγw⟩ := h
  simp only [trivialGL, Subgroup.map_bot, Subgroup.mem_bot] at hγ
  subst hγ
  rw [← hγw]
  exact one_smul _ w

/-- On `{1}\ℍ = ℍ`: `ord_{[w]}(z ↦ z - w) = 1`, at every orbit `[w] = {w}`. -/
theorem orbitOrderAt_trivialGL_sub_self (w : ℍ) :
    orbitOrderAt trivialGL (fun z : ℍ => (z : ℂ) - w)
      (Quotient.mk (MulAction.orbitRel trivialGL ℍ) w) = 1 := by
  rw [orbitOrderAt, out_mk_trivialGL]
  have hopen : {z : ℂ | 0 < z.im} ∈ 𝓝 (w : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds w.im_pos
  have hev : ((fun z : ℍ => (z : ℂ) - w) ∘ ofComplex) =ᶠ[𝓝[≠] (w : ℂ)]
      (id ∘ (· - (w : ℂ))) := by
    filter_upwards [nhdsWithin_le_nhds hopen] with z hz
    simp [ofComplex_apply_of_im_pos hz]
  rw [orderAt, meromorphicOrderAt_congr hev,
    meromorphicOrderAt_comp_sub_const_eq_meromorphicOrderAt, sub_self, meromorphicOrderAt_id]

/-- A nonzero constant has order `0` at every orbit, for every `Γ`. -/
theorem orbitOrderAt_const (Γ : Subgroup (GL (Fin 2) ℝ)) (P : MulAction.orbitRel.Quotient Γ ℍ)
    {c : ℂ} (hc : c ≠ 0) : orbitOrderAt Γ (fun _ => c) P = 0 := by
  classical
  simp [orbitOrderAt, orderAt, Function.comp_def, meromorphicOrderAt_const, hc]

/-- The zero function has order `⊤` at every orbit, for every `Γ`. -/
theorem orbitOrderAt_zero (Γ : Subgroup (GL (Fin 2) ℝ)) (P : MulAction.orbitRel.Quotient Γ ℍ) :
    orbitOrderAt Γ 0 P = ⊤ := by
  classical
  simp [orbitOrderAt, orderAt, Function.comp_def, meromorphicOrderAt_const]

end MillerSanity
