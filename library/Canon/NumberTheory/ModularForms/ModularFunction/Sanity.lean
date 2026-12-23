/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean
  Copyright (c) 2025 Chris Birkbeck. Authors: Chris Birkbeck
-/
import Canon.NumberTheory.ModularForms.ModularFunction
import Canon.NumberTheory.ModularForms.Lattice
import Canon.NumberTheory.ModularForms.EisensteinSeries.Poincare
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.Modular

open UpperHalfPlane Filter ModularForm EisensteinSeries
open scoped MatrixGroups ModularForm Manifold Pointwise Real ArithmeticFunction.sigma

noncomputable section

namespace ModularForm

/-- In even weight `2m` the centre of `GL(2, ℝ)⁺` acts trivially: `f |_{2m} (aI) = f`
for every real `a ≠ 0` (also `a < 0`). -/
theorem normalizedSlash_scalar (m : ℤ) (a : ℝ) (ha : a ≠ 0) (α : GL(2, ℝ)⁺)
    (hα : ((α : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.scalar (Fin 2) a)
    (f : ℍ → ℂ) : normalizedSlash (2 * m) α f = f := by
  have he : ∀ i j, (α : GL (Fin 2) ℝ) i j = Matrix.scalar (Fin 2) a i j := fun i j => by rw [hα]
  have h00 : (α : GL (Fin 2) ℝ) 0 0 = a := by simpa using he 0 0
  have h01 : (α : GL (Fin 2) ℝ) 0 1 = 0 := by simpa using he 0 1
  have h10 : (α : GL (Fin 2) ℝ) 1 0 = 0 := by simpa using he 1 0
  have h11 : (α : GL (Fin 2) ℝ) 1 1 = a := by simpa using he 1 1
  have hdet : ((α : GL (Fin 2) ℝ).det : ℝ) = a ^ 2 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h00, h01, h10, h11]; ring
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hden : ∀ z : ℍ, denom (α : GL (Fin 2) ℝ) z = a := fun z => by simp [denom, h10, h11]
  have hsmul : ∀ z : ℍ, (α : GL (Fin 2) ℝ) • z = z := fun z => by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos (by rw [hdet]; positivity)]
    simp only [num, denom, h00, h01, h10, h11, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
    exact mul_div_cancel_left₀ _ ha'
  funext z
  simp only [normalizedSlash, hsmul, hden, hdet, Real.sqrt_sq_eq_abs]
  rw [← Complex.ofReal_zpow, Even.zpow_abs ⟨m, by ring⟩, Complex.ofReal_zpow, zpow_neg,
    mul_inv_cancel₀ (zpow_ne_zero _ ha'), one_mul]

/-- Agreement: on `α` of determinant one, `normalizedSlash` is Mathlib's slash action. -/
theorem normalizedSlash_eq_slash_of_det_eq_one (k : ℤ) (α : GL(2, ℝ)⁺)
    (hα : ((α : GL (Fin 2) ℝ).det : ℝ) = 1) (f : ℍ → ℂ) :
    normalizedSlash k α f = f ∣[k] (α : GL (Fin 2) ℝ) := by
  funext z
  rw [ModularForm.slash_apply]
  simp [normalizedSlash, UpperHalfPlane.σ, hα, mul_comm]

/-- Every cusp of `SL(2, ℤ)` has width `1`. -/
theorem cuspWidth_top (α : OnePoint ℚ) : ModularGroup.cuspWidth ⊤ α = 1 := by
  simp only [ModularGroup.cuspWidth, Subgroup.mem_top, and_true]
  exact le_antisymm (Nat.sInf_le (show 0 < 1 from one_pos))
    (le_csInf ⟨1, show 0 < 1 from one_pos⟩ fun _ hh => Nat.succ_le_of_lt hh)

/-- The trivial group has no width at `∞` (`T^h ∉ ⊥` for `h > 0`). -/
theorem cuspWidth_bot_infty : ModularGroup.cuspWidth ⊥ OnePoint.infty = 0 := by
  have hs : {h : ℕ | 0 < h ∧ ModularGroup.cuspMatrix OnePoint.infty * ModularGroup.T ^ h *
      (ModularGroup.cuspMatrix OnePoint.infty)⁻¹ ∈ (⊥ : Subgroup SL(2, ℤ))} = ∅ := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, Subgroup.mem_bot]
    intro hh heq
    have := congrArg (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) heq
    simp [ModularGroup.cuspMatrix, ← zpow_natCast, ModularGroup.coe_T_zpow] at this
    omega
  rw [ModularGroup.cuspWidth, hs, Nat.sInf_empty]

/-- The function on the punctured disc of a constant is that constant. -/
theorem cuspFunction_const (h : ℝ) (c : ℂ) : cuspFunction h (fun _ : ℍ => c) = fun _ => c := by
  funext q
  simp only [cuspFunction, Function.Periodic.cuspFunction, Function.comp_def]
  by_cases hq : q = 0
  · subst hq
    rw [Function.update_self]
    exact tendsto_const_nhds.limUnder_eq
  · rw [Function.update_of_ne hq]

/-- In weight `0`, `SL(2, ℤ)` acts by composition: `(f ∣[0] γ)(z) = f(γz)`. -/
theorem slash_zero_SL (f : ℍ → ℂ) (γ : SL(2, ℤ)) : f ∣[(0 : ℤ)] γ = fun z => f (γ • z) := by
  funext z
  simp [ModularForm.SL_slash_apply]

/-- The constants are modular functions for `SL(2, ℤ)`. -/
theorem isModularFunction_top_const (c : ℂ) : IsModularFunction ⊤ fun _ => c where
  meromorphicOn := fun _ _ => analyticAt_const.meromorphicAt
  smul_eq := fun _ _ _ => rfl
  isMeromorphicAtImInfty α := by
    rw [cuspWidth_top, Nat.cast_one]
    exact ⟨one_pos, fun _ => rfl, by rw [cuspFunction_const]; exact analyticAt_const.meromorphicAt⟩

/-- Degenerate case: the trivial group has no width at `∞`, so it has no modular functions, not
even the constants. -/
theorem not_isModularFunction_bot (f : ℍ → ℂ) : ¬ IsModularFunction ⊥ f := fun hf => by
  have := (hf.isMeromorphicAtImInfty OnePoint.infty).pos
  rw [cuspWidth_bot_infty, Nat.cast_zero] at this
  exact lt_irrefl _ this

/-- Milne: a modular function for `Γ` is the same thing as a meromorphic modular form of
weight `0`. -/
theorem isModularFunction_iff_isMeromorphicModularForm_zero (Γ : Subgroup SL(2, ℤ))
    (f : ℍ → ℂ) : IsModularFunction Γ f ↔ IsMeromorphicModularForm Γ 0 f := by
  constructor
  · intro hf
    refine ⟨hf.meromorphicOn, fun γ hγ => ?_, fun α => ?_⟩
    · rw [slash_zero_SL]
      exact funext (hf.smul_eq γ hγ)
    · rw [slash_zero_SL]
      exact hf.isMeromorphicAtImInfty α
  · intro hf
    refine ⟨hf.meromorphicOn, fun γ hγ z => ?_, fun α => ?_⟩
    · have := congrFun (hf.slash_eq γ hγ) z
      rw [slash_zero_SL] at this
      exact this
    · have := hf.isMeromorphicAtImInfty α
      rw [slash_zero_SL] at this
      exact this

/-- The constants are modular forms of weight `0` for `SL(2, ℤ)`. -/
theorem isModularForm_top_const (c : ℂ) : IsModularForm ⊤ 0 fun _ => c where
  mdifferentiable := mdifferentiable_const
  slash_eq γ _ := by rw [slash_zero_SL]
  isHolomorphicAtCusp α := by
    unfold IsHolomorphicAtCusp
    rw [slash_zero_SL, cuspWidth_top, Nat.cast_one]
    exact ⟨⟨one_pos, fun _ => rfl,
        by rw [cuspFunction_const]; exact analyticAt_const.meromorphicAt⟩,
      by rw [cuspFunction_const]; exact analyticAt_const.meromorphicOrderAt_nonneg⟩

/-- Non-instance: the constant `1` is not a modular form of weight `2` for `SL(2, ℤ)`
(`f(-1/z) = z² f(z)` fails at `z = i`). -/
theorem not_isModularForm_top_one_two : ¬ IsModularForm ⊤ 2 fun _ => (1 : ℂ) := fun hf => by
  have h := congrFun (hf.slash_eq ModularGroup.S (Subgroup.mem_top _)) UpperHalfPlane.I
  rw [ModularForm.SL_slash_apply] at h
  rw [ModularGroup.denom_S, UpperHalfPlane.coe_I] at h
  norm_num [zpow_neg, zpow_two] at h

/-- Agreement: every level-one modular form of Mathlib is a modular form for `SL(2, ℤ)`. -/
theorem isModularForm_of_modularForm {k : ℤ} (F : ModularForm 𝒮ℒ k) : IsModularForm ⊤ k F := by
  have hslash : ∀ γ : SL(2, ℤ), (F : ℍ → ℂ) ∣[k] γ = F := fun γ =>
    SlashInvariantFormClass.slash_action_eq F (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩
  have hper : Function.Periodic ((F : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex F
      (by rw [Subgroup.strictPeriods_SL2Z]; exact AddSubgroup.mem_zmultiples 1)
  have han : AnalyticAt ℂ (cuspFunction 1 F) 0 :=
    analyticAt_cuspFunction_zero one_pos hper (ModularFormClass.holo F)
      (ModularFormClass.bdd_at_infty F)
  refine ⟨ModularFormClass.holo F, fun γ _ => hslash γ, fun α => ?_⟩
  unfold IsHolomorphicAtCusp
  rw [hslash, cuspWidth_top, Nat.cast_one]
  exact ⟨⟨one_pos, hper, han.meromorphicAt⟩, han.meromorphicOrderAt_nonneg⟩

/-- A modular form is a meromorphic modular form of the same weight. -/
theorem IsModularForm.isMeromorphicModularForm {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ}
    (hf : IsModularForm Γ k f) : IsMeromorphicModularForm Γ k f where
  meromorphicOn := ((UpperHalfPlane.mdifferentiable_iff.mp hf.mdifferentiable).analyticOnNhd
    isOpen_upperHalfPlaneSet).meromorphicOn
  slash_eq := hf.slash_eq
  isMeromorphicAtImInfty α :=
    UpperHalfPlane.IsHolomorphicAtImInfty.toIsMeromorphicAtImInfty (hf.isHolomorphicAtCusp α)

/-- Agreement: every level-one modular form of Mathlib is a meromorphic modular form for
`SL(2, ℤ)` of the same weight. -/
theorem isMeromorphicModularForm_of_modularForm {k : ℤ} (F : ModularForm 𝒮ℒ k) :
    IsMeromorphicModularForm ⊤ k F :=
  (isModularForm_of_modularForm F).isMeromorphicModularForm

/-- Degenerate case: the trivial group has no width at `∞`, so it has no meromorphic modular
forms of any weight. -/
theorem not_isMeromorphicModularForm_bot (k : ℤ) (f : ℍ → ℂ) :
    ¬ IsMeromorphicModularForm ⊥ k f := fun hf => by
  have := (hf.isMeromorphicAtImInfty OnePoint.infty).pos
  rw [cuspWidth_bot_infty, Nat.cast_zero] at this
  exact lt_irrefl _ this

/-- Non-instance: the constant `1` is not a meromorphic modular form of weight `2` for
`SL(2, ℤ)` (`f(-1/z) = z² f(z)` fails at `z = i`). -/
theorem not_isMeromorphicModularForm_top_one_two :
    ¬ IsMeromorphicModularForm ⊤ 2 fun _ => (1 : ℂ) := fun hf => by
  have h := congrFun (hf.slash_eq ModularGroup.S (Subgroup.mem_top _)) UpperHalfPlane.I
  rw [ModularForm.SL_slash_apply] at h
  rw [ModularGroup.denom_S, UpperHalfPlane.coe_I] at h
  norm_num [zpow_neg, zpow_two] at h

/-- Degenerate case: since `-1 ∈ SL(2, ℤ)`, every weakly modular form of odd weight (here `1`)
for `SL(2, ℤ)` vanishes. -/
theorem slashInvariantForm_weight_one_eq_zero
    (F : SlashInvariantForm ((⊤ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) 1) :
    ⇑F = 0 := by
  funext z
  have hm : (-1 : GL (Fin 2) ℝ) ∈ ((⊤ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) := by
    refine Subgroup.mem_map.2 ⟨-1, Subgroup.mem_top _, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hf := SlashInvariantForm.slash_action_eqn'' F hm z
  rw [neg_smul, one_smul, denom_neg, denom_one, (odd_one : Odd (1 : ℤ)).neg_one_zpow] at hf
  have h2 : (2 : ℂ) * F z = 0 := by linear_combination hf
  simpa using h2

/-- Non-instance: the coordinate `z ↦ z` is not weakly modular of weight `0` for `SL(2, ℤ)`
(`f(z + 1) = f(z)` fails at `z = i`). -/
theorem not_exists_slashInvariantForm_coe :
    ¬ ∃ F : SlashInvariantForm ((⊤ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) 0,
      ⇑F = fun z : ℍ ↦ (z : ℂ) := by
  rintro ⟨F, hF⟩
  have := SlashInvariantForm.slash_action_eqn_SL'' F (Subgroup.mem_top ModularGroup.T)
    UpperHalfPlane.I
  rw [hF, modular_T_smul] at this
  simp at this

end ModularForm

namespace EisensteinSeries

/-- For `k ≠ 0`, `G_k` is the sum over all pairs (the summand at `0` vanishes). -/
theorem nonnormalizedG_eq_tsum (k : ℕ) (hk : k ≠ 0) (z : ℍ) :
    nonnormalizedG k z = ∑' v : Fin 2 → ℤ, eisSummand k v z := by
  have h0 : eisSummand k 0 z = 0 := by
    simp only [eisSummand, Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
    exact zero_zpow _ (by omega)
  have hsupp : Function.support (fun v : Fin 2 → ℤ => eisSummand k v z) ⊆ ({0}ᶜ : Set _) := by
    intro v hv hv0
    exact hv ((Set.mem_singleton_iff.mp hv0) ▸ h0)
  rw [nonnormalizedG, tsum_subtype_eq_of_support_subset hsupp]

/-- `ζ(k) ≠ 0` for integers `k ≥ 2`. -/
theorem riemannZeta_natCast_ne_zero {k : ℕ} (hk : 2 ≤ k) : riemannZeta k ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re (by simp only [Complex.natCast_re]; exact_mod_cast hk)

/-- Agreement: for `k ≥ 3`, `normalizedE k` is Mathlib's normalised Eisenstein series
`E_k = ½ Σ_{gcd(c, d) = 1} (cz + d)^{-k}`. -/
theorem normalizedE_eq_E {k : ℕ} (hk : 3 ≤ k) (z : ℍ) : normalizedE k z = ModularForm.E hk z := by
  have hz := riemannZeta_natCast_ne_zero (k := k) (by omega)
  simp only [normalizedE, if_neg (show k ≠ 2 by omega)]
  rw [nonnormalizedG_eq_tsum k (by omega), tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
    show ModularForm.E hk z = (1 / 2 : ℂ) • eisensteinSeriesSIF (N := 1) 0 k z from rfl,
    eisensteinSeriesSIF_apply, smul_eq_mul]
  field_simp

/-- Characterisation (even `k ≥ 4`): `E_k = 1 + λ Σ_{n ≥ 1} σ_{k-1}(n) qⁿ`,
`λ = normalizedECoeff k`. -/
theorem normalizedE_qExpansion {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) (z : ℍ) :
    normalizedE k z = 1 + (normalizedECoeff k : ℂ) *
      ∑' n : ℕ+, σ (k - 1) n * Complex.exp (2 * π * Complex.I * z) ^ (n : ℤ) := by
  rw [normalizedE_eq_E hk, q_expansion_bernoulli hk hk2, normalizedECoeff]
  push_cast
  ring

/-- Weight `2`: `E_2 = 1 - 24 Σ_{n ≥ 1} σ_1(n) qⁿ`, with `λ = normalizedECoeff 2 = -24`. -/
theorem normalizedE_two_qExpansion (z : ℍ) :
    normalizedE 2 z = 1 + (normalizedECoeff 2 : ℂ) *
      ∑' n : ℕ+, σ 1 n * Complex.exp (2 * π * Complex.I * z) ^ (n : ℕ) := by
  rw [normalizedE, if_pos rfl, E2_eq_tsum_cexp, normalizedECoeff,
    bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_two]
  push_cast
  ring

/-- `λ = 240` in weight `4` (Milne's `λ_2 = (-1)² · 8 / B'_2`, `B'_2 = 1/30`). -/
theorem normalizedECoeff_four : normalizedECoeff 4 = 240 := by
  rw [normalizedECoeff, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  norm_num

/-- Agreement: at level `1` the general Eisenstein series is `G_k`. -/
theorem generalEisensteinSeries_one (k : ℕ) (z : ℍ) :
    generalEisensteinSeries (N := 1) 0 k z = nonnormalizedG k z := by
  have hs : {v : Fin 2 → ℤ | v ≠ 0 ∧ (Int.cast ∘ v : Fin 2 → ZMod 1) = 0} =
      ({0}ᶜ : Set (Fin 2 → ℤ)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
  exact (Equiv.setCongr hs).tsum_eq (fun v : ({0}ᶜ : Set (Fin 2 → ℤ)) => eisSummand k v z)

/-- Characterisation at level `1`: summing over all pairs instead of coprime ones multiplies by
`ζ(k)`: `G(z; 0, 0; 1) = ζ(k) · G_coprime(z; 0, 0; 1)` (the latter Mathlib's `eisensteinSeries`,
the realisation of `nt-def-eisenstein-series-2`). -/
theorem generalEisensteinSeries_one_eq_riemannZeta_mul {k : ℕ} (hk : 3 ≤ k) (z : ℍ) :
    generalEisensteinSeries (N := 1) 0 k z = riemannZeta k * eisensteinSeries (N := 1) 0 k z := by
  rw [generalEisensteinSeries_one, nonnormalizedG_eq_tsum k (by omega),
    tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk]

/-- Degenerate case `N = 0`: the congruence is equality, leaving the single term
`(c₀z + d₀)^{-k}`. -/
theorem generalEisensteinSeries_level_zero (w : Fin 2 → ℤ) (hw : w ≠ 0) (k : ℤ) (z : ℍ) :
    generalEisensteinSeries (N := 0) (Int.cast ∘ w) k z = ((w 0 : ℂ) * z + w 1) ^ (-k) := by
  have hs : {v : Fin 2 → ℤ | v ≠ 0 ∧ (Int.cast ∘ v : Fin 2 → ZMod 0) = Int.cast ∘ w} = {w} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, h⟩
      funext i
      have := congrFun h i
      simp only [Function.comp_apply, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_zero,
        zero_dvd_iff, sub_eq_zero] at this
      exact this.symm
    · rintro rfl
      exact ⟨hw, rfl⟩
  calc generalEisensteinSeries (N := 0) (Int.cast ∘ w) k z
      = ∑' v : ({w} : Set (Fin 2 → ℤ)), eisSummand k v z :=
        (Equiv.setCongr hs).tsum_eq (fun v : ({w} : Set (Fin 2 → ℤ)) => eisSummand k v z)
    _ = _ := tsum_singleton w (fun v => eisSummand k v z)

/-- Agreement for the restricted series (`nt-def-eisenstein-series-2`, Mathlib's
`eisensteinSeries`): at level `1` it is `2 E_k`. -/
theorem eisensteinSeries_one_eq_two_mul_normalizedE {k : ℕ} (hk : 3 ≤ k) (z : ℍ) :
    eisensteinSeries (N := 1) 0 k z = 2 * normalizedE k z := by
  rw [normalizedE_eq_E hk,
    show ModularForm.E hk z = (1 / 2 : ℂ) • eisensteinSeriesSIF (N := 1) 0 k z from rfl,
    eisensteinSeriesSIF_apply, smul_eq_mul]
  ring

/-- Degenerate case (`nt-def-eisenstein-series-2`): if `gcd(c₀, d₀, N) ≠ 1` no coprime pair is
`≡ (c₀, d₀) mod N`, so the index set is empty and the restricted series vanishes. -/
theorem eisensteinSeries_eq_zero_of_gcd_ne_one {N : ℕ} (c₀ d₀ : ℤ)
    (h : (Int.gcd c₀ d₀).gcd N ≠ 1) (k : ℤ) :
    eisensteinSeries (N := N) ![(c₀ : ZMod N), (d₀ : ZMod N)] k = 0 := by
  have he : IsEmpty (gammaSet N 1 ![(c₀ : ZMod N), (d₀ : ZMod N)]) := by
    refine ⟨fun ⟨v, hv, hg⟩ => h ?_⟩
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h0 h1
    set g := (Int.gcd c₀ d₀).gcd N
    have hgN : (g : ℤ) ∣ N := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hgc : (g : ℤ) ∣ c₀ :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans (Int.gcd_dvd_left _ _)
    have hgd : (g : ℤ) ∣ d₀ :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans (Int.gcd_dvd_right _ _)
    have hv0 : (g : ℤ) ∣ v 0 := by
      have := dvd_sub hgc (hgN.trans h0); rwa [sub_sub_cancel] at this
    have hv1 : (g : ℤ) ∣ v 1 := by
      have := dvd_sub hgd (hgN.trans h1); rwa [sub_sub_cancel] at this
    have := Int.dvd_gcd hv0 hv1
    rw [hg] at this
    exact Nat.dvd_one.mp this
  funext z
  simp [eisensteinSeries]

section GammaPoincare

open CongruenceSubgroup

variable {N : ℕ}

/-- The bottom row `(c, d)` of `γ ∈ SL(2, ℤ)`. -/
abbrev bottomRow (γ : SL(2, ℤ)) : Fin 2 → ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1

/-- The bottom row of `γ ∈ Γ(N)` is a coprime pair `≡ (0, 1) mod N`. -/
theorem bottomRow_mem_gammaSet {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N) :
    bottomRow γ ∈ gammaSet N 1 ![0, 1] := by
  rw [Gamma_mem] at hγ
  refine ⟨funext fun i => ?_,
    Int.isCoprime_iff_gcd_eq_one.mp (ModularGroup.bottom_row_coprime γ)⟩
  fin_cases i
  · simpa using hγ.2.2.1
  · simpa using hγ.2.2.2

/-- For `N ≥ 3` an element of `Γ(N)` with lower-left entry `0` is a power of `T` (`-1 ∉ Γ(N)`),
so left multiplication by it does not change the bottom row. -/
theorem bottomRow_mul_of_mem (hN : 3 ≤ N) {h : SL(2, ℤ)} (hh : h ∈ Gamma N) (hc : h 1 0 = 0)
    (γ : SL(2, ℤ)) : bottomRow (h * γ) = bottomRow γ := by
  have hdet : h 0 0 * h 1 1 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two, hc, mul_zero, sub_zero] at this
  have hd : h 1 1 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨-, hd⟩ | ⟨-, hd⟩
    · exact hd
    · exfalso
      have h11 := (Gamma_mem.mp hh).2.2.2
      rw [hd] at h11
      have h2 : (N : ℤ) ∣ 1 - (-1) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by push_cast at h11 ⊢; exact h11)
      have := Int.le_of_dvd two_pos h2
      omega
  funext j
  simp [bottomRow, Matrix.mul_apply, Fin.sum_univ_two, hc, hd]

/-- Two elements of `SL(2, ℤ)` with the same bottom row differ by a matrix with lower-left
entry `0`. -/
theorem mul_inv_one_zero_of_bottomRow_eq {γ δ : SL(2, ℤ)} (h : bottomRow δ = bottomRow γ) :
    (δ * γ⁻¹) 1 0 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [bottomRow] at h0 h1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, h0, h1]
  ring

/-- Every coprime pair `≡ (0, 1) mod N` is the bottom row of an element of `Γ(N)`: lift it to
`g ∈ SL(2, ℤ)`, whose top row is then `≡ (1, b) mod N`, and take `T^{-b} g`. -/
theorem exists_mem_gamma_bottomRow_eq {v : Fin 2 → ℤ} (hv : v ∈ gammaSet N 1 ![0, 1]) :
    ∃ γ ∈ Gamma N, bottomRow γ = v := by
  obtain ⟨hva, hvg⟩ := hv
  obtain ⟨g, -, hg⟩ := ModularGroup.bottom_row_surj (R := ℤ)
    (show v ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} from
      Int.isCoprime_iff_gcd_eq_one.mpr hvg)
  have h10 : g 1 0 = v 0 := congrFun hg 0
  have h11 : g 1 1 = v 1 := congrFun hg 1
  have hc : (v 0 : ZMod N) = 0 := by simpa using congrFun hva 0
  have hd : (v 1 : ZMod N) = 1 := by simpa using congrFun hva 1
  have hdet : g 0 0 * v 1 - g 0 1 * v 0 = 1 := by
    have := g.det_coe
    rw [Matrix.det_fin_two, h10, h11] at this
    exact this
  have ha : (g 0 0 : ZMod N) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod N) hdet
    push_cast at this
    rwa [hc, hd, mul_one, mul_zero, sub_zero] at this
  refine ⟨ModularGroup.T ^ (-(g 0 1)) * g, ?_, ?_⟩
  · rw [Gamma_mem]
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp [h10, h11]
    simp [hc, hd, ha]
  · funext j
    fin_cases j <;>
      simp [bottomRow, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow, h10, h11]

/-- For `N ≥ 3`, the right cosets `Γ(N)_∞ \ Γ(N)` are in bijection, through the bottom row,
with the coprime pairs `≡ (0, 1) mod N`. -/
def gammaCosetEquiv (hN : 3 ≤ N) (Γ₀ : Subgroup (Gamma N))
    (hΓ₀ : ∀ γ, γ ∈ Γ₀ ↔ (γ : SL(2, ℤ)) 1 0 = 0) :
    Quotient (QuotientGroup.rightRel Γ₀) ≃ gammaSet N 1 ![0, 1] where
  toFun := Quotient.lift (fun γ : Gamma N => ⟨bottomRow γ, bottomRow_mem_gammaSet γ.2⟩)
    fun γ δ hγδ => by
      have hm := QuotientGroup.rightRel_apply.mp hγδ
      have hc := (hΓ₀ _).mp hm
      apply Subtype.ext
      show bottomRow γ = bottomRow δ
      have := bottomRow_mul_of_mem hN (δ * γ⁻¹).2 hc γ
      simpa using this.symm
  invFun v := Quotient.mk _ ⟨(exists_mem_gamma_bottomRow_eq v.2).choose,
    (exists_mem_gamma_bottomRow_eq v.2).choose_spec.1⟩
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h γ =>
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      rw [hΓ₀]
      have := (exists_mem_gamma_bottomRow_eq (bottomRow_mem_gammaSet γ.2)).choose_spec.2
      simpa using mul_inv_one_zero_of_bottomRow_eq this.symm
  right_inv v := Subtype.ext (exists_mem_gamma_bottomRow_eq v.2).choose_spec.2

/-- Test (`nt-def-eisenstein-series-2`; Milne, pp. 64–66): for `N ≥ 3` (so `-1 ∉ Γ(N)`),
`G(z; 0, 1; N)` of weight `2k` is the Poincaré series `φ₀ = Σ_{γ ∈ Γ(N)_∞ \ Γ(N)} 1 ∣[2k] γ` for
`Γ(N)`, with `Γ(N)_∞` the stabiliser of `∞` (lower-left entry `0`) and `Γ(N)` acting through
`SL(2, ℤ)`. Both sides are `tsum`s over index sets in bijection, so no convergence hypothesis is
needed. -/
theorem eisensteinSeries_zero_one_eq_poincareSeries (hN : 3 ≤ N) (k : ℤ) (z : ℍ)
    (Γ₀ : Subgroup (Gamma N)) (hΓ₀ : ∀ γ, γ ∈ Γ₀ ↔ (γ : SL(2, ℤ)) 1 0 = 0) :
    letI : SlashAction ℤ (Gamma N) (ℍ → ℂ) := monoidHomSlashAction (Gamma N).subtype
    ∀ hv : ∀ h ∈ Γ₀, (fun _ : ℍ => (1 : ℂ)) ∣[2 * k] h = fun _ => 1,
    eisensteinSeries (N := N) ![0, 1] (2 * k) z =
      poincareSeries (2 * k) Γ₀ (fun _ => 1) hv z := by
  intro hv
  rw [eisensteinSeries, ← (gammaCosetEquiv hN Γ₀ hΓ₀).tsum_eq]
  simp only [poincareSeries]
  refine tsum_congr fun c => ?_
  induction c using Quotient.inductionOn with
  | h γ =>
    show eisSummand (2 * k) (bottomRow γ) z = ((fun _ => (1 : ℂ)) ∣[2 * k] (γ : SL(2, ℤ))) z
    rw [ModularForm.SL_slash_apply]
    simp only [one_mul, eisSummand, UpperHalfPlane.denom]
    rfl

end GammaPoincare

end EisensteinSeries

namespace PeriodPair

/-- The lattice Eisenstein series
`G_{2k}(Λ) = Σ'_{ω ∈ Λ} ω^{-2k}` (Mathlib's `L.G (2k)` on `Λ = L.lattice`) has weight `2k`. -/
theorem isLatticeFunctionOfWeight_G (k : ℕ) :
    IsLatticeFunctionOfWeight ((2 * k : ℕ) : ℤ) fun Λ => ∑' l : Λ, ((l : ℂ) ^ (2 * k))⁻¹ := by
  intro L c
  let e : L.lattice ≃ (c • L.lattice : Submodule ℤ ℂ) :=
    { toFun := fun l => ⟨c • (l : ℂ), Submodule.smul_mem_pointwise_smul _ _ _ l.2⟩
      invFun := fun l => ⟨c⁻¹ • (l : ℂ), by
        obtain ⟨b, hb, hbl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp l.2
        rw [← hbl, inv_smul_smul]
        exact hb⟩
      left_inv := fun l => by ext; simp
      right_inv := fun l => by ext; simp }
  dsimp only
  rw [← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  simp only [e, Equiv.coe_fn_mk, Units.smul_def, smul_eq_mul, mul_pow, mul_inv, zpow_neg,
    zpow_natCast]

/-- Agreement: on `L.lattice` the function above is Mathlib's `L.G (2k)`. -/
theorem G_eq_latticeSum (L : PeriodPair) (k : ℕ) :
    L.G (2 * k) = ∑' l : L.lattice, ((l : ℂ) ^ (2 * k))⁻¹ := rfl

end PeriodPair

