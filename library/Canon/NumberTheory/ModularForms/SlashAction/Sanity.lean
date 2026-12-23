import Canon.NumberTheory.ModularForms.SlashAction

open Matrix Filter Topology UpperHalfPlane OnePoint
open scoped MatrixGroups ModularForm

noncomputable section

namespace UpperHalfPlane

/-- `z ↦ e^{2πinz/h}` is `h`-periodic (through `ofComplex`). -/
private lemma periodic_qParam_zpow {h : ℝ} (hh : 0 < h) (n : ℤ) :
    Function.Periodic ((fun z : ℍ => Function.Periodic.qParam h z ^ n) ∘ ofComplex) h := by
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + h).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw',
      coe_mk]
    congr 1
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have : (2 * Real.pi * Complex.I * (w + h) / h : ℂ) =
        2 * Real.pi * Complex.I * w / h + 2 * Real.pi * Complex.I := by
      field_simp
    rw [Function.Periodic.qParam, Function.Periodic.qParam, this, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  · have hw : w.im ≤ 0 := not_lt.mp hw
    have hw' : (w + h).im ≤ 0 := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_eq_of_im_nonpos hw' hw]

/-- Near `q = 0`, the `cuspFunction` of `z ↦ e^{2πinz/h}` is `q ↦ qⁿ`. -/
private lemma cuspFunction_qParam_zpow {h : ℝ} (hh : 0 < h) (n : ℤ) :
    cuspFunction h (fun z : ℍ => Function.Periodic.qParam h z ^ n) =ᶠ[𝓝[≠] 0]
      fun q => q ^ n := by
  have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
  filter_upwards [hball, self_mem_nhdsWithin] with q hq hq0
  have hq0' : q ≠ 0 := hq0
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh (by simpa using hq) hq0'
  rw [cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq0']
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos him, coe_mk,
    Function.Periodic.qParam_right_inv hh.ne' hq0']

private lemma meromorphicAt_cuspFunction_qParam_zpow {h : ℝ} (hh : 0 < h) (n : ℤ) :
    MeromorphicAt (cuspFunction h (fun z : ℍ => Function.Periodic.qParam h z ^ n)) 0 :=
  ((MeromorphicAt.id (0 : ℂ)).zpow n).congr (cuspFunction_qParam_zpow hh n).symm

private lemma meromorphicOrderAt_cuspFunction_qParam_zpow {h : ℝ} (hh : 0 < h) (n : ℤ) :
    meromorphicOrderAt (cuspFunction h (fun z : ℍ => Function.Periodic.qParam h z ^ n)) 0 = n := by
  have hm : MeromorphicAt (fun q : ℂ => q ^ n) 0 := (MeromorphicAt.id (0 : ℂ)).zpow n
  rw [meromorphicOrderAt_congr (cuspFunction_qParam_zpow hh n), meromorphicOrderAt_eq_int_iff hm]
  exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun z => by simp⟩

private lemma one_eq_qParam_zpow_zero (h : ℝ) :
    (1 : ℍ → ℂ) = fun z : ℍ => Function.Periodic.qParam h z ^ (0 : ℤ) := by
  funext z
  simp

/-- `z ↦ e^{2πinz/h}` has the Fourier expansion `Xⁿ`, i.e. `aₙ = 1` and all other
coefficients vanish. -/
theorem hasFourierExpansion_qParam_zpow (h : ℝ) (n : ℤ) :
    HasFourierExpansion h (fun z => Function.Periodic.qParam h z ^ n) (HahnSeries.single n 1) := by
  intro z
  convert hasSum_single (f := fun m : ℤ =>
    (HahnSeries.single n (1 : ℂ)).coeff m * Function.Periodic.qParam h z ^ m) n ?_ using 1
  · simp
  · intro m hm
    simp [HahnSeries.coeff_single_of_ne hm]

/-- Non-instance: `q = e^{2πiz}` does not have the Fourier expansion `X⁻¹` (the expansion is in
`e^{+2πinz}`, not `e^{-2πinz}`). -/
theorem not_hasFourierExpansion_qParam_single_neg_one :
    ¬ HasFourierExpansion 1 (fun z => Function.Periodic.qParam 1 z) (HahnSeries.single (-1) 1) := by
  intro hf
  have h1 := hf UpperHalfPlane.I
  have h2 := hasFourierExpansion_qParam_zpow 1 (-1) UpperHalfPlane.I
  set q := Function.Periodic.qParam 1 (UpperHalfPlane.I : ℂ)
  have heq : q = q ^ (-1 : ℤ) := h1.unique h2
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos (by simp)
  have hq0 : q ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hnorm : ‖q‖ = ‖q‖⁻¹ := calc
    ‖q‖ = ‖q ^ (-1 : ℤ)‖ := by rw [← heq]
    _ = ‖q‖⁻¹ := by rw [norm_zpow, zpow_neg_one]
  have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have : ‖q‖ * ‖q‖ = 1 := by
    nth_rewrite 2 [hnorm]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith

/-- Characterisation: `z ↦ e^{2πinz/h}` is meromorphic at `∞` for `h > 0`, for every `n ∈ ℤ`
(a pole at `∞` is allowed). -/
theorem isMeromorphicAtImInfty_qParam_zpow {h : ℝ} (hh : 0 < h) (n : ℤ) :
    IsMeromorphicAtImInfty h (fun z => Function.Periodic.qParam h z ^ n) :=
  ⟨hh, periodic_qParam_zpow hh n, meromorphicAt_cuspFunction_qParam_zpow hh n⟩

/-- Degenerate case: no function is meromorphic at `∞` for the period `0`. -/
theorem not_isMeromorphicAtImInfty_zero (f : ℍ → ℂ) : ¬ IsMeromorphicAtImInfty 0 f :=
  fun hf => lt_irrefl _ hf.pos

/-- Non-instance at a period `h > 0`: `z ↦ z` is not periodic, so it is not meromorphic at `∞`
for any period. -/
theorem not_isMeromorphicAtImInfty_id (h : ℝ) : ¬ IsMeromorphicAtImInfty h (fun z => (z : ℂ)) := by
  intro hf
  have hpos := hf.pos
  have := hf.periodic Complex.I
  have h1 : 0 < (Complex.I + (h : ℂ)).im := by simp
  have h2 : 0 < Complex.I.im := by simp
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos h1, ofComplex_apply_of_im_pos h2,
    coe_mk] at this
  have : (h : ℂ) = 0 := by linear_combination this
  exact hpos.ne' (by exact_mod_cast this)

/-- The constant function `1` is holomorphic at `∞` for every period `h > 0`. -/
theorem isHolomorphicAtImInfty_one {h : ℝ} (hh : 0 < h) : IsHolomorphicAtImInfty h 1 := by
  rw [one_eq_qParam_zpow_zero h]
  exact ⟨isMeromorphicAtImInfty_qParam_zpow hh 0, by
    rw [meromorphicOrderAt_cuspFunction_qParam_zpow hh 0]; simp⟩

/-- Non-instance: `q⁻¹ = e^{-2πiz}` is meromorphic but not holomorphic at `∞`. -/
theorem not_isHolomorphicAtImInfty_qParam_inv :
    ¬ IsHolomorphicAtImInfty 1 (fun z => Function.Periodic.qParam 1 z ^ (-1 : ℤ)) := by
  intro hf
  have := hf.order_nonneg
  rw [meromorphicOrderAt_cuspFunction_qParam_zpow one_pos (-1)] at this
  exact absurd this (by decide)

/-- The `q`-expansion of `z ↦ e^{2πinz/h}` is `Xⁿ`, for every `n ∈ ℤ`. -/
theorem laurentQExpansion_qParam_zpow {h : ℝ} (hh : 0 < h) (n : ℤ) :
    laurentQExpansion h (fun z => Function.Periodic.qParam h z ^ n) = HahnSeries.single n 1 := by
  have hfun : (fun z : ℍ => Function.Periodic.qParam h z ^ (-n) *
      Function.Periodic.qParam h z ^ n) = 1 := by
    funext z
    rw [← zpow_add₀ (Function.Periodic.qParam_ne_zero _), neg_add_cancel, zpow_zero, Pi.one_apply]
  rw [laurentQExpansion, meromorphicOrderAt_cuspFunction_qParam_zpow hh n, WithTop.untop₀_coe,
    hfun, qExpansion_one, (HahnSeries.ofPowerSeries ℤ ℂ).map_one, mul_one]

/-- At the period `H = 2`: `z ↦ e^{πiz} = q^{1/2}` has the expansion `X` in powers of
`q^{1/2}`. -/
theorem laurentQExpansion_qParam_two :
    laurentQExpansion 2 (fun z => Function.Periodic.qParam 2 z ^ (1 : ℤ)) =
      HahnSeries.single 1 1 :=
  laurentQExpansion_qParam_zpow two_pos 1

/-- The `cuspFunction` of a constant function is that constant. -/
private lemma cuspFunction_const (h : ℝ) (c : ℂ) :
    cuspFunction h (fun _ : ℍ => c) = fun _ => c := by
  funext q
  by_cases hq : q = 0
  · subst hq
    simp only [cuspFunction, Function.Periodic.cuspFunction, Function.update_self]
    exact tendsto_const_nhds.limUnder_eq
  · simp [cuspFunction, Function.Periodic.cuspFunction, Function.update_of_ne hq]

private lemma qExpansion_const (h : ℝ) (c : ℂ) : qExpansion h (fun _ => c) = PowerSeries.C c := by
  ext n
  rcases n with _ | n
  · simp [qExpansion_coeff, cuspFunction_const]
  · simp [qExpansion_coeff, cuspFunction_const, iteratedDeriv_const]

/-- Degenerate case: the `q`-expansion of the zero function is `0` (order `⊤`), for every
period. -/
theorem laurentQExpansion_zero (h : ℝ) : laurentQExpansion h (0 : ℍ → ℂ) = 0 := by
  unfold laurentQExpansion
  have hq : qExpansion h (fun z : ℍ => Function.Periodic.qParam h z ^
      (-(meromorphicOrderAt (cuspFunction h (0 : ℍ → ℂ)) 0).untop₀) * (0 : ℍ → ℂ) z) = 0 := by
    ext n
    simp [qExpansion_coeff, cuspFunction_const]
  rw [hq]
  simp

/-- The `q`-expansion of a constant `c` is the constant Laurent series `c`, for every
period (a coefficient other than `1`). -/
theorem laurentQExpansion_const (h : ℝ) (c : ℂ) :
    laurentQExpansion h (fun _ => c) = HahnSeries.C c := by
  by_cases hc : c = 0
  · subst hc
    rw [map_zero]
    exact laurentQExpansion_zero h
  unfold laurentQExpansion
  have hord : meromorphicOrderAt (cuspFunction h (fun _ : ℍ => c)) 0 = 0 := by
    rw [cuspFunction_const, meromorphicOrderAt_const]
    simp [hc]
  rw [hord]
  have hfun : (fun z : ℍ => Function.Periodic.qParam h z ^ (-(0 : WithTop ℤ).untop₀) *
      (fun _ => c) z) = fun _ => c := by
    funext z
    simp
  rw [hfun, qExpansion_const]
  simp

/-- The `q`-expansion of the constant function `1` is `1` (a corollary of
`laurentQExpansion_qParam_zpow`). -/
theorem laurentQExpansion_one {h : ℝ} (hh : 0 < h) : laurentQExpansion h 1 = 1 := by
  rw [one_eq_qParam_zpow_zero h, laurentQExpansion_qParam_zpow hh 0]
  rfl

end UpperHalfPlane

namespace ModularForm

private lemma meromorphicOn_one :
    MeromorphicOn ((1 : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
  fun x _ => MeromorphicAt.const (1 : ℂ) x

/-- Degenerate case: for the trivial group every meromorphic function, here the constant `1`, is
weakly modular of every weight. -/
theorem isWeaklyModular_bot_one (k : ℤ) : IsWeaklyModular ⊥ k 1 :=
  ⟨meromorphicOn_one, fun γ hγ => by
    rw [Subgroup.mem_bot.mp hγ, SlashAction.slash_one]⟩

/-- Agreement: the level-one notion (Stein's pointwise law) is the slash-invariance of
`IsWeaklyModular` for `Γ = SL(2, ℤ)`. -/
theorem isLevelOneWeaklyModular_iff (k : ℤ) (f : ℍ → ℂ) :
    IsLevelOneWeaklyModular k f ↔ IsWeaklyModular ⊤ k f := by
  have key : ∀ (γ : SL(2, ℤ)) (z : ℍ), (f ∣[k] γ) z =
      ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-k) * f (γ • z) := by
    intro γ z
    rw [SL_slash_apply, mul_comm]
    simp [UpperHalfPlane.denom]
  constructor
  · rintro ⟨hm, hf⟩
    exact ⟨hm, fun γ _ => funext fun z => by rw [key, ← hf]⟩
  · rintro ⟨hm, hf⟩
    exact ⟨hm, fun γ z => by rw [← key, hf γ (Subgroup.mem_top γ)]⟩

/-- Non-instance (odd weight): the constant `1` is not weakly modular of weight `1`, since
`γ = -1` gives `1 = (-1)^{-1} · 1`. -/
theorem not_isLevelOneWeaklyModular_one_one : ¬ IsLevelOneWeaklyModular 1 1 := by
  intro hf
  have := hf.eq_zpow_mul (-1) UpperHalfPlane.I
  norm_num at this

/-- Non-instance (odd weight) for `IsWeaklyModular ⊤`. -/
theorem not_isWeaklyModular_top_one_one : ¬ IsWeaklyModular ⊤ 1 1 := fun hf =>
  not_isLevelOneWeaklyModular_one_one ((isLevelOneWeaklyModular_iff 1 1).mpr hf)

/-- The constant `1` is a modular function of weight `0`. -/
theorem isLevelOneModularFunction_one : IsLevelOneModularFunction 0 1 :=
  ⟨⟨meromorphicOn_one, fun γ z => by simp⟩,
    (UpperHalfPlane.isHolomorphicAtImInfty_one one_pos).toIsMeromorphicAtImInfty⟩

/-- Non-instance: the constant `1` is not a modular function of weight `2`: `S = (0 -1; 1 0)` at
`z = i` gives `1 = i^{-2} = -1`. -/
theorem not_isLevelOneModularFunction_one_two : ¬ IsLevelOneModularFunction 2 1 := by
  intro hf
  have := hf.isLevelOneWeaklyModular.eq_zpow_mul ModularGroup.S UpperHalfPlane.I
  simp [ModularGroup.S] at this
  norm_num at this

private lemma cuspMatrix_infty : ModularGroup.cuspMatrix ∞ = 1 := rfl

/-- For `SL(2, ℤ)` the constant `1` is holomorphic at the cusp `∞` (of width `1`). -/
theorem isHolomorphicAtCusp_top_one_infty : IsHolomorphicAtCusp ⊤ 0 1 ∞ := by
  have hw : ModularGroup.cuspWidth ⊤ ∞ = 1 := by
    refine le_antisymm (Nat.sInf_le ⟨one_pos, Subgroup.mem_top _⟩) ?_
    exact le_csInf ⟨1, one_pos, Subgroup.mem_top _⟩ fun b hb => hb.1
  rw [IsHolomorphicAtCusp, hw, cuspMatrix_infty, SlashAction.slash_one]
  exact_mod_cast UpperHalfPlane.isHolomorphicAtImInfty_one one_pos

/-- Degenerate case: for the trivial group the cusp `∞` has no width, and no function is
holomorphic there. -/
theorem not_isHolomorphicAtCusp_bot (k : ℤ) (f : ℍ → ℂ) : ¬ IsHolomorphicAtCusp ⊥ k f ∞ := by
  have hw : ModularGroup.cuspWidth ⊥ ∞ = 0 := by
    have hempty : {h : ℕ | 0 < h ∧ ModularGroup.cuspMatrix ∞ * ModularGroup.T ^ h *
        (ModularGroup.cuspMatrix ∞)⁻¹ ∈ (⊥ : Subgroup SL(2, ℤ))} = ∅ := by
      ext h
      simp only [cuspMatrix_infty, one_mul, inv_one, mul_one, Subgroup.mem_bot,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hh hT
      have := congrArg (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hT
      simp only [← zpow_natCast, ModularGroup.coe_T_zpow] at this
      simp at this
      omega
    rw [ModularGroup.cuspWidth, hempty, Nat.sInf_empty]
  intro hf
  unfold IsHolomorphicAtCusp at hf
  rw [hw] at hf
  exact lt_irrefl _ (by exact_mod_cast hf.pos)

private lemma cuspWidth_top (α : OnePoint ℚ) : ModularGroup.cuspWidth ⊤ α = 1 :=
  le_antisymm (Nat.sInf_le ⟨one_pos, Subgroup.mem_top _⟩)
    (le_csInf ⟨1, one_pos, Subgroup.mem_top _⟩ fun _ hb => hb.1)

private lemma cuspMatrix_zero : ModularGroup.cuspMatrix (OnePoint.some 0) = ModularGroup.S := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.cuspMatrix, ModularGroup.S, Int.gcdA, Int.gcdB, Nat.gcdA_zero_left,
      Nat.gcdB_zero_left]

/-- For `SL(2, ℤ)`, `q = e^{2πiz}` is holomorphic at the cusp `∞` (of width `1`). -/
theorem isHolomorphicAtCusp_top_qParam_infty :
    IsHolomorphicAtCusp ⊤ 0 (fun z => Function.Periodic.qParam 1 z) ∞ := by
  have hf : (fun z : ℍ => Function.Periodic.qParam 1 z) =
      fun z : ℍ => Function.Periodic.qParam 1 z ^ (1 : ℤ) := by
    funext z
    simp
  rw [IsHolomorphicAtCusp, cuspWidth_top, cuspMatrix_infty, SlashAction.slash_one, hf]
  exact_mod_cast (⟨UpperHalfPlane.isMeromorphicAtImInfty_qParam_zpow one_pos 1, by
    rw [UpperHalfPlane.meromorphicOrderAt_cuspFunction_qParam_zpow one_pos 1]
    exact_mod_cast zero_le_one⟩ : UpperHalfPlane.IsHolomorphicAtImInfty 1 _)

/-- Non-instance at the finite cusp `0`: `cuspMatrix 0 = S`, and `q ∣[0] S = (z ↦ e^{-2πi/z})` is
not `1`-periodic (at `z = i` it is `e^{-2π}`, at `z = i + 1` it is `-e^{-π}`), so `q` is not
holomorphic at `0` although it is at `∞`. -/
theorem not_isHolomorphicAtCusp_top_qParam_zero :
    ¬ IsHolomorphicAtCusp ⊤ 0 (fun z => Function.Periodic.qParam 1 z) (OnePoint.some 0) := by
  intro hf
  rw [IsHolomorphicAtCusp, cuspWidth_top, cuspMatrix_zero] at hf
  have hp := hf.periodic Complex.I
  have h1 : 0 < (Complex.I + ((1 : ℕ) : ℝ)).im := by simp
  have h2 : 0 < Complex.I.im := by simp
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos h1, ofComplex_apply_of_im_pos h2,
    SL_slash_apply, modular_S_smul, coe_mk, neg_zero, zpow_zero, mul_one,
    Function.Periodic.qParam] at hp
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hp
  have hI : (-(Complex.I + ((1 : ℕ) : ℝ)))⁻¹ = (-1 + Complex.I) / 2 := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    push_cast
    linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  rw [hI] at hn
  have hre := congrArg Complex.re hn
  simp at hre

end ModularForm
