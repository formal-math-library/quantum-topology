import Canon.NumberTheory.ModularForms.ModularCurve.LevelN

open Matrix OnePoint Filter Topology ModularCurve ExtendedUpperHalfPlane
open scoped MatrixGroups UpperHalfPlane CongruenceSubgroup

noncomputable section

namespace ModularForms.LevelNSanity

/-- `Im (γ i) ≤ 1` for every `γ ∈ SL(2, ℤ)`: `Im (γ i) = 1 / (c² + d²)` and `(c, d) ≠ 0`. -/
lemma im_smul_I_le_one (γ : SL(2, ℤ)) : (γ • UpperHalfPlane.I).im ≤ 1 := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [det_fin_two] at this
  have hcd : (1 : ℤ) ≤ γ 1 0 ^ 2 + γ 1 1 ^ 2 := by
    rcases eq_or_ne (γ 1 0) 0 with hc | hc
    · have hd : γ 1 1 ≠ 0 := by
        rintro hd
        rw [hc, hd] at hdet
        simp at hdet
      have := lt_of_le_of_ne (sq_nonneg (γ 1 1)) (Ne.symm (pow_ne_zero 2 hd))
      linarith [sq_nonneg (γ 1 0)]
    · have := lt_of_le_of_ne (sq_nonneg (γ 1 0)) (Ne.symm (pow_ne_zero 2 hc))
      linarith [sq_nonneg (γ 1 1)]
  have hn : Complex.normSq (((γ 1 0 : ℤ) : ℂ) * (UpperHalfPlane.I : ℂ) + ((γ 1 1 : ℤ) : ℂ)) =
      ((γ 1 0 ^ 2 + γ 1 1 ^ 2 : ℤ) : ℝ) := by
    simp [Complex.normSq_apply, UpperHalfPlane.coe_I]
    ring
  have hcd' : (1 : ℝ) ≤ ((γ 1 0 ^ 2 + γ 1 1 ^ 2 : ℤ) : ℝ) := by exact_mod_cast hcd
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, hn, UpperHalfPlane.I_im,
    div_le_one (by linarith)]
  exact hcd'

/-- A point of `ℍ` of imaginary part `> 1` is not `Γ(N)`-equivalent to `i`. -/
lemma Y_mk_ne_mk_I_of_one_lt (N : ℕ) {z : ℍ} (hz : 1 < z.im) :
    Y.mk N z ≠ Y.mk N UpperHalfPlane.I := by
  intro h
  obtain ⟨⟨γ, _⟩, hγ⟩ :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  have hγ' : γ • UpperHalfPlane.I = z := hγ
  have := im_smul_I_le_one γ
  rw [hγ'] at this
  linarith

open Classical in
/-- The indicator function of the point `Γ(N) i` of `Y(N)`. -/
def indicatorI (N : ℕ) : Y N → ℂ :=
  fun y => if y = Y.mk N UpperHalfPlane.I then 1 else 0

/-- `z` and `z + N` are the same point of `Y(N)`: `(1 N; 0 1) ∈ Γ(N)`. -/
theorem Y_mk_T_pow_smul (N : ℕ) (z : ℍ) :
    Y.mk N (ModularGroup.T ^ (N : ℤ) • z) = Y.mk N z := by
  have hT : ModularGroup.T ^ (N : ℤ) ∈ Γ(N) := by
    simpa using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma (N : ℤ) N dvd_rfl
  exact Quotient.sound (MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr ⟨⟨_, hT⟩, rfl⟩))

/-- `i` and `i + 1` are distinct points of `Y(2)`: `(1 1; 0 1) ∉ Γ(2)`, and no element of `Γ(2)`
sends `i` to `i + 1`. -/
theorem Y_two_I_ne_T_smul_I :
    Y.mk 2 UpperHalfPlane.I ≠ Y.mk 2 (ModularGroup.T • UpperHalfPlane.I) := by
  intro h
  obtain ⟨⟨γ, hγ⟩, hγI⟩ :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h.symm))
  have hγI' : γ • UpperHalfPlane.I = ModularGroup.T • UpperHalfPlane.I := hγI
  have hden : ((γ 1 0 : ℂ) * Complex.I + γ 1 1) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    have hdet := γ.det_coe
    rw [det_fin_two, hre, him] at hdet
    simp at hdet
  have h1 : ((γ 0 0 : ℂ) * Complex.I + γ 0 1) / ((γ 1 0 : ℂ) * Complex.I + γ 1 1) =
      1 + Complex.I := by
    have : ((γ • UpperHalfPlane.I : ℍ) : ℂ) = ((ModularGroup.T • UpperHalfPlane.I : ℍ) : ℂ) := by
      rw [hγI']
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.modular_T_smul,
      UpperHalfPlane.coe_vadd] at this
    simpa [UpperHalfPlane.coe_I] using this
  rw [div_eq_iff hden] at h1
  have hre := congrArg Complex.re h1
  simp at hre
  have hb : ((γ 0 1 : ℤ) : ℝ) = ((γ 1 1 - γ 1 0 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hb' : γ 0 1 = γ 1 1 - γ 1 0 := Int.cast_injective hb
  rw [CongruenceSubgroup.Gamma_mem, hb'] at hγ
  obtain ⟨_, h01, h10, h11⟩ := hγ
  push_cast at h01
  rw [h10, h11] at h01
  exact absurd h01 (by decide)

/-- The indicator function of the point `Γ(N) i` is holomorphic on `Y(N) ∖ {Γ(N) i}`. -/
theorem indicatorI_isHolomorphicOn_compl (N : ℕ) :
    Y.IsHolomorphicOn (indicatorI N) {Y.mk N UpperHalfPlane.I}ᶜ := by
  show DifferentiableOn ℂ _ _
  refine (differentiableOn_const (0 : ℂ)).congr ?_
  rintro _ ⟨w, hw, rfl⟩
  change indicatorI N (Y.mk N (UpperHalfPlane.ofComplex (w : ℂ))) = 0
  rw [UpperHalfPlane.ofComplex_apply]
  exact if_neg hw

/-- The indicator function of the point `Γ(N) i` is not holomorphic on `Y(N)`: its lift to `ℍ`
is `1` at `i` and `0` at `t i` for every `t > 1`. -/
theorem indicatorI_not_isHolomorphicOn_univ (N : ℕ) :
    ¬ Y.IsHolomorphicOn (indicatorI N) Set.univ := by
  intro h
  set g := indicatorI N ∘ Y.mk N ∘ UpperHalfPlane.ofComplex with hg
  have hopen : IsOpen (((↑) : ℍ → ℂ) '' (Y.mk N ⁻¹' Set.univ)) := by
    rw [Set.preimage_univ]
    exact UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_univ
  have hI : Complex.I ∈ ((↑) : ℍ → ℂ) '' (Y.mk N ⁻¹' Set.univ) :=
    ⟨UpperHalfPlane.I, Set.mem_univ _, rfl⟩
  have h' : DifferentiableOn ℂ g (((↑) : ℍ → ℂ) '' (Y.mk N ⁻¹' Set.univ)) := h
  have hcont : ContinuousAt g Complex.I :=
    (h'.differentiableAt (hopen.mem_nhds hI)).continuousAt
  have hgI : g Complex.I = 1 := by
    change indicatorI N (Y.mk N (UpperHalfPlane.ofComplex Complex.I)) = 1
    rw [← UpperHalfPlane.coe_I, UpperHalfPlane.ofComplex_apply]
    exact if_pos rfl
  have hp : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] (1 : ℝ)) (𝓝 Complex.I) := by
    have hc : Continuous (fun t : ℝ => (t : ℂ) * Complex.I) := by fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 1, g ((t : ℂ) * Complex.I) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 1 < t := ht
    have him : 0 < ((t : ℂ) * Complex.I).im := by simp; linarith
    change indicatorI N (Y.mk N (UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I))) = 0
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
    refine if_neg (Y_mk_ne_mk_I_of_one_lt N ?_)
    change 1 < ((t : ℂ) * Complex.I).im
    simpa using ht'
  have h1 : Tendsto (g ∘ fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have := hcont.tendsto.comp hp
    rwa [hgI] at this
  have h0 : Tendsto (g ∘ fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] (1 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm)
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-- `X(1)` has a single cusp: every cusp is identified with `∞`. -/
theorem X_one_cusp (c : OnePoint ℚ) : X.mk 1 (cusp c) = X.mk 1 (cusp ∞) := by
  obtain ⟨g, hg⟩ := c.exists_mem_SL2 ℤ
  refine Quotient.sound (MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr ⟨⟨g, CongruenceSubgroup.mem_Gamma_one g⟩, ?_⟩))
  change (Sum.inr (SpecialLinearGroup.mapGL ℚ g • ∞) : ℍ ⊕ OnePoint ℚ) = Sum.inr c
  rw [hg]

/-- The cusps `∞` and `0` are distinct points of `X(2)`: no element of `Γ(2)` has `a = 0`. -/
theorem X_two_infty_ne_zero :
    X.mk 2 (cusp ∞) ≠ X.mk 2 (cusp ((0 : ℚ) : OnePoint ℚ)) := by
  intro h
  obtain ⟨⟨γ, hγ⟩, hγ0⟩ :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h.symm))
  have h2 : (Sum.inr (SpecialLinearGroup.mapGL ℚ γ • ∞) : ℍ ⊕ OnePoint ℚ) =
      Sum.inr ((0 : ℚ) : OnePoint ℚ) := hγ0
  have h0 := Sum.inr_injective h2
  rw [smul_infty_eq_ite] at h0
  split_ifs at h0 with hc
  · exact infty_ne_coe _ h0
  · have hc' : γ 1 0 ≠ 0 := by simpa using hc
    have h0' := coe_injective h0
    simp only [div_eq_zero_iff] at h0'
    have ha : γ 0 0 = 0 := by
      rcases h0' with h0' | h0'
      · simpa using h0'
      · exact absurd (by simpa using h0') hc'
    rw [CongruenceSubgroup.Gamma_mem, ha] at hγ
    have h00 := hγ.1
    rw [Int.cast_zero] at h00
    exact absurd h00 (by decide)

/-- The cusps `0` and `1` are distinct points of `X(2)` (they are identified in `X₀(2)`): no
element of `Γ(2)` has `b = d`. -/
theorem X_two_zero_ne_one :
    X.mk 2 (cusp ((0 : ℚ) : OnePoint ℚ)) ≠ X.mk 2 (cusp ((1 : ℚ) : OnePoint ℚ)) := by
  intro h
  obtain ⟨⟨γ, hγ⟩, hγ1⟩ :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h.symm))
  have h2 : (Sum.inr (SpecialLinearGroup.mapGL ℚ γ • ((0 : ℚ) : OnePoint ℚ)) :
      ℍ ⊕ OnePoint ℚ) = Sum.inr ((1 : ℚ) : OnePoint ℚ) := hγ1
  have h1 := Sum.inr_injective h2
  rw [smul_some_eq_ite] at h1
  split_ifs at h1 with hd
  · exact infty_ne_coe _ h1
  · have hd' : (γ 1 1 : ℚ) ≠ 0 := by simpa using hd
    have h1' := coe_injective h1
    simp only [mul_zero, zero_add] at h1'
    have hbd : ((γ 0 1 : ℤ) : ℚ) = ((γ 1 1 : ℤ) : ℚ) := by
      have := (div_eq_one_iff_eq (by simpa using hd')).mp h1'
      simpa using this
    have hbd' : γ 0 1 = γ 1 1 := Int.cast_injective hbd
    rw [CongruenceSubgroup.Gamma_mem, hbd'] at hγ
    obtain ⟨_, h01, _, h11⟩ := hγ
    rw [h11] at h01
    exact absurd h01 (by decide)

/-- A function on `ℍ`, meromorphic on `ℍ` and invariant under `SL(2, ℤ)`, which for
`Im z > A` equals `F(q)`, `q = e^{2πiz}`, with `F` meromorphic at `q = 0` (a Laurent expansion
`Σ_{n ≥ n₀} aₙ qⁿ` with finitely many negative terms) is a modular function of level `1`. -/
theorem isModularFunction_one_of_qExpansion (f : ℍ → ℂ) (F : ℂ → ℂ) (A : ℝ)
    (hmero : MeromorphicOn (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im})
    (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), f (γ • z) = f z) (hF : MeromorphicAt F 0)
    (hq : ∀ z : ℍ, A < z.im → f z = F (Function.Periodic.qParam 1 z)) :
    UpperHalfPlane.IsModularFunction 1 f where
  meromorphicOn := hmero
  smul_eq γ _ z := hinv γ z
  meromorphicAt_cusp g := by
    refine hF.congr ?_
    set B := max A 0
    have hr : 0 < Real.exp (-2 * Real.pi * B) := Real.exp_pos _
    have hball : ∀ᶠ q in 𝓝 (0 : ℂ), ‖q‖ < Real.exp (-2 * Real.pi * B) :=
      (continuous_norm.tendsto (0 : ℂ)).eventually (gt_mem_nhds (by rw [norm_zero]; exact hr))
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with q hq1 hq0
    have hq0' : q ≠ 0 := hq0
    have hlog : Real.log ‖q‖ < -2 * Real.pi * B :=
      (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hq0')).mpr hq1
    have hw : B < (Function.Periodic.invQParam 1 q).im := by
      rw [Function.Periodic.im_invQParam,
        show -(1 : ℝ) / (2 * Real.pi) * Real.log ‖q‖ = -Real.log ‖q‖ / (2 * Real.pi) by ring,
        lt_div_iff₀ (by positivity)]
      linarith
    have hpos : 0 < (Function.Periodic.invQParam 1 q).im :=
      lt_of_le_of_lt (le_max_right _ _) hw
    simp only [Nat.cast_one]
    rw [hinv, UpperHalfPlane.ofComplex_apply_of_im_pos hpos, hq _ ?_]
    · change F q = F (Function.Periodic.qParam 1 (Function.Periodic.invQParam 1 q))
      rw [Function.Periodic.qParam_right_inv one_ne_zero hq0']
    · exact lt_of_le_of_lt (le_max_left _ _) hw

/-- Non-instance: the coordinate `z ↦ z` is not a modular function of any level `N ≥ 1`: it is
holomorphic, but not invariant under `(1 N; 0 1) ∈ Γ(N)`. -/
theorem not_isModularFunction_coe (N : ℕ) [NeZero N] :
    ¬ UpperHalfPlane.IsModularFunction N (fun z : ℍ => (z : ℂ)) := by
  intro h
  have hT : ModularGroup.T ^ (N : ℤ) ∈ Γ(N) := by
    simpa using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma (N : ℤ) N dvd_rfl
  have := h.smul_eq _ hT UpperHalfPlane.I
  simp only [ModularGroup.coe_T_zpow_smul_eq] at this
  have hN : N = 0 := by simpa using this
  exact NeZero.ne N hN

end ModularForms.LevelNSanity
