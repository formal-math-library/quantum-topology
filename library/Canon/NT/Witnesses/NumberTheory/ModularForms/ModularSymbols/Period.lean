import Canon.NumberTheory.ModularForms.ModularSymbols.Period
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.Modular
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.ModularSymbols.Period

local notation "Δ" => ModularForm.discriminant

section Analytic
open Complex Metric Filter Topology MeasureTheory Set

theorem mem_ball_I_mul_iff {r : ℝ} (hr : 0 < r) (z : ℂ) :
    z ∈ ball (I * r) r ↔ z.re ^ 2 + z.im ^ 2 < 2 * r * z.im := by
  rw [mem_ball, dist_eq, ← sq_lt_sq₀ (norm_nonneg _) hr.le, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [sub_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
    sub_im, mul_im, one_mul, zero_add]
  constructor <;> intro h <;> nlinarith

theorem exists_primitive_upperHalfPlane {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.im}) :
    ∃ F : ℂ → ℂ, ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z := by
  have hU (n : ℕ) : ball (I * (n + 1 : ℝ)) (n + 1) ⊆ {z | 0 < z.im} := fun z hz => by
    rw [mem_ball_I_mul_iff (by positivity)] at hz
    by_contra h
    simp only [Set.mem_ofPred_eq, not_lt] at h
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hmono {n m : ℕ} (h : n ≤ m) :
      ball (I * (n + 1 : ℝ)) (n + 1) ⊆ ball (I * (m + 1 : ℝ)) (m + 1) := fun z hz => by
    have him := hU n hz
    rw [mem_ball_I_mul_iff (by positivity)] at hz ⊢
    have : (n : ℝ) ≤ m := by exact_mod_cast h
    simp only [Set.mem_ofPred_eq] at him
    nlinarith
  have hI (n : ℕ) : I ∈ ball (I * (n + 1 : ℝ)) (n + 1) := by
    rw [mem_ball_I_mul_iff (by positivity)]
    simp
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  choose g hg0 hg using fun n : ℕ =>
    ((hf.mono (hU n)).isExactOn_ball).with_val_at I 0
  have hagree {n m : ℕ} (h : n ≤ m) : Set.EqOn (g n) (g m) (ball (I * (n + 1 : ℝ)) (n + 1)) :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
      (fun z hz => (hg n z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hg m z (hmono h hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => by rw [(hg n z hz).deriv, (hg m z (hmono h hz)).deriv]) (hI n)
      ((hg0 n).trans (hg0 m).symm)
  let N : ℂ → ℕ := fun z => ⌈(z.re ^ 2 + z.im ^ 2) / (2 * z.im)⌉₊
  have hN (z : ℂ) (hz : 0 < z.im) : z ∈ ball (I * (N z + 1 : ℝ)) (N z + 1) := by
    rw [mem_ball_I_mul_iff (by positivity)]
    have h1 := Nat.le_ceil ((z.re ^ 2 + z.im ^ 2) / (2 * z.im))
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨fun z => g (N z) z, fun z hz => ?_⟩
  refine (hg (N z) z (hN z hz)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds (hN z hz)] with w hw
  have hw0 := hU _ hw
  rcases le_total (N w) (N z) with h | h
  · exact hagree h (hN w hw0)
  · exact (hagree h hw).symm

/-- FTC along the vertical ray `a + i t`, `t > 0`. -/
theorem ray_limits {F h : ℂ → ℂ} (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (h z) z)
    (a : ℝ)
    (hi : IntegrableOn (fun t : ℝ => h (a + I * t) * I) (Ioi 0)) :
    ∃ V L : ℂ, Tendsto (fun t : ℝ => F (a + I * t)) (𝓝[>] 0) (𝓝 V) ∧
      Tendsto (fun t : ℝ => F (a + I * t)) atTop (𝓝 L) ∧
      ∫ t in Ioi (0 : ℝ), h (a + I * t) * I = L - V := by
  set g : ℝ → ℂ := fun t => h (a + I * t) * I
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t : ℝ => F (a + I * t)) (g t) t := by
    have h1 : HasDerivAt (fun t : ℝ => (a : ℂ) + I * t) I t := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_mul I).const_add (a : ℂ) |>.comp_ofReal
    have him : 0 < ((a : ℂ) + I * t).im := by simpa using ht
    exact (hF _ him).comp t h1
  have hint (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      ∫ t in x..y, g t = F (a + I * y) - F (a + I * x) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t ?_) ?_
    · rcases Set.mem_uIcc.1 ht with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
    · refine IntegrableOn.intervalIntegrable (hi.mono_set fun t ht => ?_)
      rcases Set.mem_uIcc.1 ht with ⟨h1, -⟩ | ⟨h1, -⟩ <;> (simp only [mem_Ioi]; linarith)
  have hup : Tendsto (fun T : ℝ => F (a + I * T)) atTop
      (𝓝 (F (a + I * (1 : ℝ)) + ∫ t in Ioi (1 : ℝ), g t)) := by
    have := intervalIntegral_tendsto_integral_Ioi 1 (hi.mono_set (Ioi_subset_Ioi zero_le_one))
      tendsto_id
    refine (tendsto_const_nhds.add this).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [id, hint 1 T one_pos hT]; ring
  have hIcc : IntegrableOn g (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
    exact hi.mono_set Ioc_subset_Ioi_self
  have hcont := (intervalIntegral.continuousOn_primitive_interval hIcc)
  have hc0 : Tendsto (fun x : ℝ => ∫ t in (0 : ℝ)..x, g t) (𝓝[>] 0) (𝓝 0) := by
    have := (hcont 0 left_mem_uIcc).tendsto
    simp only [intervalIntegral.integral_same] at this
    refine this.mono_left (nhdsWithin_le_iff.2 ?_)
    rw [uIcc_of_le zero_le_one]
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx using ⟨hx.1.le, hx.2.le⟩
  have hlow : Tendsto (fun t : ℝ => F (a + I * t)) (𝓝[>] 0)
      (𝓝 (F (a + I * (1 : ℝ)) - ∫ t in (0 : ℝ)..1, g t)) := by
    have : Tendsto (fun x : ℝ => F (a + I * (1 : ℝ)) - ((∫ t in (0 : ℝ)..1, g t) -
        ∫ t in (0 : ℝ)..x, g t)) (𝓝[>] 0)
        (𝓝 (F (a + I * (1 : ℝ)) - ((∫ t in (0 : ℝ)..1, g t) - 0))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.sub hc0)
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := g)
      (IntegrableOn.intervalIntegrable (a := 0) (b := x) (hIcc.mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1.le]
        exact Icc_subset_Icc le_rfl hx.2.le)))
      (IntegrableOn.intervalIntegrable (a := x) (b := 1) (hIcc.mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le hx.2.le]
        exact Icc_subset_Icc hx.1.le le_rfl)))
    rw [← hadd, hint x 1 hx.1 one_pos]
    ring
  refine ⟨_, _, hlow, hup, ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one)),
    intervalIntegral.integral_of_le zero_le_one]
  ring

/-- Points of the cone `|re w - a| ≤ im w ≤ δ` approaching `a`: the primitive has the ray
limit. -/
theorem cone_limit {F h : ℂ → ℂ} (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (h z) z) (a : ℝ)
    {M : ℝ} {V : ℂ} {δr : ℝ}
    (hb : ∀ w : ℂ, 0 < w.im → w.im ≤ δr → |w.re - a| ≤ w.im → ‖h w‖ ≤ M)
    (hV : Tendsto (fun t : ℝ => F (a + I * t)) (𝓝[>] 0) (𝓝 V)) {ι : Type*} {l : Filter ι}
    {z : ι → ℂ} (hz : Tendsto (fun i => (z i).im) l (𝓝[>] 0))
    (hcone : ∀ᶠ i in l, (z i).im ≤ δr ∧ |(z i).re - a| ≤ (z i).im) :
    Tendsto (fun i => F (z i)) l (𝓝 V) := by
  have h1 : Tendsto (fun i => F (a + I * (z i).im)) l (𝓝 V) := hV.comp hz
  have hz0 : Tendsto (fun i => (z i).im) l (𝓝 0) := hz.mono_right nhdsWithin_le_nhds
  have hpos : ∀ᶠ i in l, 0 < (z i).im := hz.eventually self_mem_nhdsWithin
  have h2 : Tendsto (fun i => F (z i) - F (a + I * (z i).im)) l (𝓝 0) := by
    have hM : Tendsto (fun i => M * (z i).im) l (𝓝 0) := by
      simpa using hz0.const_mul M
    refine squeeze_zero_norm' ?_ hM
    filter_upwards [hcone, hpos] with i ⟨hi1, hi2⟩ hi0
    set y := (z i).im
    set s := segment ℝ ((a : ℂ) + I * y) (z i)
    have hs : ∀ w ∈ s, w.im = y ∧ |w.re - a| ≤ |(z i).re - a| := by
      rintro w ⟨u, v, hu, hv, huv, rfl⟩
      simp only [add_im, mul_im, ofReal_re, ofReal_im, add_re, mul_re, I_re, I_im]
      simp [y]
      constructor
      · rw [← add_mul, huv, one_mul]
      · have : u * a + v * (z i).re - a = v * ((z i).re - a) := by
          rw [show u = 1 - v by linarith]; ring
        rw [this, abs_mul, abs_of_nonneg hv]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (s := s) (C := M)
      (fun w hw => (hF w (by rw [(hs w hw).1]; exact hi0)).hasDerivWithinAt)
      (fun w hw => hb w (by rw [(hs w hw).1]; exact hi0) (by rw [(hs w hw).1]; exact hi1)
        (by rw [(hs w hw).1]; exact (hs w hw).2.trans hi2))
      (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hb (z i) hi0 hi1 hi2)
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    have : z i - (a + I * y) = ((z i).re - a : ℝ) := by
      apply Complex.ext <;> simp [y]
    rw [this, Complex.norm_real, Real.norm_eq_abs]; exact hi2
  simpa using h1.add h2

end Analytic

section Disc
open Complex Filter Topology UpperHalfPlane MatrixGroups
open scoped Real

theorem disc_smul (σ : SL(2, ℤ)) (τ : ℍ) :
    Δ (σ • τ) = ((σ 1 0 : ℂ) * τ + σ 1 1) ^ 12 * Δ τ := by
  have := SlashInvariantForm.slash_action_eqn_SL'' (Γ := ⊤) (k := 12)
    (CuspForm.mcast rfl CuspForm.discriminant (by simp [MonoidHom.range_eq_map]) :
      CuspForm (((⊤ : Subgroup SL(2, ℤ))) : Subgroup (GL (Fin 2) ℝ)) 12)
    (Subgroup.mem_top σ) τ
  refine this.trans ?_
  simp only [denom]
  push_cast
  rfl

theorem disc_expBound : ∃ A C : ℝ, 0 < A ∧ ∀ τ : ℍ, A ≤ τ.im →
    ‖Δ τ‖ ≤ C * Real.exp (-2 * π * τ.im) := by
  obtain ⟨C, hC⟩ := (CuspFormClass.exp_decay_atImInfty (h := 1) CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL).bound
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 hC
  refine ⟨max A 1, C, by positivity, fun τ hτ => ?_⟩
  have := hA τ ((le_max_left _ _).trans hτ)
  simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using this

theorem disc_coneBound (a : ℚ) : ∃ δ > (0 : ℝ), ∃ M : ℝ, ∀ τ : ℍ, τ.im ≤ δ →
    |τ.re - a| ≤ τ.im → ‖Δ τ‖ ≤ M := by
  obtain ⟨A, C, hA, hC⟩ := disc_expBound
  set q : ℝ := (a.den : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hcop : IsCoprime (a.den : ℤ) (-a.num) := by
    rw [IsCoprime.neg_right_iff, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
    rw [Int.gcd, Int.natAbs_natCast]; exact a.reduced
  obtain ⟨σ, -, hσ⟩ := ModularGroup.bottom_row_surj (R := ℤ) (Set.mem_ofPred.2 (show
    IsCoprime ((![(a.den : ℤ), -a.num] : Fin 2 → ℤ) 0) (![(a.den : ℤ), -a.num] 1)
      from hcop))
  have h10 : σ 1 0 = a.den := by simpa using congr_fun hσ 0
  have h11 : σ 1 1 = -a.num := by simpa using congr_fun hσ 1
  refine ⟨1 / (2 * q ^ 2 * A), by positivity, C * (2 * q ^ 2) ^ 6 * (Nat.factorial 12 /
    (2 * π) ^ 12), fun τ hτ hcone => ?_⟩
  set y := τ.im
  have hy := τ.im_pos
  have hden : ((σ 1 0 : ℂ) * τ + σ 1 1) = q * ((τ : ℂ) - a) := by
    rw [h10, h11, hq]; push_cast
    rw [Rat.cast_def]; field_simp; ring
  set N := Complex.normSq ((σ 1 0 : ℂ) * τ + σ 1 1) with hN
  have hNeq : N = q ^ 2 * ((τ.re - a) ^ 2 + y ^ 2) := by
    rw [hN, hden, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_apply]
    simp [y]; ring
  have hNlo : q ^ 2 * y ^ 2 ≤ N := by rw [hNeq]; nlinarith [sq_nonneg (τ.re - a)]
  have hNhi : N ≤ 2 * q ^ 2 * y ^ 2 := by
    rw [hNeq]; have := sq_le_sq' (abs_le.1 hcone).1 (abs_le.1 hcone).2; nlinarith
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hNlo
  set u := (σ • τ).im
  have hu : u = y / N := by
    simp only [u, ModularGroup.im_smul_eq_div_normSq]; rfl
  have hu1 : 1 / (2 * q ^ 2 * y) ≤ u := by
    rw [hu, div_le_div_iff₀ (by positivity) hNpos]; nlinarith
  have huA : A ≤ u := by
    refine le_trans ?_ hu1
    rw [le_div_iff₀ (by positivity)]
    have : y * (2 * q ^ 2 * A) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hτ; linarith
    linarith
  have hu0 : 0 < u := lt_of_lt_of_le hA huA
  have hmod := disc_smul σ τ
  have hne : ((σ 1 0 : ℂ) * τ + σ 1 1) ≠ 0 := by
    intro h0; rw [← Complex.normSq_eq_zero, ← hN] at h0; linarith
  have hΔ : Δ τ = Δ (σ • τ) / ((σ 1 0 : ℂ) * τ + σ 1 1) ^ 12 := by
    rw [hmod]; field_simp
  have hnorm12 : ‖((σ 1 0 : ℂ) * τ + σ 1 1) ^ 12‖ = N ^ 6 := by
    rw [norm_pow, hN, Complex.normSq_eq_norm_sq]; ring
  rw [hΔ, norm_div, hnorm12, div_le_iff₀ (by positivity)]
  have hexp := hC (σ • τ) huA
  have hNinv : 1 ≤ N * (2 * q ^ 2 * u ^ 2) := by
    have h1 : 1 ≤ 2 * q ^ 2 * y * u := by
      rw [div_le_iff₀ (by positivity)] at hu1; linarith
    have h2 : N * u = y := by rw [hu]; field_simp
    nlinarith
  have hfac : (2 * π * u) ^ 12 / (Nat.factorial 12) ≤ Real.exp (2 * π * u) :=
    Real.pow_div_factorial_le_exp _ (by positivity) 12
  have hfac' : u ^ 12 * Real.exp (-2 * π * u) ≤ Nat.factorial 12 / (2 * π) ^ 12 := by
    rw [div_le_iff₀ (by positivity)] at hfac
    rw [le_div_iff₀ (by positivity)]
    have : Real.exp (-2 * π * u) * Real.exp (2 * π * u) = 1 := by
      rw [← Real.exp_add]; simp
    have hC0 : 0 ≤ Real.exp (-2 * π * u) := (Real.exp_pos _).le
    calc u ^ 12 * Real.exp (-2 * π * u) * (2 * π) ^ 12
        = (2 * π * u) ^ 12 * Real.exp (-2 * π * u) := by ring
      _ ≤ Real.exp (2 * π * u) * Nat.factorial 12 * Real.exp (-2 * π * u) :=
          mul_le_mul_of_nonneg_right hfac hC0
      _ = Nat.factorial 12 := by rw [mul_comm, ← mul_assoc, this, one_mul]
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hexp) (Real.exp_pos _)
  have hN6 : 1 ≤ N ^ 6 * (2 * q ^ 2) ^ 6 * u ^ 12 := by
    have := pow_le_pow_left₀ zero_le_one hNinv 6
    calc (1 : ℝ) = 1 ^ 6 := by ring
      _ ≤ (N * (2 * q ^ 2 * u ^ 2)) ^ 6 := this
      _ = _ := by ring
  calc ‖Δ (σ • τ)‖ ≤ C * Real.exp (-2 * π * u) := hexp
    _ ≤ C * Real.exp (-2 * π * u) * (N ^ 6 * (2 * q ^ 2) ^ 6 * u ^ 12) :=
        le_mul_of_one_le_right (by positivity) hN6
    _ = C * (2 * q ^ 2) ^ 6 * (u ^ 12 * Real.exp (-2 * π * u)) * N ^ 6 := by ring
    _ ≤ C * (2 * q ^ 2) ^ 6 * (Nat.factorial 12 / (2 * π) ^ 12) * N ^ 6 := by gcongr

end Disc

section RayInt
open Complex Filter Topology MatrixGroups MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Real

theorem disc_diffOn : DifferentiableOn ℂ (fun z => Δ (ofComplex z)) {z | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff).1 (ModularFormClass.holo CuspForm.discriminant)

theorem ray_im (a t : ℝ) : ((a : ℂ) + I * t).im = t := by simp
theorem ray_re (a t : ℝ) : ((a : ℂ) + I * t).re = a := by simp

theorem ray_continuousOn (a : ℝ) (j : ℕ) : ContinuousOn
    (fun t : ℝ => Δ (ofComplex ((a : ℂ) + I * t)) * ((a : ℂ) + I * t) ^ j * I) (Ioi 0) := by
  refine ContinuousOn.mul (ContinuousOn.mul ?_ (by fun_prop)) continuousOn_const
  refine disc_diffOn.continuousOn.comp (by fun_prop) fun t ht => ?_
  simpa using ht

theorem ray_integrable (hexp : ∃ A C : ℝ, 0 < A ∧ ∀ τ : ℍ, A ≤ τ.im →
      ‖Δ τ‖ ≤ C * Real.exp (-2 * π * τ.im))
    (a : ℝ)
    (hcone : ∃ δ > (0 : ℝ), ∃ M : ℝ, ∀ τ : ℍ, τ.im ≤ δ → |τ.re - a| ≤ τ.im → ‖Δ τ‖ ≤ M)
    (j : ℕ) : IntegrableOn
    (fun t : ℝ => Δ (ofComplex ((a : ℂ) + I * t)) * ((a : ℂ) + I * t) ^ j * I) (Ioi 0) := by
  obtain ⟨A, C, hA, hC⟩ := hexp
  obtain ⟨δ, hδ, M, hM⟩ := hcone
  set f := fun t : ℝ => Δ (ofComplex ((a : ℂ) + I * t)) * ((a : ℂ) + I * t) ^ j * I
  set B := max (max A |a|) δ + 1
  have hδB : δ ≤ B := by have := le_max_right (max A |a|) δ; simp only [B]; linarith
  have hAB : A ≤ B := by
    have := le_max_left (max A |a|) δ; have := le_max_left A |a|; simp only [B]; linarith
  have haB : |a| ≤ B := by
    have := le_max_left (max A |a|) δ; have := le_max_right A |a|; simp only [B]; linarith
  have hofc (t : ℝ) (ht : 0 < t) : ((ofComplex ((a : ℂ) + I * t) : ℍ) : ℂ) = a + I * t :=
    by rw [ofComplex_apply_of_im_pos (show 0 < ((a : ℂ) + I * t).im by simpa using ht)]
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖((a : ℂ) + I * t)‖ ≤ |a| + t := by
    refine (norm_add_le _ _).trans ?_
    simp [abs_of_nonneg ht]
  have h1 : IntegrableOn f (Ioc 0 δ) := by
    refine Integrable.mono' (g := fun _ => M * (|a| + δ) ^ j) (integrableOn_const (by simp))
      ((ray_continuousOn a j).mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_))
    have hτ := hM (ofComplex ((a : ℂ) + I * t))
      (by rw [UpperHalfPlane.im, hofc t ht.1]; simpa using ht.2)
      (by rw [UpperHalfPlane.im, UpperHalfPlane.re, hofc t ht.1]; simp [ht.1.le])
    simp only [f, norm_mul, norm_pow, Complex.norm_I, mul_one]
    exact mul_le_mul hτ (pow_le_pow_left₀ (norm_nonneg _) ((hnorm t ht.1.le).trans
      (by linarith [ht.2])) j) (by positivity) ((norm_nonneg _).trans hτ)
  have h2 : IntegrableOn f (Icc δ B) :=
    ((ray_continuousOn a j).mono fun t ht => lt_of_lt_of_le hδ ht.1).integrableOn_compact
      isCompact_Icc
  have hg : IntegrableOn (fun t : ℝ => C * 2 ^ j * (t ^ j * Real.exp (-2 * π * t))) (Ioi B) := by
    refine Integrable.const_mul (integrable_of_isBigO_exp_neg (b := π) Real.pi_pos
      (by fun_prop) ?_) _
    have := (isLittleO_pow_exp_pos_mul_atTop j Real.pi_pos).isBigO.mul
      (Asymptotics.isBigO_refl (fun t : ℝ => Real.exp (-2 * π * t)) atTop)
    refine this.trans (Asymptotics.isBigO_of_le _ fun t => ?_)
    rw [← Real.exp_add]
    simp only [Real.norm_eq_abs, Real.abs_exp]
    ring_nf; rfl
  have h3 : IntegrableOn f (Ioi B) := by
    refine hg.mono' ((ray_continuousOn a j).mono (fun t ht => lt_of_lt_of_le (by linarith)
      (le_of_lt (mem_Ioi.1 ht))) |>.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := by
      have : (0 : ℝ) < B := by linarith
      linarith [mem_Ioi.1 ht]
    have hτ := hC (ofComplex ((a : ℂ) + I * t))
      (by rw [UpperHalfPlane.im, hofc t ht0]; simp; linarith [mem_Ioi.1 ht])
    rw [UpperHalfPlane.im, hofc t ht0, ray_im] at hτ
    simp only [f, norm_mul, norm_pow, Complex.norm_I, mul_one]
    have hp : ‖((a : ℂ) + I * t)‖ ^ j ≤ 2 ^ j * t ^ j := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hnorm t ht0.le).trans (by
        linarith [mem_Ioi.1 ht])) j
    calc ‖Δ (ofComplex ((a : ℂ) + I * t))‖ * ‖((a : ℂ) + I * t)‖ ^ j
        ≤ (C * Real.exp (-2 * π * t)) * (2 ^ j * t ^ j) :=
          mul_le_mul hτ hp (by positivity) ((norm_nonneg _).trans hτ)
      _ = C * 2 ^ j * (t ^ j * Real.exp (-2 * π * t)) := by ring
  have hU : Ioi (0 : ℝ) = Ioc 0 δ ∪ Icc δ B ∪ Ioi B := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc, mem_Icc]
    constructor
    · intro ht
      by_cases h : t ≤ δ
      · exact Or.inl (Or.inl ⟨ht, h⟩)
      · by_cases h' : t ≤ B
        · exact Or.inl (Or.inr ⟨by linarith, h'⟩)
        · exact Or.inr (by linarith)
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | h) <;> linarith
  rw [hU]
  exact (h1.union h2).union h3

end RayInt

section Alg
open Matrix MvPolynomial CongruenceSubgroup Complex
open scoped MatrixGroups TensorProduct UpperHalfPlane
open UpperHalfPlane hiding I

theorem gamma1_one_top : Gamma1 ((1 : ℕ+) : ℕ) = ⊤ := by
  ext γ; simp [Gamma1_mem, eq_iff_true_of_subsingleton]

theorem gamma1_one_coe :
    ((Gamma1 ((1 : ℕ+) : ℕ) : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
  rw [gamma1_one_top]; simp [MonoidHom.range_eq_map]

/-- `Δ` as a weight-`12` form for `Γ₁(1)`. -/
def deltaForm : ModularForm (Gamma1 ((1 : ℕ+) : ℕ)) ((12 : ℕ) : ℤ) :=
  ModularForm.mcast (by norm_num) (CuspForm.discriminant : ModularForm 𝒮ℒ 12) gamma1_one_coe

theorem coe_deltaForm : ⇑deltaForm = Δ := rfl

theorem galoisConjugateSpan_deltaForm (g : ModularForm.galoisConjugateSpan deltaForm) :
    ∃ c : ℂ, ⇑g.1 = c • Δ := by
  obtain ⟨g, hg⟩ := g
  refine Submodule.span_induction
    (p := fun (g : ModularForm (Gamma1 ((1 : ℕ+) : ℕ)) ((12 : ℕ) : ℤ)) _ => ∃ c : ℂ, ⇑g = c • Δ)
    ?_ ⟨0, by rw [zero_smul]; rfl⟩
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [FunLike.coe_add, ha, hb, add_smul]⟩)
    (fun r _ _ ⟨a, ha⟩ => ⟨r * a, by rw [FunLike.coe_smul, ha, smul_smul]⟩) hg
  rintro g ⟨⟨c, rfl⟩, -⟩
  obtain ⟨a, ha⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve
    (CuspForm.mcast (by norm_num) c gamma1_one_coe.symm)
  refine ⟨a, funext fun τ => ?_⟩
  have := congrArg (fun f : CuspForm 𝒮ℒ 12 => f τ) ha
  exact this.symm.trans (by simp)

theorem constr_monomials {M : Type*} [AddCommGroup M] (f : (Fin 2 →₀ ℕ) → M)
    (P : MvPolynomial (Fin 2) ℤ) :
    (basisMonomials (Fin 2) ℤ).constr ℤ f P = ∑ m ∈ P.support, P.coeff m • f m := by
  rw [Module.Basis.constr_apply]; rfl

theorem aeval_two (z : ℂ) (P : MvPolynomial (Fin 2) ℤ) :
    aeval ![z, 1] P = ∑ m ∈ P.support, (Int.cast (P.coeff m) : ℂ) * z ^ (m 0) := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem conjPeriodIntegral_zero (j : ℕ) (α : OnePoint ℚ) :
    ModularSymbols.conjPeriodIntegral 0 j α = 0 := by
  induction α using OnePoint.rec <;> simp [ModularSymbols.conjPeriodIntegral]

/-- The boundary value `P {α} ↦ ∫_α^{i∞} F(z) P(z, 1) dz` as a sum over monomials. -/
theorem bper_tmul_single (F : ℍ → ℂ) (P : homogeneousSubmodule (Fin 2) ℤ 10)
    (α : OnePoint ℚ) :
    WeightBoundarySymbols.period 12 F 0 (P ⊗ₜ Finsupp.single α 1) =
      ∑ m ∈ (P : MvPolynomial (Fin 2) ℤ).support,
        (P : MvPolynomial (Fin 2) ℤ).coeff m • ModularSymbols.periodIntegral F (m 0) α := by
  rw [WeightBoundarySymbols.period]
  erw [TensorProduct.lift.tmul]
  rw [LinearMap.flip_apply, Finsupp.linearCombination_single, one_smul, LinearMap.comp_apply,
    Submodule.subtype_apply, constr_monomials]
  simp only [conjPeriodIntegral_zero, add_zero]

theorem period_tmul_symbol (F : ℍ → ℂ) (P : homogeneousSubmodule (Fin 2) ℤ 10)
    (α β : OnePoint ℚ) :
    WeightModularSymbols.period 12 F 0 (P ⊗ₜ ModularSymbols.symbol α β) =
      WeightBoundarySymbols.period 12 F 0 (P ⊗ₜ Finsupp.single α 1) -
        WeightBoundarySymbols.period 12 F 0 (P ⊗ₜ Finsupp.single β 1) := by
  have hb : ModularSymbols.toBoundary (ModularSymbols.symbol α β) =
      Finsupp.single β 1 - Finsupp.single α 1 := by
    show Finsupp.linearCombination ℤ (fun p : OnePoint ℚ × OnePoint ℚ =>
      Finsupp.single p.2 1 - Finsupp.single p.1 1) (Finsupp.single (α, β) 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  change -(WeightBoundarySymbols.period 12 F 0 (P ⊗ₜ ModularSymbols.toBoundary _)) = _
  rw [hb, TensorProduct.tmul_sub, map_sub]; ring

theorem rep_tmul_symbol (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) ℤ 10)
    (α β : OnePoint ℚ) :
    WeightModularSymbols.rep 12 g (P ⊗ₜ ModularSymbols.symbol α β) =
      ModularSymbols.polyRep ℤ 10 g P ⊗ₜ
        ModularSymbols.symbol (SpecialLinearGroup.mapGL ℚ g • α)
          (SpecialLinearGroup.mapGL ℚ g • β) := by
  show ModularSymbols.polyRep ℤ (12 - 2) g P ⊗ₜ (Submodule.Quotient.mk (Submodule.Quotient.mk
    (Finsupp.mapDomain (SpecialLinearGroup.mapGL ℚ g • ·) (Finsupp.single (α, β) 1))) :
      ModularSymbols) = _
  rw [Finsupp.mapDomain_single]
  rfl

/-- Invariance of the period of `F` under `g` follows from the symbol-level identity. -/
theorem period_rep_eq (F : ℍ → ℂ) (g : SL(2, ℤ))
    (h : ∀ (P : homogeneousSubmodule (Fin 2) ℤ 10) (α β : OnePoint ℚ),
      WeightModularSymbols.period 12 F 0 (WeightModularSymbols.rep 12 g
        (P ⊗ₜ ModularSymbols.symbol α β)) =
      WeightModularSymbols.period 12 F 0 (P ⊗ₜ ModularSymbols.symbol α β))
    (x : WeightModularSymbols 12) :
    WeightModularSymbols.period 12 F 0 (WeightModularSymbols.rep 12 g x) =
      WeightModularSymbols.period 12 F 0 x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul P s =>
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ s
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ s
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw =>
      rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, TensorProduct.tmul_add,
        map_add, map_add, map_add, hv, hw]
    | single p n =>
      have : (Submodule.Quotient.mk (Submodule.Quotient.mk (Finsupp.single p n)) :
          ModularSymbols) = n • ModularSymbols.symbol p.1 p.2 := by
        rw [ModularSymbols.symbol, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
          Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [this, TensorProduct.tmul_smul, map_zsmul, map_zsmul, map_zsmul, h]

end Alg

section Assembly
open Matrix MvPolynomial CongruenceSubgroup Complex Filter Topology MeasureTheory Set
open scoped MatrixGroups TensorProduct UpperHalfPlane
open UpperHalfPlane hiding I

/-- `P(z, 1)`. -/
def ev (P : homogeneousSubmodule (Fin 2) ℤ 10) (z : ℂ) : ℂ :=
  aeval ![z, 1] (P : MvPolynomial (Fin 2) ℤ)

/-- `Δ(z) P(z, 1)`, the integrand of the period of `Δ`. -/
def hP (P : homogeneousSubmodule (Fin 2) ℤ 10) (z : ℂ) : ℂ := Δ (ofComplex z) * ev P z

theorem ev_eq (P : homogeneousSubmodule (Fin 2) ℤ 10) :
    ev P = fun z => ∑ m ∈ (P : MvPolynomial (Fin 2) ℤ).support,
      (Int.cast ((P : MvPolynomial (Fin 2) ℤ).coeff m) : ℂ) * z ^ (m 0) :=
  funext fun z => aeval_two z _

theorem ev_differentiable (P : homogeneousSubmodule (Fin 2) ℤ 10) :
    Differentiable ℂ (ev P) := by
  rw [ev_eq]; fun_prop

theorem hP_diffOn (P : homogeneousSubmodule (Fin 2) ℤ 10) :
    DifferentiableOn ℂ (hP P) {z | 0 < z.im} :=
  disc_diffOn.mul (ev_differentiable P).differentiableOn

theorem aeval_smul_homog (P : homogeneousSubmodule (Fin 2) ℤ 10) (c : ℂ) (v : Fin 2 → ℂ) :
    aeval (c • v) (P : MvPolynomial (Fin 2) ℤ) =
      c ^ 10 * aeval v (P : MvPolynomial (Fin 2) ℤ) := by
  have hP := (mem_homogeneousSubmodule 10 (P : MvPolynomial (Fin 2) ℤ)).1 P.2
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m 0 + m 1 = 10 := by
    rw [← hP (mem_support_iff.1 hm)]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
  simp only [Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow]
  have hc : c ^ 10 = c ^ m 0 * c ^ m 1 := by rw [← pow_add, hdeg]
  rw [hc]; ring

theorem polyRep_coe (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) ℤ 10) :
    ((ModularSymbols.polyRep ℤ 10 g P : homogeneousSubmodule (Fin 2) ℤ 10) :
      MvPolynomial (Fin 2) ℤ) =
      aeval ![C ((g 1 1 : ℤ) : ℤ) * X 0 + C ((-g 0 1 : ℤ) : ℤ) * X 1,
        C ((-g 1 0 : ℤ) : ℤ) * X 0 + C ((g 0 0 : ℤ) : ℤ) * X 1]
        (P : MvPolynomial (Fin 2) ℤ) :=
  rfl

theorem ev_polyRep (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) ℤ 10) (z : ℂ) :
    ev (ModularSymbols.polyRep ℤ 10 g P) z =
      aeval ![(g 1 1 : ℂ) * z - g 0 1, -(g 1 0 : ℂ) * z + g 0 0]
        (P : MvPolynomial (Fin 2) ℤ) := by
  rw [ev, polyRep_coe, aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun v => aeval v (P : MvPolynomial (Fin 2) ℤ)) ?_
  funext i
  fin_cases i <;> simp <;> ring

theorem ev_polyRep_T (P : homogeneousSubmodule (Fin 2) ℤ 10) (z : ℂ) :
    ev (ModularSymbols.polyRep ℤ 10 ModularGroup.T P) z = ev P (z - 1) := by
  rw [ev_polyRep, ev]
  refine congrArg (fun v => aeval v (P : MvPolynomial (Fin 2) ℤ)) ?_
  funext i
  fin_cases i <;> simp [ModularGroup.T]

theorem ev_polyRep_S (P : homogeneousSubmodule (Fin 2) ℤ 10) (z : ℂ) :
    ev (ModularSymbols.polyRep ℤ 10 ModularGroup.S P) z =
      aeval ![1, -z] (P : MvPolynomial (Fin 2) ℤ) := by
  rw [ev_polyRep]
  refine congrArg (fun v => aeval v (P : MvPolynomial (Fin 2) ℤ)) ?_
  funext i
  fin_cases i <;> simp [ModularGroup.S]

theorem disc_T (z : ℂ) (hz : 0 < z.im) : Δ (ofComplex (z + 1)) = Δ (ofComplex z) := by
  have hz1 : 0 < (z + 1).im := by rw [add_im, one_im, add_zero]; exact hz
  have h1 : ((ofComplex (z + 1) : ℍ) : ℂ) = z + 1 := by rw [ofComplex_apply_of_im_pos hz1]
  have h2 : ((ModularGroup.T • ofComplex z : ℍ) : ℂ) = z + 1 := by
    rw [modular_T_smul, coe_vadd, ofComplex_apply_of_im_pos hz]
    push_cast; ring
  rw [UpperHalfPlane.ext (h1.trans h2.symm), disc_smul]
  simp [ModularGroup.T]

theorem im_neg_inv_pos (z : ℂ) (hz : 0 < z.im) : 0 < (-z⁻¹).im := by
  have : z ≠ 0 := fun h => by simp [h] at hz
  simp only [neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.2 this)

theorem disc_S (z : ℂ) (hz : 0 < z.im) :
    Δ (ofComplex (-z⁻¹)) = z ^ 12 * Δ (ofComplex z) := by
  have h1 : ((ofComplex (-z⁻¹) : ℍ) : ℂ) = -z⁻¹ := by
    rw [ofComplex_apply_of_im_pos (im_neg_inv_pos z hz)]
  have h2 : ((ModularGroup.S • ofComplex z : ℍ) : ℂ) = -z⁻¹ := by
    rw [modular_S_smul]
    change (-((ofComplex z : ℍ) : ℂ))⁻¹ = _
    rw [ofComplex_apply_of_im_pos hz, neg_inv]
  rw [UpperHalfPlane.ext (h1.trans h2.symm), disc_smul]
  simp [ModularGroup.S, ofComplex_apply_of_im_pos hz]

theorem hP_T (P : homogeneousSubmodule (Fin 2) ℤ 10) (z : ℂ) (hz : 0 < z.im) :
    hP (ModularSymbols.polyRep ℤ 10 ModularGroup.T P) (z + 1) = hP P z := by
  rw [hP, hP, disc_T z hz, ev_polyRep_T, add_sub_cancel_right]

theorem hP_S (P : homogeneousSubmodule (Fin 2) ℤ 10) (z : ℂ) (hz : 0 < z.im) :
    hP (ModularSymbols.polyRep ℤ 10 ModularGroup.S P) (-z⁻¹) * (z ^ 2)⁻¹ = hP P z := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  rw [hP, hP, disc_S z hz, ev_polyRep_S, neg_neg, ev]
  have : (![z, 1] : Fin 2 → ℂ) = z • ![1, z⁻¹] := by
    funext i; fin_cases i <;> simp [hz0]
  rw [this, aeval_smul_homog]
  field_simp

/-- Primitives of `hP (S P)` and `hP P` are related by `z ↦ -1/z` up to a constant. -/
theorem primitive_S {P : homogeneousSubmodule (Fin 2) ℤ 10} {F G : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (hP P z) z)
    (hG : ∀ z : ℂ, 0 < z.im →
      HasDerivAt G (hP (ModularSymbols.polyRep ℤ 10 ModularGroup.S P) z) z) :
    ∃ c : ℂ, ∀ z : ℂ, 0 < z.im → G (-z⁻¹) = F z + c := by
  have hd (z : ℂ) (hz : 0 < z.im) : HasDerivAt (fun z => G (-z⁻¹)) (hP P z) z := by
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    have h1 : HasDerivAt (fun z : ℂ => -z⁻¹) (z ^ 2)⁻¹ z := by
      have h0 := (hasDerivAt_inv hz0).neg
      rw [neg_neg] at h0
      exact h0
    have := (hG _ (im_neg_inv_pos z hz)).comp z h1
    rwa [hP_S P z hz] at this
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hconv : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_im_gt 0
  obtain ⟨c, hc⟩ := hopen.exists_eq_add_of_deriv_eq hconv.isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => by rw [(hd z hz).deriv, (hF z hz).deriv])
  exact ⟨c, fun z hz => hc hz⟩

end Assembly
section Final
open Matrix MvPolynomial CongruenceSubgroup Complex Filter Topology MeasureTheory Set
open scoped MatrixGroups TensorProduct UpperHalfPlane
open UpperHalfPlane hiding I

/-- The boundary period `P {α} ↦ ∫_α^{i∞} Δ(z) P(z, 1) dz`. -/
def Bv (P : homogeneousSubmodule (Fin 2) ℤ 10) (α : OnePoint ℚ) : ℂ :=
  WeightBoundarySymbols.period 12 ⇑deltaForm 0 (P ⊗ₜ Finsupp.single α 1)

theorem Bv_infty (P : homogeneousSubmodule (Fin 2) ℤ 10) : Bv P OnePoint.infty = 0 := by
  rw [Bv, bper_tmul_single]
  simp [ModularSymbols.periodIntegral]

theorem hP_ray (P : homogeneousSubmodule (Fin 2) ℤ 10) (a : ℝ) :
    (fun t : ℝ => hP P (a + I * t) * I) = fun t : ℝ =>
      ∑ m ∈ (P : MvPolynomial (Fin 2) ℤ).support,
        (Int.cast ((P : MvPolynomial (Fin 2) ℤ).coeff m) : ℂ) *
        (Δ (ofComplex ((a : ℂ) + I * t)) * ((a : ℂ) + I * t) ^ (m 0) * I) := by
  funext t
  rw [hP, ev, aeval_two, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => by ring

theorem hP_integrable (P : homogeneousSubmodule (Fin 2) ℤ 10) (a : ℚ) :
    IntegrableOn (fun t : ℝ => hP P ((a : ℝ) + I * t) * I) (Ioi 0) := by
  rw [hP_ray]
  exact integrable_finset_sum _ fun m _ =>
    (ray_integrable disc_expBound (a : ℝ) (disc_coneBound a) (m 0)).const_mul _

theorem Bv_coe (P : homogeneousSubmodule (Fin 2) ℤ 10) (a : ℚ) :
    Bv P (a : OnePoint ℚ) = ∫ t in Ioi (0 : ℝ), hP P ((a : ℝ) + I * t) * I := by
  rw [Bv, bper_tmul_single, hP_ray, integral_finset_sum _ fun m _ =>
    (ray_integrable disc_expBound (a : ℝ) (disc_coneBound a) (m 0)).const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
  simp only [ModularSymbols.periodIntegral, OnePoint.elim_some, coe_deltaForm, ofReal_ratCast]

theorem hP_coneBound (P : homogeneousSubmodule (Fin 2) ℤ 10) (r : ℚ) :
    ∃ δ > (0 : ℝ), ∃ M : ℝ, ∀ w : ℂ, 0 < w.im → w.im ≤ δ → |w.re - r| ≤ w.im →
      ‖hP P w‖ ≤ M := by
  obtain ⟨δ, hδ, M, hM⟩ := disc_coneBound r
  obtain ⟨K, hK⟩ :=
    (isCompact_closedBall ((r : ℝ) : ℂ) (2 * δ)).exists_bound_of_continuousOn
    (ev_differentiable P).continuous.continuousOn
  refine ⟨δ, hδ, M * K, fun w hw hwδ hwr => ?_⟩
  have hτ := hM (ofComplex w) (by rw [UpperHalfPlane.im, ofComplex_apply_of_im_pos hw]; exact hwδ)
    (by rw [UpperHalfPlane.im, UpperHalfPlane.re, ofComplex_apply_of_im_pos hw]; exact hwr)
  have hb : w ∈ Metric.closedBall ((r : ℝ) : ℂ) (2 * δ) := by
    rw [Metric.mem_closedBall, dist_eq]
    have : ‖w - ((r : ℝ) : ℂ)‖ ≤
        |(w - ((r : ℝ) : ℂ)).re| + |(w - ((r : ℝ) : ℂ)).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero, abs_of_pos hw] at this
    linarith
  rw [hP, norm_mul]
  exact mul_le_mul hτ (hK w hb) (norm_nonneg _) ((norm_nonneg _).trans hτ)

theorem negInv_re_im (b t : ℝ) : (-((b : ℂ) + I * t)⁻¹).re = -b / (b ^ 2 + t ^ 2) ∧
    (-((b : ℂ) + I * t)⁻¹).im = t / (b ^ 2 + t ^ 2) := by
  constructor <;> simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply] <;> ring

theorem tendsto_im_zero (b : ℝ) (hb : b ≠ 0) :
    Tendsto (fun t : ℝ => t / (b ^ 2 + t ^ 2)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : ContinuousAt (fun t : ℝ => t / (b ^ 2 + t ^ 2)) 0 :=
      continuousAt_id.div (by fun_prop) (by positivity)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_pos (mem_Ioi.1 ht) (by positivity)

theorem tendsto_im_top (b : ℝ) :
    Tendsto (fun t : ℝ => t / (b ^ 2 + t ^ 2)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop 0] with t ht using by positivity
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith [sq_nonneg b]
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact div_pos ht (by positivity)

/-- `F(-1/(b + i t)) → V(r)` as `t → 0⁺`, `r = -1/b` (the image curve enters the cusp `r`). -/
theorem slim_zero {P : homogeneousSubmodule (Fin 2) ℤ 10} {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (hP P z) z) (r : ℚ) (hr : r ≠ 0) {V : ℂ}
    (hV : Tendsto (fun t : ℝ => F ((r : ℝ) + I * t)) (𝓝[>] 0) (𝓝 V)) :
    Tendsto (fun t : ℝ => F (-((((-1 / r : ℚ) : ℝ) : ℂ) + I * t)⁻¹)) (𝓝[>] 0)
      (𝓝 V) := by
  set b : ℝ := ((-1 / r : ℚ) : ℝ)
  have hb : b ≠ 0 := by simp [b, hr]
  obtain ⟨δ, hδ, M, hM⟩ := hP_coneBound P r
  have him := tendsto_im_zero b hb
  refine cone_limit hF (r : ℝ) hM hV (z := fun t : ℝ => -((b : ℂ) + I * t)⁻¹)
    (by simpa only [(negInv_re_im b _).2] using him) ?_
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t / (b ^ 2 + t ^ 2) ≤ δ :=
    (him.mono_right nhdsWithin_le_nhds).eventually (Iic_mem_nhds hδ)
  filter_upwards [hsmall, self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show (0 : ℝ) < |b| from abs_pos.2 hb)] with t h1 ht h2
  rw [(negInv_re_im b t).1, (negInv_re_im b t).2]
  refine ⟨h1, ?_⟩
  have hrb : (r : ℝ) = -1 / b := by simp [b]
  have hkey : -b / (b ^ 2 + t ^ 2) - r = t / b * (t / (b ^ 2 + t ^ 2)) := by
    rw [hrb]; field_simp; ring
  rw [hkey, abs_mul, abs_div, abs_of_pos (mem_Ioi.1 ht),
    abs_of_pos (div_pos (mem_Ioi.1 ht) (by positivity))]
  exact mul_le_of_le_one_left (div_pos (mem_Ioi.1 ht) (by positivity)).le
    ((div_le_one (abs_pos.2 hb)).2 h2.2.le)

/-- `F(-1/(b + i T)) → V(0)` as `T → ∞`. -/
theorem slim_top {P : homogeneousSubmodule (Fin 2) ℤ 10} {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (hP P z) z) (b : ℝ) {V : ℂ}
    (hV : Tendsto (fun t : ℝ => F (((0 : ℚ) : ℝ) + I * t)) (𝓝[>] 0) (𝓝 V)) :
    Tendsto (fun t : ℝ => F (-((b : ℂ) + I * t)⁻¹)) atTop (𝓝 V) := by
  obtain ⟨δ, hδ, M, hM⟩ := hP_coneBound P 0
  have him := tendsto_im_top b
  refine cone_limit hF ((0 : ℚ) : ℝ) hM hV (z := fun t : ℝ => -((b : ℂ) + I * t)⁻¹)
    (by simpa only [(negInv_re_im b _).2] using him) ?_
  have hsmall : ∀ᶠ t in atTop, t / (b ^ 2 + t ^ 2) ≤ δ :=
    (him.mono_right nhdsWithin_le_nhds).eventually (Iic_mem_nhds hδ)
  filter_upwards [hsmall, eventually_gt_atTop (max |b| 0)] with t h1 h2
  have ht : 0 < t := lt_of_le_of_lt (le_max_right _ _) h2
  rw [(negInv_re_im b t).1, (negInv_re_im b t).2]
  refine ⟨h1, ?_⟩
  simp only [Rat.cast_zero, sub_zero, abs_div, abs_neg]
  rw [abs_of_pos (by positivity : (0 : ℝ) < b ^ 2 + t ^ 2)]
  exact div_le_div_of_nonneg_right ((le_max_left _ _).trans h2.le) (by positivity)

/-- A primitive of `hP P` on `ℍ`. -/
theorem exists_prim (P : homogeneousSubmodule (Fin 2) ℤ 10) :
    ∃ F : ℂ → ℂ, ∀ z : ℂ, 0 < z.im → HasDerivAt F (hP P z) z :=
  exists_primitive_upperHalfPlane (hP_diffOn P)

theorem inv_I_mul (t : ℝ) (ht : t ≠ 0) :
    -(((0 : ℚ) : ℝ) + I * (t : ℂ))⁻¹ = ((0 : ℚ) : ℝ) + I * ((t⁻¹ : ℝ) : ℂ) := by
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  push_cast
  rw [zero_add, zero_add, mul_inv, Complex.inv_I]; ring

end Final
section Laws
open Matrix MvPolynomial CongruenceSubgroup Complex Filter Topology MeasureTheory Set
open scoped MatrixGroups TensorProduct UpperHalfPlane
open UpperHalfPlane hiding I

theorem mapGL_apply (g : SL(2, ℤ)) (i j : Fin 2) :
    ((SpecialLinearGroup.mapGL ℚ g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) i j =
      (g i j : ℚ) :=
  rfl

theorem T_smul_infty :
    SpecialLinearGroup.mapGL ℚ ModularGroup.T • (OnePoint.infty : OnePoint ℚ) =
    OnePoint.infty := by
  rw [OnePoint.smul_infty_eq_ite]; simp only [mapGL_apply]; simp [ModularGroup.T]

theorem T_smul_coe (a : ℚ) : SpecialLinearGroup.mapGL ℚ ModularGroup.T • (a : OnePoint ℚ) =
    ((a + 1 : ℚ) : OnePoint ℚ) := by
  rw [OnePoint.smul_some_eq_ite]; simp only [mapGL_apply]; simp [ModularGroup.T]

theorem S_smul_infty :
    SpecialLinearGroup.mapGL ℚ ModularGroup.S • (OnePoint.infty : OnePoint ℚ) =
    ((0 : ℚ) : OnePoint ℚ) := by
  rw [OnePoint.smul_infty_eq_ite]; simp only [mapGL_apply]; simp [ModularGroup.S]

theorem S_smul_coe (a : ℚ) : SpecialLinearGroup.mapGL ℚ ModularGroup.S • (a : OnePoint ℚ) =
    if a = 0 then OnePoint.infty else ((-1 / a : ℚ) : OnePoint ℚ) := by
  rw [OnePoint.smul_some_eq_ite]; simp only [mapGL_apply]
  split_ifs with h <;> simp_all [ModularGroup.S]

theorem Bv_T (P : homogeneousSubmodule (Fin 2) ℤ 10) (α : OnePoint ℚ) :
    Bv (ModularSymbols.polyRep ℤ 10 ModularGroup.T P)
      (SpecialLinearGroup.mapGL ℚ ModularGroup.T • α) = Bv P α := by
  induction α using OnePoint.rec with
  | infty => rw [T_smul_infty, Bv_infty, Bv_infty]
  | coe a =>
    rw [T_smul_coe, Bv_coe, Bv_coe]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have e : (((a + 1 : ℚ) : ℝ) : ℂ) + I * t = ((a : ℝ) + I * t) + 1 := by push_cast; ring
    rw [e, hP_T P _ (by simpa using ht)]

theorem Bv_S (P : homogeneousSubmodule (Fin 2) ℤ 10) (α : OnePoint ℚ) :
    Bv (ModularSymbols.polyRep ℤ 10 ModularGroup.S P)
      (SpecialLinearGroup.mapGL ℚ ModularGroup.S • α) =
        Bv P α +
          Bv (ModularSymbols.polyRep ℤ 10 ModularGroup.S P) ((0 : ℚ) : OnePoint ℚ) := by
  set Q := ModularSymbols.polyRep ℤ 10 ModularGroup.S P
  obtain ⟨F, hF⟩ := exists_prim P
  obtain ⟨G, hG⟩ := exists_prim Q
  obtain ⟨c, hc⟩ := primitive_S hF hG
  have hc' (w : ℂ) (hw : 0 < w.im) : G w = F (-w⁻¹) + c := by
    have := hc (-w⁻¹) (im_neg_inv_pos w hw)
    rwa [inv_neg, inv_inv, neg_neg] at this
  obtain ⟨VP0, LP0, hVP0, hLP0, hP0⟩ := ray_limits hF ((0 : ℚ) : ℝ) (hP_integrable P 0)
  obtain ⟨VS0, LS0, hVS0, hLS0, hS0⟩ := ray_limits hG ((0 : ℚ) : ℝ) (hP_integrable Q 0)
  have hpos (t : ℝ) (ht : 0 < t) : 0 < ((((0 : ℚ) : ℝ) : ℂ) + I * t).im := by simpa using ht
  have e1 : LS0 = VP0 + c := by
    refine tendsto_nhds_unique hLS0
      ((hVP0.comp tendsto_inv_atTop_nhdsGT_zero).add_const c |>.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp only [Function.comp_apply]
    rw [hc' _ (hpos T hT), inv_I_mul T hT.ne']
  have e2 : VS0 = LP0 + c := by
    refine tendsto_nhds_unique hVS0 ((hLP0.comp tendsto_inv_nhdsGT_zero).add_const c |>.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply]
    rw [hc' _ (hpos t ht), inv_I_mul t (ne_of_gt ht)]
  have hB0 : Bv P ((0 : ℚ) : OnePoint ℚ) = LP0 - VP0 := by rw [Bv_coe, hP0]
  have hBS0 : Bv Q ((0 : ℚ) : OnePoint ℚ) = LS0 - VS0 := by rw [Bv_coe, hS0]
  induction α using OnePoint.rec with
  | infty => rw [S_smul_infty, Bv_infty, zero_add]
  | coe a =>
    rw [S_smul_coe]
    split_ifs with ha
    · subst ha
      rw [Bv_infty, hB0, hBS0, e1, e2]; ring
    · obtain ⟨VPa, LPa, hVPa, hLPa, hPa⟩ := ray_limits hF (a : ℝ) (hP_integrable P a)
      obtain ⟨VSb, LSb, hVSb, hLSb, hSb⟩ :=
        ray_limits hG ((-1 / a : ℚ) : ℝ) (hP_integrable Q (-1 / a))
      set b : ℝ := ((-1 / a : ℚ) : ℝ)
      have hGb (t : ℝ) (ht : 0 < t) : G (b + I * t) = F (-((b : ℂ) + I * t)⁻¹) + c :=
        hc' _ (by simpa using ht)
      have e3 : VSb = VPa + c := by
        refine tendsto_nhds_unique hVSb (((slim_zero hF a ha hVPa).add_const c).congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hGb t ht]
      have e4 : LSb = VP0 + c := by
        refine tendsto_nhds_unique hLSb (((slim_top hF b hVP0).add_const c).congr' ?_)
        filter_upwards [eventually_gt_atTop 0] with t ht
        rw [hGb t ht]
      have e5 : LPa = VS0 - c := by
        refine tendsto_nhds_unique hLPa (((slim_top hG (a : ℝ) hVS0).sub_const c).congr' ?_)
        filter_upwards [eventually_gt_atTop 0] with t ht
        have := hc (((a : ℝ) : ℂ) + I * t) (by simpa using ht)
        rw [this]; ring
      rw [Bv_coe, hSb, Bv_coe, hPa, hBS0, e3, e4, e5, e1, e2]; ring

theorem period_gen (g : SL(2, ℤ))
    (hg : ∃ K : homogeneousSubmodule (Fin 2) ℤ 10 → ℂ, ∀ P α,
      Bv (ModularSymbols.polyRep ℤ 10 g P) (SpecialLinearGroup.mapGL ℚ g • α) =
        Bv P α + K P)
    (x : WeightModularSymbols 12) :
    WeightModularSymbols.period 12 ⇑deltaForm 0 (WeightModularSymbols.rep 12 g x) =
      WeightModularSymbols.period 12 ⇑deltaForm 0 x := by
  obtain ⟨K, hK⟩ := hg
  refine period_rep_eq _ g (fun P α β => ?_) x
  rw [rep_tmul_symbol, period_tmul_symbol, period_tmul_symbol]
  change Bv _ _ - Bv _ _ = Bv P α - Bv P β
  rw [hK, hK]; ring

theorem period_delta_invariant (g : SL(2, ℤ)) (x : WeightModularSymbols 12) :
    WeightModularSymbols.period 12 ⇑deltaForm 0 (WeightModularSymbols.rep 12 g x) =
      WeightModularSymbols.period 12 ⇑deltaForm 0 x := by
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {g | ∀ x, WeightModularSymbols.period 12 ⇑deltaForm 0
        (WeightModularSymbols.rep 12 g x) = WeightModularSymbols.period 12 ⇑deltaForm 0 x}
      one_mem' := fun x => by simp
      mul_mem' := fun {a b} ha hb x => by rw [map_mul, Module.End.mul_apply, ha, hb]
      inv_mem' := fun {a} ha x => by
        rw [← ha (WeightModularSymbols.rep 12 a⁻¹ x), ← Module.End.mul_apply, ← map_mul,
          mul_inv_cancel, map_one, Module.End.one_apply] }
  have hST : Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤ H := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact period_gen _ ⟨fun P => Bv (ModularSymbols.polyRep ℤ 10 ModularGroup.S P)
        ((0 : ℚ) : OnePoint ℚ), Bv_S⟩
    · exact period_gen _ ⟨fun _ => 0, fun P α => by rw [Bv_T, add_zero]⟩
  rw [SpecialLinearGroup.SL2Z_generators] at hST
  exact hST (Subgroup.mem_top g) x

theorem pI_smul (c : ℂ) (F : ℍ → ℂ) (j : ℕ) (α : OnePoint ℚ) :
    ModularSymbols.periodIntegral (c • F) j α = c * ModularSymbols.periodIntegral F j α := by
  induction α using OnePoint.rec with
  | infty => simp [ModularSymbols.periodIntegral]
  | coe a =>
    simp only [ModularSymbols.periodIntegral, OnePoint.elim_some, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1; funext t; ring

theorem bper_smul (c : ℂ) (F : ℍ → ℂ) (y : WeightBoundarySymbols 12) :
    WeightBoundarySymbols.period 12 (c • F) 0 y = c * WeightBoundarySymbols.period 12 F 0 y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | tmul P b =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b b' hb hb' => rw [TensorProduct.tmul_add, map_add, map_add, hb, hb', mul_add]
    | single α n =>
      have e : Finsupp.single α n = n • Finsupp.single α (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e, TensorProduct.tmul_smul, map_zsmul, map_zsmul, bper_tmul_single, bper_tmul_single,
        mul_smul_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pI_smul, mul_smul_comm]

theorem period_smul (c : ℂ) (F : ℍ → ℂ) (x : WeightModularSymbols 12) :
    WeightModularSymbols.period 12 (c • F) 0 x = c * WeightModularSymbols.period 12 F 0 x := by
  change -(WeightBoundarySymbols.period 12 (c • F) 0 _) =
    c * -(WeightBoundarySymbols.period 12 F 0 _)
  rw [bper_smul]; ring

/-- `PeriodLaws` for `f = Δ`, the newform of weight `12` and level `1`, `Γ = Γ₁(1)`: `V_Δ = ℂ Δ`
and the period pairing of `Δ` is `SL(2, ℤ)`-invariant (Stein Prop. 8.17 for `Δ`).
Catalogue: nt-def-period-map. -/
theorem periodLaws_delta : ModularForm.PeriodLaws 12 (Gamma1 ((1 : ℕ+) : ℕ)) deltaForm where
  linear x := by
    refine ⟨fun g g' => ?_, fun r g => ?_⟩
    · obtain ⟨a, ha⟩ := galoisConjugateSpan_deltaForm g
      obtain ⟨b, hb⟩ := galoisConjugateSpan_deltaForm g'
      have : ⇑(g + g').1 = (a + b) • ⇑deltaForm := by
        rw [Submodule.coe_add, FunLike.coe_add, ha, hb, add_smul]; rfl
      rw [this, ha, hb, ← coe_deltaForm, period_smul, period_smul, period_smul, add_mul]
    · obtain ⟨a, ha⟩ := galoisConjugateSpan_deltaForm g
      have : ⇑(r • g).1 = (r * a) • ⇑deltaForm := by
        rw [Submodule.coe_smul, FunLike.coe_smul, ha, smul_smul]; rfl
      rw [this, ha, ← coe_deltaForm, period_smul, period_smul, smul_eq_mul, mul_assoc]
  invariant γ x g := by
    obtain ⟨a, ha⟩ := galoisConjugateSpan_deltaForm g
    rw [ha, ← coe_deltaForm, period_smul, period_smul, period_delta_invariant]

end Laws
end NT.Witnesses.NumberTheory.ModularForms.ModularSymbols.Period
