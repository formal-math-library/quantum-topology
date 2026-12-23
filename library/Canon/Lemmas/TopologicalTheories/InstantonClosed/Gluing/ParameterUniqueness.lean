/-
A solution near a reference with a parameter adjoined is the reference.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalUniqueness

/-!
# Uniqueness in temporal gauge with a parameter

Let `b` be the difference of two solutions in temporal gauge at parameters differing by `s`, so
`b' = H b + N + s v` with the column `v` of the parameter supported in a window and `N` small of
second order in both.  When the adjoint equation of the path has solutions of bounded integral and
a solution `u₀` without function, orthogonal to the orbits, with `∫ ⟪u₀, v⟫ = 1`, pairing with `u₀`
bounds `s` by `N`, and adjoint solutions corrected by multiples of `u₀` do not see the parameter.
So a small `(b, s)` that vanishes at `-∞` vanishes.

More generally the adjoint equation may be solved up to multiples of test paths `h i` orthogonal
to the orbits, the readings `β i s + ∫ ⟪b, h i⟫` vanishing: the pairing of a solution with the
column is then to be the combination of the `β i` with the same multiples, and in place of `u₀`
one solution with zero forcing is to exceed it by one.  The function of that solution is annihilated
by the gauge action.

* `FarTopology.InstantonClosed.gauge_eq_zero_of_adjoint_zero`: the function without forcing.
* `FarTopology.InstantonClosed.abs_parameter_le`: the bound of the parameter.
* `FarTopology.InstantonClosed.eq_zero_of_adjoint_readings`: uniqueness with vanishing readings.
* `FarTopology.InstantonClosed.eq_zero_of_adjoint_parameter`: uniqueness.
-/

open Set Filter Topology intervalIntegral
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] {d G : ℝ → Y →ₗ[ℝ] X} {H : ℝ → X →ₗ[ℝ] X}
  {Φ Φ' : ℝ → Y →ₗ[ℝ] Y} {σ μ m y y' : ℝ → ℝ} {b N v u₀ u₀' : ℝ → X}
  {s a κ Ω D K ε c c₀ V lo hi Yb : ℝ} {ι : Type*} [Fintype ι] {h : ι → ℝ → X} {β m₀ : ι → ℝ}

/-- A pairing with a path supported in an interval is an integral over the interval. -/
theorem eventually_integral_inner_eq {u : ℝ → X} (hu : Continuous u) (hv : Continuous v)
    (hv0 : ∀ t, t ∉ Icc lo hi → v t = 0) :
    ∀ᶠ R in atTop, ∫ t in -R..R, ⟪u t, v t⟫ = ∫ t in lo..hi, ⟪u t, v t⟫ := by
  filter_upwards [eventually_ge_atTop (max (-lo) hi)] with R hR
  have h : ∀ {l r : ℝ}, l ≤ r → (∀ t ∈ Ioo l r, t ∉ Icc lo hi) →
      ∫ t in l..r, ⟪u t, v t⟫ = 0 := fun {l r} hlr h => by
    refine intervalIntegral.integral_zero_ae (MeasureTheory.ae_iff.2 ?_)
    refine MeasureTheory.measure_mono_null (fun t ht => ?_)
      (MeasureTheory.measure_singleton (μ := MeasureTheory.volume) r)
    by_contra hne
    simp only [Set.mem_ofPred_eq, Classical.not_imp, uIoc_of_le hlr] at ht
    exact ht.2 (by rw [hv0 t (h t ⟨ht.1.1, lt_of_le_of_ne ht.1.2 hne⟩), inner_zero_right])
  have hi' : ∀ l r, IntervalIntegrable (fun t => ⟪u t, v t⟫) MeasureTheory.volume l r :=
    fun l r => (hu.inner hv).intervalIntegrable l r
  rw [← integral_add_adjacent_intervals (hi' (-R) lo) (hi' lo R),
    ← integral_add_adjacent_intervals (hi' lo hi) (hi' hi R),
    h (by linarith [(le_max_left _ _).trans hR]) fun t ht h' => ht.2.not_ge h'.1,
    h ((le_max_right _ _).trans hR) fun t ht h' => ht.1.not_ge h'.2, zero_add, add_zero]

/-- A solution of the adjoint equation without forcing, up to paths orthogonal to the orbits, has
a function which the gauge action annihilates. -/
theorem gauge_eq_zero_of_adjoint_zero {p p' p'' : ℝ → Y} {u u' g : ℝ → X} (ha : 0 < a)
    (hΦ : ∀ t φ ψ, ⟪Φ t φ, ψ⟫ = ⟪φ, Φ t ψ⟫) (hΦ0 : ∀ t ψ, 0 ≤ ⟪ψ, Φ t ψ⟫)
    (hG : ∀ t ψ, a * ‖d t ψ‖ ^ 2 ≤ ⟪G t ψ, d t ψ⟫)
    (hd : ∀ t ψ, HasDerivAt (fun r => d r ψ) (H t (d t ψ)) t)
    (hp : ∀ t, HasDerivAt p (p' t) t) (hq : ∀ t, HasDerivAt (fun r => Φ r (p' r)) (p'' t) t)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hrow : ∀ t ψ, ⟪u t, d t ψ⟫ = -⟪Φ t (p' t), ψ⟫)
    (hrow' : ∀ t x, ⟪u' t + G t (p t) - g t, x⟫ + ⟪u t, H t x⟫ = 0)
    (hg : ∀ t ψ, ⟪g t, d t ψ⟫ = 0)
    (hp0 : Tendsto (fun t => ⟪p t, Φ t (p t)⟫) (cocompact ℝ) (𝓝 0))
    (hp'0 : Tendsto (fun t => ⟪p' t, Φ t (p' t)⟫) (cocompact ℝ) (𝓝 0)) (t : ℝ) :
    d t (p t) = 0 := by
  set w : ℝ → ℝ := fun r => ⟪p r, Φ r (p' r)⟫
  have hw : ∀ r, HasDerivAt w (⟪p r, p'' r⟫ + ⟪p' r, Φ r (p' r)⟫) r := fun r =>
    (hp r).inner ℝ (hq r)
  have hge := mul_sq_add_inner_le (p := p) (f := 0) hG hd hq hu hrow (by simpa using hrow') hg
  simp only [Pi.zero_apply, inner_zero_left, add_zero] at hge
  have hmono : Monotone w := monotone_of_deriv_nonneg (fun r => (hw r).differentiableAt)
    fun r => by
      rw [(hw r).deriv]
      linarith [hge r, hΦ0 r (p' r), mul_nonneg ha.le (sq_nonneg ‖d r (p r)‖)]
  have hw0 : Tendsto w (cocompact ℝ) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun r => √(⟪p r, Φ r (p r)⟫ * ⟪p' r, Φ r (p' r)⟫))
      (fun r => ?_) (by simpa using (hp0.mul hp'0).sqrt)
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (sq_inner_le_of_weight (hΦ r) (hΦ0 r) _ _)
  have hz : ∀ r, w r = 0 := fun r => le_antisymm
    (hmono.ge_of_tendsto (hw0.mono_left atTop_le_cocompact) r)
    (hmono.le_of_tendsto (hw0.mono_left atBot_le_cocompact) r)
  have h0 := (hw t).deriv
  rw [show w = fun _ => (0 : ℝ) from funext hz, deriv_const] at h0
  have h1 : a * ‖d t (p t)‖ ^ 2 ≤ 0 := by linarith [hge t, hΦ0 t (p' t)]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm (nonpos_of_mul_nonpos_right h1 ha) (sq_nonneg _)))

/-- **The parameter is bounded by the second order.**  The pairing of the difference with a
decaying solution of the adjoint equation, up to test paths, whose pairing with the column of the
parameter exceeds that of the readings by one. -/
theorem abs_parameter_le {z : ℝ → X} (hu₀ : ∀ t, HasDerivAt u₀ (u₀' t) t)
    (hrow₀ : ∀ t x, ⟪u₀' t + z t - ∑ i, m₀ i • h i t, x⟫ + ⟪u₀ t, H t x⟫ = 0)
    (hz : ∀ t, ⟪z t, b t⟫ = 0) (hu₀0 : Tendsto (fun t => ‖u₀ t‖) (cocompact ℝ) (𝓝 0))
    (hc₀ : ∀ R, 0 ≤ R → ∫ t in -R..R, ‖u₀ t‖ ≤ c₀) (hh : ∀ i, Continuous (h i))
    (hphase : ∀ i, ∀ᶠ R in atTop, (∫ t in -R..R, ⟪b t, h i t⟫) + β i * s = 0)
    (hvc : Continuous v) (hv0 : ∀ t, t ∉ Icc lo hi → v t = 0)
    (hone : (∫ t in lo..hi, ⟪u₀ t, v t⟫) - ∑ i, m₀ i * β i = 1)
    (hb : ∀ t, HasDerivAt b (H t (b t) + (N t + s • v t)) t) (hNc : Continuous N) {S : ℝ}
    (hε : 0 ≤ ε) (hS : ∀ t, ‖b t‖ + |s| ≤ S) (hN : ∀ t, ‖N t‖ ≤ ε * (‖b t‖ + |s|)) :
    |s| ≤ c₀ * (ε * S) := by
  refine le_of_forall_pos_le_add fun ζ hζ => ?_
  have hS0 : 0 ≤ S := le_trans (by positivity) (hS 0)
  have huc : Continuous u₀ := continuous_iff_continuousAt.2 fun t => (hu₀ t).continuousAt
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun t => (hb t).continuousAt
  obtain ⟨R, hRu, hRv, hRh, hR⟩ := ((((((hu₀0.comp (tendsto_id.mono_right atTop_le_cocompact)).add
      (hu₀0.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact))).const_mul
        S).eventually_lt_const (u := ζ) (by simpa using hζ))).and
    ((eventually_integral_inner_eq huc hvc hv0).and
      ((eventually_all.2 hphase).and (eventually_ge_atTop 0)))).exists
  have hderiv : ∀ t, HasDerivAt (fun r => ⟪u₀ r, b r⟫)
      (⟪u₀ t, N t⟫ + s * ⟪u₀ t, v t⟫ + ∑ i, m₀ i * ⟪b t, h i t⟫) t :=
    fun t => ((hu₀ t).inner ℝ (hb t)).congr_deriv (by
      have h1 := hrow₀ t (b t)
      simp only [inner_sub_left, inner_add_left, hz, sum_inner, real_inner_smul_left,
        add_zero] at h1
      simp only [inner_add_right, real_inner_smul_right, real_inner_comm (b t)] at h1 ⊢
      linarith)
  have hbh : ∀ i, Continuous fun t => m₀ i * ⟪b t, h i t⟫ := fun i =>
    (hbc.inner (hh i)).const_mul _
  have hNv : Continuous fun t => ⟪u₀ t, N t⟫ + s * ⟪u₀ t, v t⟫ :=
    (huc.inner hNc).add ((huc.inner hvc).const_mul s)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
    (fun t _ => hderiv t)
    ((hNv.add (continuous_finsetSum _ fun i _ => hbh i)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (hNv.intervalIntegrable _ _)
      ((continuous_finsetSum _ fun i _ => hbh i).intervalIntegrable _ _),
    intervalIntegral.integral_add ((huc.inner hNc).intervalIntegrable _ _)
      (((huc.inner hvc).const_mul s).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum fun i _ => (hbh i).intervalIntegrable _ _] at hint
  simp only [intervalIntegral.integral_const_mul, hRv] at hint
  rw [Finset.sum_congr rfl (fun i _ => show m₀ i * ∫ t in -R..R, ⟪b t, h i t⟫ =
    -s * (m₀ i * β i) by rw [eq_neg_of_add_eq_zero_left (hRh i)]; ring), ← Finset.mul_sum] at hint
  have hs := congrArg (s * ·) hone
  simp only [mul_sub, mul_one] at hs
  have hi : |∫ t in -R..R, ⟪u₀ t, N t⟫| ≤ c₀ * (ε * S) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => ε * S * ‖u₀ t‖)
      (by linarith) (MeasureTheory.ae_of_all _ fun t _ => ?_)
      ((huc.norm.const_mul _).intervalIntegrable _ _)).trans ?_
    · exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((hN t).trans
        (mul_le_mul_of_nonneg_left (hS t) hε)) (norm_nonneg _)).trans_eq (mul_comm _ _))
    · rw [intervalIntegral.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hc₀ R hR) (mul_nonneg hε hS0)).trans_eq (mul_comm _ _)
  have hbd : ∀ t, |⟪u₀ t, b t⟫| ≤ S * ‖u₀ t‖ := fun t =>
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (abs_nonneg s)).trans (hS t)) (norm_nonneg _)).trans_eq
        (mul_comm _ _))
  have h1 := abs_le.1 (hbd R)
  have h2 := abs_le.1 (hbd (-R))
  have h3 := abs_le.1 hi
  simp only [Function.comp_apply, id] at hRu
  rw [mul_add] at hRu
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Uniqueness with vanishing readings.**  A bounded difference that vanishes at `-∞` together
with the difference `s` of the parameters vanishes, when the readings `β i s + ∫ ⟪b, h i⟫` do and
the second order and the defect `δ` of the constraint are small against the bounds of the adjoint
solutions and of the integral of the rate. -/
theorem eq_zero_of_adjoint_readings {p₀ p₀' p₀'' : ℝ → Y} {δ : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (hD : 0 < D) (hc : 0 ≤ c)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hDδ : D * δ < 1) (hΦ : ∀ t φ ψ, ⟪Φ t φ, ψ⟫ = ⟪φ, Φ t ψ⟫)
    (hΦ0 : ∀ t ψ, 0 ≤ ⟪ψ, Φ t ψ⟫) (hΦ' : ∀ t ψ, |⟪ψ, Φ' t ψ⟫| ≤ σ t * ⟪ψ, Φ t ψ⟫)
    (hσc : Continuous σ) (hσ : ∀ t, σ t ∈ Icc 0 Ω) (hlh : lo ≤ hi)
    (hσ0 : ∀ t, t ∉ Icc lo hi → σ t = 0)
    (hκd : ∀ t ψ, κ * √⟪ψ, Φ t ψ⟫ ≤ ‖d t ψ‖)
    (hG : ∀ t ψ, a * ‖d t ψ‖ ^ 2 ≤ ⟪G t ψ, d t ψ⟫)
    (hd : ∀ t ψ, HasDerivAt (fun r => d r ψ) (H t (d t ψ)) t)
    (hlip : ∀ t₀, ∃ L, 0 ≤ L ∧ ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ ψ,
      ‖d t ψ - d t₀ ψ‖ ≤ L * |t - t₀| * ‖d t ψ‖)
    (hdecomp : ∀ t x, ∀ η > 0, ∃ ψ, ‖x - G t ψ‖ ≤ D * ‖x‖ ∧ ‖d t ψ‖ ≤ D * ‖x‖ ∧
      ∀ φ, |⟪x - G t ψ, d t φ⟫| ≤ η * ‖d t φ‖)
    (hh : ∀ i, Continuous (h i)) (horth : ∀ i t ψ, ⟪h i t, d t ψ⟫ = 0)
    (hadj : ∀ (ρ : ℝ → ℝ) (f : X) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (p p' p'' : ℝ → Y) (u u' : ℝ → X) (q : ι → ℝ),
        (∀ t, HasDerivAt p (p' t) t) ∧ (∀ t, HasDerivAt (fun r => Φ r (p' r)) (p'' t) t) ∧
        (∀ t, HasDerivAt (fun r => ⟪p r, Φ r (p r)⟫)
          (2 * ⟪p t, Φ t (p' t)⟫ + ⟪p t, Φ' t (p t)⟫) t) ∧
        (∀ t, HasDerivAt u (u' t) t) ∧ Continuous p' ∧ Continuous p'' ∧
        (Continuous fun t => ⟪p t, Φ' t (p t)⟫) ∧
        (Continuous fun t => d t (p t)) ∧ (Continuous fun t => G t (p t)) ∧
        (∀ t ψ, ⟪u t, d t ψ⟫ = -⟪Φ t (p' t), ψ⟫) ∧
        (∀ t x, ⟪u' t + G t (p t) + ρ t • f - ∑ i, q i • h i t, x⟫ + ⟪u t, H t x⟫ = 0) ∧
        Tendsto (fun t => ⟪p t, Φ t (p t)⟫) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ⟪p' t, Φ t (p' t)⟫) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖u t‖) (cocompact ℝ) (𝓝 0) ∧
        (∫ t in lo..hi, ⟪u t, v t⟫) = ∑ i, q i * β i ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖u t‖ ≤ c * ∫ t in l..r, ‖ρ t • f‖)
    (hp₀ : ∀ t, HasDerivAt p₀ (p₀' t) t)
    (hq₀ : ∀ t, HasDerivAt (fun r => Φ r (p₀' r)) (p₀'' t) t)
    (hu₀ : ∀ t, HasDerivAt u₀ (u₀' t) t) (horth₀ : ∀ t ψ, ⟪u₀ t, d t ψ⟫ = -⟪Φ t (p₀' t), ψ⟫)
    (hrow₀ : ∀ t x, ⟪u₀' t + G t (p₀ t) - ∑ i, m₀ i • h i t, x⟫ + ⟪u₀ t, H t x⟫ = 0)
    (hp₀0 : Tendsto (fun t => ⟪p₀ t, Φ t (p₀ t)⟫) (cocompact ℝ) (𝓝 0))
    (hp₀'0 : Tendsto (fun t => ⟪p₀' t, Φ t (p₀' t)⟫) (cocompact ℝ) (𝓝 0))
    (hu₀0 : Tendsto (fun t => ‖u₀ t‖) (cocompact ℝ) (𝓝 0))
    (hc₀ : ∀ R, 0 ≤ R → ∫ t in -R..R, ‖u₀ t‖ ≤ c₀)
    (hvc : Continuous v) (hv0 : ∀ t, t ∉ Icc lo hi → v t = 0)
    (hone : (∫ t in lo..hi, ⟪u₀ t, v t⟫) - ∑ i, m₀ i * β i = 1)
    (hb : ∀ t, HasDerivAt b (H t (b t) + (N t + s • v t)) t) (hNc : Continuous N)
    (hN : ∀ t, ‖N t‖ ≤ ε * (‖b t‖ + |s|)) (hbdd : ∃ S, ∀ t, ‖b t‖ ≤ S)
    (hgauss : ∀ t ψ, |⟪b t, G t ψ⟫| ≤ (y t + δ * ‖b t‖) * ‖d t ψ‖)
    (hy : ∀ t, y t ∈ Icc 0 Yb)
    (hyd : ∀ t, HasDerivAt y (y' t) t) (hy' : ∀ t, y' t ≤ μ t * (‖b t‖ + |s|))
    (hμ : ∀ t, 0 ≤ μ t) (hm : ∀ t, HasDerivAt m (μ t) t) (hmI : ∀ t, m t ∈ Icc 0 K)
    (hy0 : Tendsto y atBot (𝓝 0))
    (hphase : ∀ i, ∀ᶠ R in atTop, (∫ t in -R..R, ⟪b t, h i t⟫) + β i * s = 0)
    (hsmall : ε * (D / (1 - D * δ) * c + c₀) * Real.exp (D / (1 - D * δ) * K) < 1) :
    s = 0 ∧ ∀ t, b t = 0 := by
  have hc₀0 : 0 ≤ c₀ := le_trans (by simp) (hc₀ 0 le_rfl)
  have hden : 0 < 1 - D * δ := sub_pos.2 hDδ
  have habs : ∀ t, ‖‖b t‖ + |s|‖ = ‖b t‖ + |s| := fun t => Real.norm_of_nonneg (by positivity)
  suffices h : ∀ t, ‖b t‖ + |s| = 0 by
    exact ⟨abs_eq_zero.1 (by linarith [h 0, norm_nonneg (b 0), abs_nonneg s]),
      fun t => norm_le_zero_iff.1 (by linarith [h t, abs_nonneg s])⟩
  intro t
  refine eq_zero_of_bound (X := ℝ) (b := fun t => ‖b t‖ + |s|) (y := y) (y' := y') (μ := μ)
    (m := m) (K := K) (η := ε * (D / (1 - D * δ) * c + c₀)) (div_pos hD hden)
    (mul_nonneg hε (by positivity))
    (hbdd.imp' (fun S => S + |s|) fun S hS t => by linarith [habs t, hS t])
    (fun S hS t₀ => ?_) hyd (fun t => (hy' t).trans_eq (by rw [habs t])) hμ hm hmI hy0 hsmall t
  simp only [habs] at hS ⊢
  have hS0 : 0 ≤ S := le_trans (by positivity) (hS 0)
  have hd₀ := gauge_eq_zero_of_adjoint_zero ha hΦ hΦ0 hG hd hp₀ hq₀ hu₀ horth₀ hrow₀
    (fun t ψ => by simp [sum_inner, real_inner_smul_left, horth]) hp₀0 hp₀'0
  have hz : ∀ t, ⟪G t (p₀ t), b t⟫ = 0 := fun t => by
    have h1 := hgauss t (p₀ t)
    rw [hd₀ t, norm_zero, mul_zero, abs_nonpos_iff] at h1
    rwa [real_inner_comm]
  have hs := abs_parameter_le hu₀ hrow₀ hz hu₀0 hc₀ hh hphase hvc hv0 hone hb hNc hε hS hN
  have hbS : ∀ t, ‖b t‖ ≤ S := fun t => (le_add_of_nonneg_right (abs_nonneg s)).trans (hS t)
  have hat := norm_le_of_adjoint_pairing (Φ := Φ) (Φ' := Φ')
    (σ := σ) (E := c * (ε * S)) (N := fun t => N t + s • v t) (Yb := Yb + δ * S) ha hκ hΦ hΦ0 hΦ'
    hσc hσ hlh hσ0 hκd hG hd hlip hdecomp hh horth ?_ hb (hNc.add (hvc.const_smul s)) hbS hgauss
    (fun t => ⟨add_nonneg (hy t).1 (by positivity),
      add_le_add (hy t).2 (mul_le_mul_of_nonneg_left (hbS t) hδ)⟩) (by positivity) hD.le t₀
  · have h1 : ‖b t₀‖ ≤ D / (1 - D * δ) * (y t₀ + c * (ε * S)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      linarith
    linarith
  intro ρ f l r hlr hρ hρs
  obtain ⟨p, p', p'', u, u', q, hp, hq, hr, hu, hp'c, hp''c, hec, hdp, hGp, hrow, hrow', hp0,
    hp'0, hu0, huv, huL⟩ := hadj ρ f l r hlr hρ hρs
  refine ⟨p, p', p'', u, u', q, hp, hq, hr, hu, hp'c, hp''c, hec, hdp, hGp, hrow, hrow', hp0,
    hp'0, hu0, ?_⟩
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  filter_upwards [eventually_integral_inner_eq huc hvc hv0, eventually_all.2 hphase,
    eventually_integral_inner_le (b := fun t => ‖b t‖ + |s|) (ε := ε) (S := S) (c := c) hu hNc
      (fun t => by rw [habs]; exact hN t) hε (fun t => by rw [habs]; exact hS t) huL]
    with R hRv hRh hRN
  simp only [inner_add_right, real_inner_smul_right]
  rw [intervalIntegral.integral_add ((huc.inner hNc).intervalIntegrable _ _)
    (((huc.inner hvc).const_mul s).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    hRv, huv, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib,
    Finset.sum_eq_zero fun i _ => ?_, add_zero]
  · exact hRN
  rw [eq_neg_of_add_eq_zero_left (hRh i)]
  ring

/-- **Uniqueness with a parameter.**  A bounded difference that vanishes at `-∞` together with
the difference of the parameters vanishes, when the second order is small against the bounds of
the adjoint solutions and of the integral of the rate. -/
theorem eq_zero_of_adjoint_parameter (ha : 0 < a) (hκ : 0 < κ) (hD : 0 < D) (hc : 0 ≤ c)
    (hε : 0 ≤ ε) (hΦ : ∀ t φ ψ, ⟪Φ t φ, ψ⟫ = ⟪φ, Φ t ψ⟫) (hΦ0 : ∀ t ψ, 0 ≤ ⟪ψ, Φ t ψ⟫)
    (hΦ' : ∀ t ψ, |⟪ψ, Φ' t ψ⟫| ≤ σ t * ⟪ψ, Φ t ψ⟫) (hσc : Continuous σ)
    (hσ : ∀ t, σ t ∈ Icc 0 Ω) (hlh : lo ≤ hi) (hσ0 : ∀ t, t ∉ Icc lo hi → σ t = 0)
    (hκd : ∀ t ψ, κ * √⟪ψ, Φ t ψ⟫ ≤ ‖d t ψ‖)
    (hG : ∀ t ψ, a * ‖d t ψ‖ ^ 2 ≤ ⟪G t ψ, d t ψ⟫)
    (hd : ∀ t ψ, HasDerivAt (fun r => d r ψ) (H t (d t ψ)) t)
    (hlip : ∀ t₀, ∃ L, 0 ≤ L ∧ ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ ψ,
      ‖d t ψ - d t₀ ψ‖ ≤ L * |t - t₀| * ‖d t ψ‖)
    (hdecomp : ∀ t x, ∀ η > 0, ∃ ψ, ‖x - G t ψ‖ ≤ D * ‖x‖ ∧ ‖d t ψ‖ ≤ D * ‖x‖ ∧
      ∀ φ, |⟪x - G t ψ, d t φ⟫| ≤ η * ‖d t φ‖)
    (hadj : ∀ (ρ : ℝ → ℝ) (f : X) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (p p' p'' : ℝ → Y) (u u' : ℝ → X),
        (∀ t, HasDerivAt p (p' t) t) ∧ (∀ t, HasDerivAt (fun r => Φ r (p' r)) (p'' t) t) ∧
        (∀ t, HasDerivAt (fun r => ⟪p r, Φ r (p r)⟫)
          (2 * ⟪p t, Φ t (p' t)⟫ + ⟪p t, Φ' t (p t)⟫) t) ∧
        (∀ t, HasDerivAt u (u' t) t) ∧ Continuous p' ∧ Continuous p'' ∧
        (Continuous fun t => ⟪p t, Φ' t (p t)⟫) ∧
        (Continuous fun t => d t (p t)) ∧ (Continuous fun t => G t (p t)) ∧
        (∀ t ψ, ⟪u t, d t ψ⟫ = -⟪Φ t (p' t), ψ⟫) ∧
        (∀ t x, ⟪u' t + G t (p t) + ρ t • f, x⟫ + ⟪u t, H t x⟫ = 0) ∧
        Tendsto (fun t => ⟪p t, Φ t (p t)⟫) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ⟪p' t, Φ t (p' t)⟫) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖u t‖) (cocompact ℝ) (𝓝 0) ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖u t‖ ≤ c * ∫ t in l..r, ‖ρ t • f‖)
    (hu₀ : ∀ t, HasDerivAt u₀ (u₀' t) t) (hrow₀ : ∀ t x, ⟪u₀' t, x⟫ + ⟪u₀ t, H t x⟫ = 0)
    (horth₀ : ∀ t ψ, ⟪u₀ t, d t ψ⟫ = 0)
    (hu₀0 : Tendsto (fun t => ‖u₀ t‖) (cocompact ℝ) (𝓝 0))
    (hc₀ : ∀ R, 0 ≤ R → ∫ t in -R..R, ‖u₀ t‖ ≤ c₀)
    (hvc : Continuous v) (hv : ∀ t, ‖v t‖ ≤ V) (hv0 : ∀ t, t ∉ Icc lo hi → v t = 0)
    (hone : ∫ t in lo..hi, ⟪u₀ t, v t⟫ = 1)
    (hb : ∀ t, HasDerivAt b (H t (b t) + (N t + s • v t)) t) (hNc : Continuous N)
    (hN : ∀ t, ‖N t‖ ≤ ε * (‖b t‖ + |s|)) (hbdd : ∃ S, ∀ t, ‖b t‖ ≤ S)
    (hgauss : ∀ t ψ, |⟪b t, G t ψ⟫| ≤ y t * ‖d t ψ‖) (hy : ∀ t, y t ∈ Icc 0 Yb)
    (hyd : ∀ t, HasDerivAt y (y' t) t) (hy' : ∀ t, y' t ≤ μ t * (‖b t‖ + |s|))
    (hμ : ∀ t, 0 ≤ μ t) (hm : ∀ t, HasDerivAt m (μ t) t) (hmI : ∀ t, m t ∈ Icc 0 K)
    (hy0 : Tendsto y atBot (𝓝 0))
    (hsmall : ε * (D * (c * (1 + V * c₀)) + c₀) * Real.exp (D * K) < 1) :
    s = 0 ∧ ∀ t, b t = 0 := by
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv 0)
  have hc₀0 : 0 ≤ c₀ := le_trans (by simp) (hc₀ 0 le_rfl)
  have hu₀c : Continuous u₀ := continuous_iff_continuousAt.2 fun t => (hu₀ t).continuousAt
  refine eq_zero_of_adjoint_readings (ι := Empty) (h := fun i => i.elim) (β := fun i => i.elim)
    (m₀ := fun i => i.elim) (Φ := Φ) (Φ' := Φ') (δ := 0) (c := c * (1 + V * c₀)) ha hκ hD
    (by positivity) hε le_rfl (by simp) hΦ hΦ0 hΦ' hσc hσ hlh hσ0 hκd hG hd hlip hdecomp
    (fun i => i.elim) (fun i => i.elim) ?_ (p₀ := 0) (p₀' := 0) (p₀'' := 0)
    (fun t => hasDerivAt_const t (0 : Y)) (by simp [hasDerivAt_const]) hu₀ (by simpa using horth₀)
    (by simpa using hrow₀) (by simp) (by simp) hu₀0 hc₀ hvc hv0
    (by simpa using hone) hb hNc hN hbdd (by simpa using hgauss) hy hyd hy' hμ hm hmI hy0
    (fun i => i.elim) (by simpa using hsmall)
  intro ρ f l r hlr hρ hρs
  obtain ⟨p, p', p'', u, u', hp, hq, hr, hu, hp'c, hp''c, hec, hdp, hGp, hrow, hrow', hp0, hp'0,
    hu0, huL⟩ := hadj ρ f l r hlr hρ hρs
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  -- correct by the kernel, so that the column is not seen
  set θ := -∫ t in lo..hi, ⟪u t, v t⟫
  refine ⟨p, p', p'', fun t => u t + θ • u₀ t, fun t => u' t + θ • u₀' t, fun i => i.elim, hp,
    hq, hr, fun t => (hu t).fun_add ((hu₀ t).const_smul θ), hp'c, hp''c, hec, hdp, hGp,
    fun t ψ => by rw [inner_add_left, real_inner_smul_left, horth₀, mul_zero, add_zero, hrow],
    fun t x => ?_, hp0, hp'0, squeeze_zero (fun _ => norm_nonneg _) (fun t => norm_add_le _ _)
      (by simpa [norm_smul] using hu0.add (hu₀0.const_mul |θ|)), ?_, fun R hR => ?_⟩
  · have h1 := hrow' t x
    have h2 := congrArg (θ * ·) (hrow₀ t x)
    simp only [inner_add_left, real_inner_smul_left, Finset.univ_eq_empty, Finset.sum_empty,
      sub_zero, mul_add, mul_zero] at h1 h2 ⊢
    linarith
  · simp only [inner_add_left, real_inner_smul_left, Finset.univ_eq_empty, Finset.sum_empty]
    rw [intervalIntegral.integral_add ((huc.inner hvc).intervalIntegrable _ _)
      (((hu₀c.inner hvc).const_mul θ).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      hone, mul_one, add_neg_cancel]
  set U := ∫ t in l..r, ‖ρ t • f‖
  have hθ : |θ| ≤ V * (c * U) := by
    rw [abs_neg, ← Real.norm_eq_abs]
    set R₁ := max 0 (max (-lo) hi)
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => V * ‖u t‖) hlh
      (MeasureTheory.ae_of_all _ fun t _ => (norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hv t) (norm_nonneg _)).trans_eq (mul_comm _ _)))
      ((huc.norm.const_mul _).intervalIntegrable _ _)).trans ?_
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((intervalIntegral.integral_mono_interval (c := -R₁) (d := R₁)
      ?_ hlh ?_ (MeasureTheory.ae_of_all _ fun t => norm_nonneg _)
      (huc.norm.intervalIntegrable _ _)).trans (huL R₁ (le_max_left _ _))) hV
    · linarith [le_max_left (-lo) hi, le_max_right 0 (max (-lo) hi)]
    · exact (le_max_right _ _).trans (le_max_right _ _)
  refine (intervalIntegral.integral_mono_on (g := fun t => ‖u t‖ + |θ| * ‖u₀ t‖) (by linarith)
    ((huc.add (hu₀c.const_smul θ)).norm.intervalIntegrable _ _)
    ((huc.norm.add (hu₀c.norm.const_mul _)).intervalIntegrable _ _)
    fun t _ => (norm_add_le _ _).trans_eq
      (by rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs])).trans ?_
  rw [intervalIntegral.integral_add (huc.norm.intervalIntegrable _ _)
    ((hu₀c.norm.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  refine (add_le_add (huL R hR) ((mul_le_mul_of_nonneg_left (hc₀ R hR) (abs_nonneg θ)).trans
    (mul_le_mul_of_nonneg_right hθ hc₀0))).trans_eq ?_
  ring

end FarTopology.InstantonClosed

end
