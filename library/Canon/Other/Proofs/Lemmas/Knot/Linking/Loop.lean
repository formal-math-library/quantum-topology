import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Manifold.PL.ComplexMotion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The linking number of continuous loops

The running means of a continuous closed curve over short intervals are continuously
differentiable and tend to it uniformly. The linking number of two disjoint continuous loops is
the linking number of their running means over short intervals. It agrees with the Gauss linking
number on continuously differentiable loops and is unchanged by homotopies through disjoint
continuous loops, so also by homeomorphisms of space that are the identity outside a bounded set.

## Main definitions

* `Canon.loopLinking`: the linking number of two disjoint continuous loops.

## Main results

* `Canon.loopLinking_eq_linkingNumber`, `Canon.loopLinking_eq_of_homotopy`,
  `Canon.loopLinking_comp_homeomorph`.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology unitInterval

namespace Canon

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The mean of a curve over the interval of length `1 / N` that starts at `s`. -/
def runningMean (N : ℕ) (γ : ℝ → Space) (s : ℝ) : Space :=
  ∫ t in (0 : ℝ)..1, γ (s + t / N)

/-- The linking number of two disjoint continuous loops: that of their running means over all
short enough intervals, and zero where there is no such common value. -/
def loopLinking (γ δ : ℝ → Space) : ℤ := by
  classical
  exact if h : ∃ k : ℤ, ∀ᶠ N : ℕ in atTop,
      gaussLinkingIntegral (runningMean N γ) (runningMean N δ) = k then h.choose else 0

variable {γ δ : ℝ → Space}

/-- Running means of periodic curves are periodic. -/
theorem periodic_runningMean {N : ℕ} (hγ : Periodic γ 1) : Periodic (runningMean N γ) 1 :=
  fun s => by
    simp only [runningMean]
    congr 1
    funext t
    rw [add_right_comm, hγ]

/-- The velocity of a running mean is a difference quotient of the curve. -/
theorem hasDerivAt_runningMean {N : ℕ} (hN : N ≠ 0) (hγ : Continuous γ) (s : ℝ) :
    HasDerivAt (runningMean N γ) ((N : ℝ) • (γ (s + 1 / N) - γ s)) s := by
  have hint : ∀ a b, IntervalIntegrable γ volume a b := fun a b => hγ.intervalIntegrable a b
  have hF : ∀ x, HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, γ t) (γ x) x := fun x =>
    hγ.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  have h := (((hF (s + 1 / N)).comp_add_const s (1 / (N : ℝ))).sub (hF s)).const_smul (N : ℝ)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [runningMean, intervalIntegral.integral_comp_add_div _ (Nat.cast_ne_zero.2 hN),
    zero_div, add_zero, Pi.smul_apply, Pi.sub_apply]
  rw [intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]

/-- Running means of continuous loops are continuously differentiable. -/
theorem contDiff_runningMean {N : ℕ} (hN : N ≠ 0) (hγ : Continuous γ) :
    ContDiff ℝ 1 (runningMean N γ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_runningMean hN hγ s).differentiableAt, ?_⟩
  rw [funext fun s => (hasDerivAt_runningMean hN hγ s).deriv]
  fun_prop

/-- Over short intervals the running means of a continuous family of loops are uniformly near
the loops. -/
theorem eventually_norm_runningMean_sub_lt {Γ : ℝ → ℝ → Space} (hΓ : Continuous (uncurry Γ))
    (hper : ∀ u, Periodic (Γ u) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, ‖runningMean N (Γ u) s - Γ u s‖ < ε := by
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hΓ.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2))) (ε / 2) (half_pos hε)
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hη,
    eventually_ge_atTop 1] with N hN hN1 u hu s
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  rw [← (periodic_runningMean (hper u)).sub_int_mul_eq ⌊s⌋, ← (hper u).sub_int_mul_eq ⌊s⌋,
    mul_one, Int.self_sub_floor]
  set r := Int.fract s
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hc : Continuous fun t : ℝ => Γ u (r + t / N) :=
    hΓ.comp (continuous_const.prodMk (by fun_prop))
  have hb : ∀ t ∈ uIoc (0 : ℝ) 1, ‖Γ u (r + t / N) - Γ u r‖ ≤ ε / 2 := fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    have h0 : 0 ≤ t / (N : ℝ) := div_nonneg ht.1.le (by linarith)
    have h1 : t / (N : ℝ) ≤ 1 / N := div_le_div_of_nonneg_right ht.2 (by linarith)
    have h2 : 1 / (N : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hN'
    have := huc (u, r + t / N) ⟨hu, by linarith [hr.1], by linarith [hr.2]⟩ (u, r)
      ⟨hu, hr.1, by linarith [hr.2]⟩
      (by rw [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg h0,
            max_eq_right h0]
          linarith)
    rw [← dist_eq_norm]
    exact this.le
  have hsub : runningMean N (Γ u) r - Γ u r = ∫ t in (0 : ℝ)..1, (Γ u (r + t / N) - Γ u r) := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, runningMean]
    simp
  rw [hsub]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_lt ?_
  simp only [sub_zero, abs_one, mul_one]
  linarith

/-- Two pairs of differentiable loops near a pair of loops far apart have one Gauss integral. -/
theorem gaussLinkingIntegral_eq_of_near {d : ℝ} (hd : ∀ s t, d ≤ ‖γ s - δ t‖)
    {γ₁ δ₁ γ₂ δ₂ : ℝ → Space} (h₁ : ContDiff ℝ 1 γ₁) (k₁ : ContDiff ℝ 1 δ₁)
    (h₂ : ContDiff ℝ 1 γ₂) (k₂ : ContDiff ℝ 1 δ₂) (p₁ : Periodic γ₁ 1) (q₁ : Periodic δ₁ 1)
    (p₂ : Periodic γ₂ 1) (q₂ : Periodic δ₂ 1) (a₁ : ∀ s, ‖γ₁ s - γ s‖ < d / 2)
    (b₁ : ∀ s, ‖δ₁ s - δ s‖ < d / 2) (a₂ : ∀ s, ‖γ₂ s - γ s‖ < d / 2)
    (b₂ : ∀ s, ‖δ₂ s - δ s‖ < d / 2) :
    gaussLinkingIntegral γ₁ δ₁ = gaussLinkingIntegral γ₂ δ₂ := by
  let Γ : I → ℝ → Space := fun x s => (1 - (x : ℝ)) • γ₁ s + (x : ℝ) • γ₂ s
  let Δ : I → ℝ → Space := fun x s => (1 - (x : ℝ)) • δ₁ s + (x : ℝ) • δ₂ s
  have hd₁ := (h₁.differentiable one_ne_zero)
  have hd₂ := (h₂.differentiable one_ne_zero)
  have ke₁ := (k₁.differentiable one_ne_zero)
  have ke₂ := (k₂.differentiable one_ne_zero)
  have hder : ∀ (x : I) s, deriv (Γ x) s = (1 - (x : ℝ)) • deriv γ₁ s + (x : ℝ) • deriv γ₂ s :=
    fun x s => (((hd₁ s).hasDerivAt.const_smul (1 - (x : ℝ))).add
      ((hd₂ s).hasDerivAt.const_smul (x : ℝ))).deriv
  have hder' : ∀ (x : I) s, deriv (Δ x) s = (1 - (x : ℝ)) • deriv δ₁ s + (x : ℝ) • deriv δ₂ s :=
    fun x s => (((ke₁ s).hasDerivAt.const_smul (1 - (x : ℝ))).add
      ((ke₂ s).hasDerivAt.const_smul (x : ℝ))).deriv
  have mix : ∀ {f g h : ℝ → Space} (x : I) (s : ℝ), ‖f s - h s‖ < d / 2 → ‖g s - h s‖ < d / 2 →
      (1 - (x : ℝ)) • f s + (x : ℝ) • g s ∈ Metric.ball (h s) (d / 2) := fun x s hf hg =>
    (convex_ball _ _) (by rwa [Metric.mem_ball, dist_eq_norm])
      (by rwa [Metric.mem_ball, dist_eq_norm])
      (sub_nonneg.2 x.2.2) x.2.1 (sub_add_cancel _ _)
  have hpair : ∀ x, AreDisjointLoops (Γ x) (Δ x) := fun x =>
    ⟨(h₁.const_smul _).add (h₂.const_smul _), (k₁.const_smul _).add (k₂.const_smul _),
      fun s => by simp only [Γ, p₁ s, p₂ s], fun s => by simp only [Δ, q₁ s, q₂ s],
      fun s t e => by
        have ha := mix (f := γ₁) (g := γ₂) (h := γ) x s (a₁ s) (a₂ s)
        have hb := mix (f := δ₁) (g := δ₂) (h := δ) x t (b₁ t) (b₂ t)
        simp only [Γ, Δ] at e
        rw [Metric.mem_ball, dist_eq_norm] at ha hb
        have := norm_sub_le_norm_sub_add_norm_sub (γ s)
          ((1 - (x : ℝ)) • δ₁ t + (x : ℝ) • δ₂ t) (δ t)
        rw [e, norm_sub_rev] at ha
        linarith [hd s t]⟩
  have hx : Continuous fun z : I × ℝ => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have := gaussLinkingIntegral_eq_of_homotopy (Γ := Γ) (Δ := Δ)
    (by fun_prop) ?_ (by fun_prop) ?_ hpair 0 1
  · simpa [Γ, Δ] using this
  · simp only [hder]
    exact ((continuous_const.sub hx).smul ((h₁.continuous_deriv le_rfl).comp continuous_snd)).add
      (hx.smul ((h₂.continuous_deriv le_rfl).comp continuous_snd))
  · simp only [hder']
    exact ((continuous_const.sub hx).smul ((k₁.continuous_deriv le_rfl).comp continuous_snd)).add
      (hx.smul ((k₂.continuous_deriv le_rfl).comp continuous_snd))

/-- Along a homotopy through disjoint continuous loops the running means over short intervals
have one Gauss integral, the linking number of each of the pairs. -/
theorem exists_eventually_gaussLinkingIntegral_eq {Γ Δ : ℝ → ℝ → Space}
    (hΓ : Continuous (uncurry Γ)) (hΔ : Continuous (uncurry Δ)) (pΓ : ∀ u, Periodic (Γ u) 1)
    (pΔ : ∀ u, Periodic (Δ u) 1) (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, Γ u s ≠ Δ u t) :
    ∃ k : ℤ, ∀ᶠ N : ℕ in atTop, ∀ u ∈ Icc (0 : ℝ) 1,
      gaussLinkingIntegral (runningMean N (Γ u)) (runningMean N (Δ u)) = k := by
  obtain ⟨c, hc0, hc⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))))
    |>.exists_forall_le' (a := 0) (f := fun z : ℝ × ℝ × ℝ => ‖Γ z.1 z.2.1 - Δ z.1 z.2.2‖)
      ((hΓ.comp (continuous_fst.prodMk continuous_snd.fst)).sub
        (hΔ.comp (continuous_fst.prodMk continuous_snd.snd))).norm.continuousOn
      fun z hz => norm_pos_iff.2 (sub_ne_zero.2 (h z.1 hz.1 _ _))
  have hfr : ∀ {f : ℝ → Space}, Periodic f 1 → ∀ s, f (Int.fract s) = f s := fun hf s => by
    simpa using hf.sub_int_mul_eq ⌊s⌋ (x := s)
  have hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, c ≤ ‖Γ u s - Δ u t‖ := fun u hu s t => by
    have := hc (u, Int.fract s, Int.fract t) ⟨hu, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    simpa [hfr (pΓ u), hfr (pΔ u)] using this
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (((eventually_norm_runningMean_sub_lt hΓ pΓ
    (half_pos hc0)).and (eventually_norm_runningMean_sub_lt hΔ pΔ (half_pos hc0))).and
      (eventually_ge_atTop 1))
  have hcu : ∀ {F : ℝ → ℝ → Space}, Continuous (uncurry F) → ∀ u, Continuous (F u) :=
    fun hF u => hF.comp (continuous_const.prodMk continuous_id)
  have hne : ∀ N ≥ N₀, N ≠ 0 := fun N hN => by have := (hN₀ N hN).2; omega
  have hpair : ∀ N ≥ N₀, ∀ u ∈ Icc (0 : ℝ) 1,
      AreDisjointLoops (runningMean N (Γ u)) (runningMean N (Δ u)) := fun N hN u hu =>
    ⟨contDiff_runningMean (hne N hN) (hcu hΓ u), contDiff_runningMean (hne N hN) (hcu hΔ u),
      periodic_runningMean (pΓ u), periodic_runningMean (pΔ u), fun s t e => by
        obtain ⟨⟨h1, h2⟩, -⟩ := hN₀ N hN
        have a := h1 u hu s
        have b := h2 u hu t
        rw [e, norm_sub_rev] at a
        linarith [hsep u hu s t, norm_sub_le_norm_sub_add_norm_sub (Γ u s)
          (runningMean N (Δ u) t) (Δ u t)]⟩
  obtain ⟨k, hk⟩ :=
    (hpair N₀ le_rfl 0 (left_mem_Icc.2 zero_le_one)).exists_int_gaussLinkingIntegral
  refine ⟨k, eventually_atTop.2 ⟨N₀, fun N hN u hu => ?_⟩⟩
  -- constant along the homotopy, and the same for all fine means at its start
  have hz : gaussLinkingIntegral (runningMean N (Γ 0)) (runningMean N (Δ 0)) = k := by
    rw [← hk]
    obtain ⟨⟨h1, h2⟩, -⟩ := hN₀ N hN
    obtain ⟨⟨h3, h4⟩, -⟩ := hN₀ N₀ le_rfl
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    exact gaussLinkingIntegral_eq_of_near (hsep 0 h0)
      (hpair N hN 0 h0).contDiff_left (hpair N hN 0 h0).contDiff_right
      (hpair N₀ le_rfl 0 h0).contDiff_left (hpair N₀ le_rfl 0 h0).contDiff_right
      (periodic_runningMean (pΓ 0)) (periodic_runningMean (pΔ 0)) (periodic_runningMean (pΓ 0))
      (periodic_runningMean (pΔ 0)) (h1 0 h0) (h2 0 h0) (h3 0 h0) (h4 0 h0)
  rw [← hz]
  have hx : Continuous fun z : I × ℝ => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hmean : ∀ {F : ℝ → ℝ → Space}, Continuous (uncurry F) →
      Continuous fun z : I × ℝ => runningMean N (F z.1) z.2 := fun {F} hF =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (z : I × ℝ) (t : ℝ) => F z.1 (z.2 + t / N))
      (Continuous.comp (g := uncurry F) (f := fun w : (I × ℝ) × ℝ =>
        ((w.1.1 : ℝ), w.1.2 + w.2 / N)) hF (by fun_prop)) 0 1
  have hmean' : ∀ {F : ℝ → ℝ → Space}, Continuous (uncurry F) →
      Continuous fun z : I × ℝ => deriv (runningMean N (F z.1)) z.2 := fun {F} hF => by
    simp only [(hasDerivAt_runningMean (hne N hN) (hcu hF _) _).deriv]
    exact ((Continuous.comp (g := uncurry F) (f := fun z : I × ℝ => ((z.1 : ℝ), z.2 + 1 / N)) hF
      (by fun_prop)).sub (Continuous.comp (g := uncurry F) (f := fun z : I × ℝ => ((z.1 : ℝ), z.2))
        hF (by fun_prop))).const_smul (N : ℝ)
  exact gaussLinkingIntegral_eq_of_homotopy (X := I)
    (Γ := fun x => runningMean N (Γ x)) (Δ := fun x => runningMean N (Δ x)) (hmean hΓ) (hmean' hΓ)
    (hmean hΔ) (hmean' hΔ) (fun x => hpair N hN x x.2) ⟨u, hu⟩ 0

/-- The defining property of the linking number of continuous loops. -/
theorem loopLinking_eq_of_eventually {k : ℤ} (h : ∀ᶠ N : ℕ in atTop,
    gaussLinkingIntegral (runningMean N γ) (runningMean N δ) = k) : loopLinking γ δ = k := by
  have hex : ∃ k : ℤ, ∀ᶠ N : ℕ in atTop,
      gaussLinkingIntegral (runningMean N γ) (runningMean N δ) = k := ⟨k, h⟩
  rw [loopLinking, dif_pos hex]
  obtain ⟨N, h1, h2⟩ := (hex.choose_spec.and h).exists
  exact_mod_cast h1.symm.trans h2

/-- The linking number is unchanged along a homotopy through disjoint continuous loops. -/
theorem loopLinking_eq_of_homotopy {Γ Δ : ℝ → ℝ → Space}
    (hΓ : Continuous (uncurry Γ)) (hΔ : Continuous (uncurry Δ)) (pΓ : ∀ u, Periodic (Γ u) 1)
    (pΔ : ∀ u, Periodic (Δ u) 1) (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, Γ u s ≠ Δ u t) :
    loopLinking (Γ 0) (Δ 0) = loopLinking (Γ 1) (Δ 1) := by
  obtain ⟨k, hk⟩ := exists_eventually_gaussLinkingIntegral_eq hΓ hΔ pΓ pΔ h
  rw [loopLinking_eq_of_eventually (hk.mono fun N hN => hN 0 (left_mem_Icc.2 zero_le_one)),
    loopLinking_eq_of_eventually (hk.mono fun N hN => hN 1 (right_mem_Icc.2 zero_le_one))]

/-- On differentiable loops it is the Gauss linking number. -/
theorem loopLinking_eq_linkingNumber (h : AreDisjointLoops γ δ) :
    loopLinking γ δ = linkingNumber h := by
  obtain ⟨c, hc0, hc⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))) |>.exists_forall_le' (a := 0)
    (f := fun z : ℝ × ℝ => ‖γ z.1 - δ z.2‖)
    ((h.contDiff_left.continuous.comp continuous_fst).sub
      (h.contDiff_right.continuous.comp continuous_snd)).norm.continuousOn
    fun z _ => norm_pos_iff.2 (sub_ne_zero.2 (h.apply_ne _ _))
  have hsep : ∀ s t, c ≤ ‖γ s - δ t‖ := fun s t => by
    have := hc (Int.fract s, Int.fract t) ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rwa [show γ (Int.fract s) = γ s by simpa using h.periodic_left.sub_int_mul_eq ⌊s⌋ (x := s),
      show δ (Int.fract t) = δ t by simpa using h.periodic_right.sub_int_mul_eq ⌊t⌋ (x := t)]
      at this
  refine loopLinking_eq_of_eventually ?_
  filter_upwards [eventually_norm_runningMean_sub_lt (Γ := fun _ => γ)
      (h.contDiff_left.continuous.comp continuous_snd) (fun _ => h.periodic_left) (half_pos hc0),
    eventually_norm_runningMean_sub_lt (Γ := fun _ => δ)
      (h.contDiff_right.continuous.comp continuous_snd) (fun _ => h.periodic_right) (half_pos hc0),
    eventually_ge_atTop 1] with N hγN hδN hN
  rw [linkingNumber_cast]
  exact gaussLinkingIntegral_eq_of_near hsep (contDiff_runningMean (by omega)
    h.contDiff_left.continuous) (contDiff_runningMean (by omega) h.contDiff_right.continuous)
    h.contDiff_left h.contDiff_right (periodic_runningMean h.periodic_left)
    (periodic_runningMean h.periodic_right) h.periodic_left h.periodic_right
    (hγN 0 (left_mem_Icc.2 zero_le_one)) (hδN 0 (left_mem_Icc.2 zero_le_one))
    (fun s => by simpa using half_pos hc0) fun s => by simpa using half_pos hc0

/-- A homeomorphism of space that is the identity outside a bounded set keeps linking numbers. -/
theorem loopLinking_comp_homeomorph (hγ : Continuous γ) (hδ : Continuous δ) (pγ : Periodic γ 1)
    (pδ : Periodic δ 1) (h : ∀ s t, γ s ≠ δ t) (G : Space ≃ₜ Space) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → G x = x) :
    loopLinking (fun s => G (γ s)) (fun s => G (δ s)) = loopLinking γ δ := by
  obtain ⟨H, hH, hH0, hH1, hbij, -⟩ := exists_isotopy_of_eq_id_off_bounded G hR
  have := loopLinking_eq_of_homotopy (Γ := fun u s => H u (γ s)) (Δ := fun u s => H u (δ s))
    (hH.comp (continuous_fst.prodMk (hγ.comp continuous_snd)))
    (hH.comp (continuous_fst.prodMk (hδ.comp continuous_snd)))
    (fun u s => congrArg (H u) (pγ s)) (fun u s => congrArg (H u) (pδ s))
    fun u _ s t e => h s t ((hbij u).1 e)
  simpa only [hH0, hH1] using this.symm

end Canon
