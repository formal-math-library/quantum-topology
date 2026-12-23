/-
Heights of a foliation near a point with prongs.
-/
import Canon.Lemmas.Surface.MeasuredFoliation.Development
import Canon.Lemmas.Surface.MeasuredFoliation.HalfPlane

/-!
# Heights near a point with prongs

Near a point with `k` prongs the leaves of a foliation are the level lines of the imaginary part of
a square root of `z ^ k`. Functions with these level lines that differ by isometries of the line can
be normalised so that their squares are one function, which tends to zero at the point.

## Main results

* `Surface.exists_sq_height`: the function.
-/

open Set Filter Complex
open scoped Topology Real

namespace Surface

attribute [local instance] lineAction

variable {X κ : Type*} [TopologicalSpace X] {q : X} {h : OpenPartialHomeomorph X ℂ} {k : ℕ}
  {U : κ → Set X} {f : κ → X → ℝ}

/-- **Squares of heights.** Let the level lines of the functions `f i` near a point `q` be those of
the imaginary part of a square root of `h ^ k`, for a coordinate `h` centred there, and let any two
of these functions differ by an isometry of the line. Then for one function `W`, which tends to zero
at `q`, every `f i` satisfies `(f i - c) ^ 2 = W` locally, and `W` is zero where `h ^ k` is a
non-negative real number. -/
theorem exists_sq_height (hq : q ∈ h.source) (h0 : h q = 0) (hk : 0 < k) (hU : ∀ i, IsOpen (U i))
    (hf : ∀ i, ContinuousOn (f i) (U i)) (hcov : ∀ᶠ x in 𝓝[≠] q, ∃ i, x ∈ U i)
    (hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, ∃ g : ℝ ≃ᵢ ℝ, ∀ᶠ y in 𝓝 x, f j y = g (f i y))
    (hlev : ∀ i, ∀ x ∈ U i, x ∈ h.source → x ≠ q → ∃ s : X → ℂ,
      (∀ᶠ w in 𝓝 x, ContinuousAt s w ∧ s w ^ 2 = h w ^ k) ∧
        SameLevels (f i) (fun w => (s w).im) x) :
    ∃ W : X → ℝ, Tendsto W (𝓝[≠] q) (𝓝 0) ∧ ∀ᶠ x in 𝓝[≠] q,
      (∀ i, x ∈ U i → ∃ c, ∀ᶠ w in 𝓝 x, W w = (f i w - c) ^ 2) ∧
        (W x = 0 ↔ ∃ t : ℝ, 0 ≤ t ∧ h x ^ k = t) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((h.open_target.eventually_mem (h0 ▸ h.map_source hq)).and
      ((h0 ▸ h.tendsto_symm hq).eventually (eventually_nhdsWithin_iff.1 hcov)))
  -- the covering of the punctured disc by a half-plane
  let R : ℝ := k / 2 * Real.log ρ
  have hP : IsOpen {ζ : ℂ | ζ.re < R} := isOpen_lt continuous_re continuous_const
  let a : ℂ := 2 / k
  have ha : a ≠ 0 := div_ne_zero two_ne_zero hkC
  have hare : ∀ ζ : ℂ, (a * ζ).re = 2 / k * ζ.re := fun ζ => by
    rw [show a = ((2 / k : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
  let E : ℂ → ℂ := fun ζ => exp (a * ζ)
  have hEc : Continuous E := by fun_prop
  have hE : ∀ ζ : ℂ, ζ.re < R → E ζ ∈ Metric.ball 0 ρ := fun ζ hζ => by
    rw [mem_ball_zero_iff, norm_exp, hare, ← Real.lt_log_iff_exp_lt hρ]
    calc 2 / k * ζ.re < 2 / k * R := mul_lt_mul_of_pos_left hζ (by positivity)
      _ = Real.log ρ := by simp only [R]; field_simp
  have hEk : ∀ ζ, E ζ ^ k = exp ζ ^ 2 := fun ζ => by
    rw [← exp_nat_mul, ← exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ hkC, Nat.cast_ofNat]
  let Ψ : ℂ → X := fun ζ => h.symm (E ζ)
  have hΨs : ∀ ζ : ℂ, ζ.re < R → Ψ ζ ∈ h.source := fun ζ hζ => h.map_target (hball _ (hE ζ hζ)).1
  have hhΨ : ∀ ζ : ℂ, ζ.re < R → h (Ψ ζ) = E ζ := fun ζ hζ => h.right_inv (hball _ (hE ζ hζ)).1
  have hΨq : ∀ ζ : ℂ, ζ.re < R → Ψ ζ ≠ q := fun ζ hζ e =>
    exp_ne_zero (a * ζ) ((hhΨ ζ hζ).symm.trans (e ▸ h0))
  have hΨm : ∀ ζ : ℂ, ζ.re < R → map Ψ (𝓝 ζ) = 𝓝 (Ψ ζ) := fun ζ hζ => by
    have h1 : map E (𝓝 ζ) = 𝓝 (E ζ) := (isOpenMap_exp.comp
      (Homeomorph.mulLeft₀ a ha).isOpenMap).map_nhds_eq (x := ζ) hEc.continuousAt
    rw [show Ψ = h.symm ∘ E from rfl, ← Filter.map_map, h1]
    exact h.symm.map_nhds_eq (hball _ (hE ζ hζ)).1
  have hΨc : ∀ ζ : ℂ, ζ.re < R → ContinuousAt Ψ ζ := fun ζ hζ => (hΨm ζ hζ).le
  have hΨU : ∀ ζ : ℂ, ζ.re < R → ∃ i, Ψ ζ ∈ U i := fun ζ hζ => (hball _ (hE ζ hζ)).2 (hΨq ζ hζ)
  -- the level lines on the half-plane
  have hlevΨ : ∀ i, ∀ ζ : ℂ, ζ.re < R → Ψ ζ ∈ U i →
      SameLevels (fun ζ => f i (Ψ ζ)) (fun ζ => (exp ζ).im) ζ := fun i ζ hζ hi => by
    obtain ⟨s, hs, hsl⟩ := hlev i _ hi (hΨs ζ hζ) (hΨq ζ hζ)
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1
      (((hΨc ζ hζ).eventually hs).and (hP.eventually_mem hζ))
    have hsq := (convex_ball ζ δ).isPreconnected.eq_or_eq_neg_of_sq_eq (f := fun ζ => s (Ψ ζ))
      (g := exp) (fun ζ' h => (ContinuousAt.comp (g := s) (hb ζ' h).1.1
        (hΨc ζ' (hb ζ' h).2)).continuousWithinAt) (by fun_prop) (fun ζ' h => by
          rw [Pi.pow_apply, Pi.pow_apply, (hb ζ' h).1.2, hhΨ ζ' (hb ζ' h).2, hEk])
      fun _ => exp_ne_zero _
    refine (hsl.comp (hΨc ζ hζ)).trans ?_
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds ζ hδ) (Metric.ball_mem_nhds ζ hδ)]
      with p hp
    show (s (Ψ p.1)).im = (s (Ψ p.2)).im ↔ _
    rcases hsq with h1 | h1
    · rw [show s (Ψ p.1) = exp p.1 from h1 hp.1, show s (Ψ p.2) = exp p.2 from h1 hp.2]
    · rw [show s (Ψ p.1) = -exp p.1 from h1 hp.1, show s (Ψ p.2) = -exp p.2 from h1 hp.2, neg_im,
        neg_im, neg_inj]
  have hne : ∀ i, ∀ ζ : ℂ, ζ.re < R → Ψ ζ ∈ U i → ¬∀ᶠ ζ' in 𝓝 ζ, f i (Ψ ζ') = f i (Ψ ζ) :=
    fun i ζ hζ hi hc => by
      obtain ⟨V, hV, hVi⟩ := (hlevΨ i ζ hζ hi).exists_mem_nhds
      have h1 : ∀ᶠ ζ' in 𝓝 ζ, (exp ζ').im = (exp ζ).im := by
        filter_upwards [hV, hc] with ζ' h1 h2 using (hVi ζ' h1 ζ (mem_of_mem_nhds hV)).1 h2
      have h2 : ∀ᶠ t in 𝓝 (exp ζ).im, t = (exp ζ).im := by
        change ∀ᶠ t in 𝓝 ((im ∘ exp) ζ), t = (exp ζ).im
        rw [← (isOpenMap_im.comp isOpenMap_exp).map_nhds_eq (x := ζ) (by fun_prop)]
        exact h1
      obtain ⟨t, ht, ht'⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {(exp ζ).im}ᶜ))).exists
      exact ht' ht
  -- one function on the half-plane
  let B : Set ℂ := {ζ | ζ.re < R}
  have hB : ((R - 1 : ℝ) : ℂ) ∈ B := by simp [B]
  have : ContractibleSpace B := (convex_halfSpace_re_lt R).contractibleSpace ⟨_, hB⟩
  have : LocallyPathConnectedSpace B := hP.locallyPathConnectedSpace
  have hΨB : Continuous fun b : B => Ψ b := continuous_iff_continuousAt.2 fun b =>
    (hΨc b b.2).comp continuous_subtype_val.continuousAt
  have hBn : ∀ (b : B) (p : ℂ → Prop), (∀ᶠ ζ in 𝓝 (b : ℂ), p ζ) ↔ ∀ᶠ b' : B in 𝓝 b, p b' :=
    fun b p => by rw [← hP.isOpenEmbedding_subtypeVal.map_nhds_eq b, eventually_map]
  have hcovB : ∀ b : B, ∃ i, b ∈ (fun b : B => Ψ b) ⁻¹' U i := fun b => hΨU b b.2
  have hrigid : ∀ i, ∀ b ∈ (fun b : B => Ψ b) ⁻¹' U i, ∀ g : ℝ ≃ᵢ ℝ,
      (∀ᶠ b' : B in 𝓝 b, g • f i (Ψ b') = f i (Ψ b')) → g = 1 := fun i b hb g hg => by
    obtain ⟨b', h1, h2⟩ :=
      ((not_eventually.1 (mt (hBn b _).2 (hne i b b.2 hb))).and_eventually hg).exists
    exact isometryEquiv_eq_one h1 h2 hg.self_of_nhds
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul (G := ℝ ≃ᵢ ℝ)
    (f := fun i (b : B) => f i (Ψ b)) (fun i => (hU i).preimage hΨB) hcovB (fun i j b hb => by
      obtain ⟨g, hg⟩ := hcompat i j _ hb
      exact ⟨g, hΨB.continuousAt.eventually hg⟩) hrigid
  classical
  let Y : ℂ → ℝ := fun ζ => if hζ : ζ ∈ B then dev ⟨ζ, hζ⟩ else 0
  have hYB : ∀ b : B, Y b = dev b := fun b => dif_pos b.2
  have hYf : ∀ i, ∀ ζ : ℂ, ζ.re < R → Ψ ζ ∈ U i → ∃ g : ℝ ≃ᵢ ℝ, ∀ᶠ ζ' in 𝓝 ζ,
      Y ζ' = g (f i (Ψ ζ')) := fun i ζ hζ hi => by
    obtain ⟨g, hg⟩ := hdev i ⟨ζ, hζ⟩ hi
    exact ⟨g, (hBn ⟨ζ, hζ⟩ _).2 (hg.mono fun b hb => (hYB b).trans hb)⟩
  have hYc : ContinuousOn Y {ζ | ζ.re < R} := fun ζ hζ => by
    obtain ⟨i, hi⟩ := hΨU ζ hζ
    obtain ⟨g, hg⟩ := hYf i ζ hζ hi
    exact ((g.continuous.continuousAt.comp (((hf i).continuousAt ((hU i).mem_nhds hi)).comp
      (hΨc ζ hζ))).congr (hg.mono fun _ h => h.symm)).continuousWithinAt
  obtain ⟨y₀, hy₀, hlim⟩ := exists_limit hYc fun ζ hζ => by
    obtain ⟨i, hi⟩ := hΨU ζ hζ
    obtain ⟨g, hg⟩ := hYf i ζ hζ hi
    refine (hlevΨ i ζ hζ hi).symm.trans ?_ |>.symm
    filter_upwards [hg.prod_mk hg] with p hp
    rw [hp.1, hp.2, g.injective.eq_iff]
  -- its square is periodic
  let T : ℂ := k * π * I
  have hTre : ∀ ζ : ℂ, (ζ + T).re = ζ.re := fun ζ => by simp [T]
  have hET : ∀ ζ, E (ζ + T) = E ζ := fun ζ => by
    have : a * (ζ + T) = a * ζ + 2 * π * I := by
      simp only [a, T]
      field_simp
    simp only [E, this, exp_periodic _]
  have hT : ∀ b : B, (b : ℂ) + T ∈ B := fun b => (hTre b).trans_lt b.2
  have hΨT : ∀ ζ, Ψ (ζ + T) = Ψ ζ := fun ζ => congrArg h.symm (hET ζ)
  obtain ⟨g, hg⟩ := exists_forall_eq_smul_of_eventually_eq_smul hcovB hrigid hdev
    (dev' := fun b => dev ⟨b + T, hT b⟩) fun i b hb => by
      obtain ⟨g, hg⟩ := hdev i ⟨b + T, hT b⟩ (by rwa [mem_preimage, hΨT])
      have hc : Continuous fun b : B => (⟨b + T, hT b⟩ : B) := by fun_prop
      exact ⟨g, (hc.continuousAt.eventually hg).mono fun b' hb' => hb'.trans (by rw [hΨT])⟩
  have hYT : ∀ ζ ∈ B, Y (ζ + T) = g (Y ζ) := fun ζ hζ =>
    (hYB ⟨ζ + T, hT ⟨ζ, hζ⟩⟩).trans ((hg ⟨ζ, hζ⟩).trans (congrArg g (hYB ⟨ζ, hζ⟩).symm))
  have hfix : g y₀ = y₀ := by
    have h1 : (exp ((R - 1 : ℝ) : ℂ)).im = 0 := exp_ofReal_im _
    have h2 : (exp ((R - 1 : ℝ) + T)).im = 0 := by
      have : exp T = ((-1 : ℝ) ^ k : ℝ) := by
        rw [show T = k * (π * I) by simp only [T]; ring, exp_nat_mul, exp_pi_mul_I]
        push_cast
        rfl
      rw [exp_add, this, ← ofReal_exp, ← ofReal_mul, ofReal_im]
    have h3 := hYT _ hB
    rwa [(hy₀ _ hB).2 h1, (hy₀ _ ((hTre _).trans_lt hB)).2 h2, eq_comm] at h3
  have hsq : ∀ (g : ℝ ≃ᵢ ℝ) (y y' : ℝ), (g y - g y') ^ 2 = (y - y') ^ 2 := fun g y y' => by
    rw [← sq_abs, ← Real.dist_eq, g.dist_eq, Real.dist_eq, sq_abs]
  let F : ℂ → ℝ := fun ζ => (Y ζ - y₀) ^ 2
  have hF : Function.Periodic F T := fun ζ => by
    by_cases hζ : ζ ∈ B
    · simp only [F, hYT ζ hζ]
      rw [← hsq g (Y ζ), hfix]
    · have h1 : ζ + T ∉ B := fun h => hζ ((hTre ζ).symm.trans_lt h)
      simp only [F, Y, dif_neg hζ, dif_neg h1]
  let L : X → ℂ := fun x => k / 2 * log (h x)
  have hLre : ∀ x, (L x).re = k / 2 * Real.log ‖h x‖ := fun x => by
    rw [show L x = ((k / 2 : ℝ) : ℂ) * log (h x) by simp [L], re_ofReal_mul, log_re]
  have hLim : ∀ x, |(L x).im| ≤ k / 2 * π := fun x => by
    rw [show L x = ((k / 2 : ℝ) : ℂ) * log (h x) by simp [L], im_ofReal_mul, log_im, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < k / 2)]
    exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (by positivity)
  have hW : ∀ ζ : ℂ, ζ.re < R → F (L (Ψ ζ)) = F ζ := fun ζ hζ => by
    obtain ⟨n, hn⟩ := log_exp_exists (a * ζ)
    have : L (Ψ ζ) = ζ + n * T := by
      simp only [L, hhΨ ζ hζ, E, hn, a, T]
      field_simp
    rw [this, hF.int_mul n ζ]
  have hsrc : ∀ᶠ x in 𝓝[≠] q, x ∈ h.source ∧ x ≠ q :=
    ((h.open_source.eventually_mem hq).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hne0 : ∀ x, x ∈ h.source ∧ x ≠ q → h x ≠ 0 := fun x hx e =>
    hx.2 (h.injOn hx.1 hq (e.trans h0.symm))
  have hbot : Tendsto (fun x => (L x).re) (𝓝[≠] q) atBot := by
    have h1 : Tendsto h (𝓝[≠] q) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
      ⟨h0 ▸ (h.continuousAt hq).tendsto.mono_left nhdsWithin_le_nhds, hsrc.mono hne0⟩
    simp only [hLre]
    exact (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero.comp h1)).const_mul_atBot
      (by positivity)
  refine ⟨fun x => F (L x), ?_, ?_⟩
  · have h1 : Tendsto (fun x => Y (L x)) (𝓝[≠] q) (𝓝 y₀) := Metric.tendsto_nhds.2 fun ε hε => by
      obtain ⟨M, hM⟩ := hlim (k / 2 * π) ε hε
      filter_upwards [hbot.eventually_lt_atBot M] with x hx using hM _ hx (hLim x)
    simpa using (h1.sub_const y₀).pow 2
  · filter_upwards [hsrc, hbot.eventually_lt_atBot R] with x hx hxR
    have hEL : E (L x) = h x := by
      have : a * L x = log (h x) := by
        simp only [a, L]
        field_simp
      simp only [E, this, exp_log (hne0 x hx)]
    have hxL : Ψ (L x) = x := (congrArg h.symm hEL).trans (h.left_inv hx.1)
    refine ⟨fun i hi => ?_, (pow_eq_zero_iff two_ne_zero).trans (sub_eq_zero.trans
      ((hy₀ _ hxR).trans ?_))⟩
    · obtain ⟨g, hg⟩ := hYf i (L x) hxR (hxL.symm ▸ hi)
      refine ⟨g.symm y₀, ?_⟩
      rw [← hxL, ← hΨm _ hxR, eventually_map]
      filter_upwards [hg, hP.mem_nhds hxR] with ζ h1 h2
      rw [hW ζ h2, ← hsq g, g.apply_symm_apply, ← h1]
    · rw [← hEL, hEk]
      refine ⟨fun h1 => ⟨(exp (L x)).re ^ 2, sq_nonneg _, ?_⟩, fun ⟨t, ht, h1⟩ => ?_⟩
      · rw [ofReal_pow, ← conj_eq_iff_re.1 (conj_eq_iff_im.2 h1), ofReal_re]
      · rw [← Real.sq_sqrt ht, ofReal_pow] at h1
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with e | e <;> simp [e]

end Surface
