/-
A nonvanishing plane field with a continuous logarithm has no orbit trapped in a compact set.
-/
import Canon.Lemmas.Teichmuller.Umlaufsatz
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# No trapped orbit for a plane field of turning number zero

Let `X = exp ∘ L` be a vector field on the plane with a flow, `L` continuous. No simple closed
regular curve has velocity within an angle `< π` of `X`: by Hopf's Umlaufsatz the velocity makes
one turn while `X` makes none. A periodic orbit is such a curve. An orbit that stays in a compact
set comes back near a point; two crossings of a short transversal with no crossing between them
that lies between them on the transversal give such a curve, the orbit between the crossings
closed up in flow coordinates. So no orbit stays in a compact set.

## Main results

* `StableMappingClass.DiscDiffeo.not_simple_closed_of_slitPlane`: the closed curve obstruction.
* `StableMappingClass.DiscDiffeo.exists_time_notMem`: no orbit stays in a compact set.
-/

open Set Filter Topology Metric
open scoped ContDiff Complex

namespace StableMappingClass.DiscDiffeo

/-- A simple closed regular curve is not everywhere within an angle less than `π` of a field
with a continuous logarithm. -/
theorem not_simple_closed_of_slitPlane {L : ℂ → ℂ} (hL : Continuous L) {c : ℝ → ℂ}
    (hc : ContDiff ℝ 1 c) (hper : Function.Periodic c 1) (hinj : InjOn c (Ico 0 1))
    (h : ∀ t, deriv c t / Complex.exp (L (c t)) ∈ Complex.slitPlane) : False := by
  have hd : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hreg : ∀ t, deriv c t ≠ 0 := fun t e => by
    simpa [e] using Complex.slitPlane_ne_zero (h t)
  set q : ℝ → ℂ := fun t => deriv c t / Complex.exp (L (c t)) with hq
  have hqc : Continuous q :=
    hd.div (Complex.continuous_exp.comp (hL.comp hc.continuous)) fun _ => Complex.exp_ne_zero _
  set V : ℝ → ℂ := fun t => Complex.exp (-(L (c t) + Complex.log (q t)) / 2) with hV
  have hVc : Continuous V := by
    have hlog : Continuous fun t => Complex.log (q t) :=
      continuous_iff_continuousAt.2 fun t => hqc.continuousAt.clog (h t)
    exact Complex.continuous_exp.comp
      (((hL.comp hc.continuous).add hlog).neg.div_const 2)
  have hsq : ∀ t, V t ^ 2 * deriv c t = 1 := by
    intro t
    have e : V t ^ 2 = (Complex.exp (L (c t)) * q t)⁻¹ := by
      rw [hV, ← Complex.exp_nat_mul]
      have e1 : Complex.exp (Complex.log (q t)) = q t :=
        Complex.exp_log (Complex.slitPlane_ne_zero (h t))
      conv_rhs => rw [← e1, ← Complex.exp_add, ← Complex.exp_neg]
      congr 1
      push_cast
      ring
    rw [e, hq]
    simp only
    rw [mul_div_cancel₀ _ (Complex.exp_ne_zero _), inv_mul_cancel₀ (hreg t)]
  obtain ⟨r, hr, e⟩ := Teichmuller.Umlaufsatz.exists_neg_mul hc hreg hper hinj
    hVc.continuousOn (one_ne_zero (α := ℂ))
    fun t _ => ⟨1, one_pos, by rw [hsq t]; simp⟩
  have h01 : V 1 = V 0 := by
    have e0 : c 1 = c 0 := by simpa using hper 0
    have ed : deriv c 1 = deriv c 0 := by simpa using Teichmuller.Umlaufsatz.deriv_periodic hper 0
    simp only [hV, hq, e0, ed]
  rw [h01] at e
  have h1 : ((r : ℂ) - 1) * V 0 = 0 := by linear_combination -e
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have : r = 1 := by exact_mod_cast sub_eq_zero.1 h2
    linarith
  · exact Complex.exp_ne_zero _ h2

variable {X L : ℂ → ℂ} {Θ : ℝ → ℂ → ℂ}

/-- Orbits of the flow are continuously differentiable in time. -/
theorem contDiff_orbit (hΘ : ContDiff ℝ 1 fun p : ℝ × ℂ => Θ p.1 p.2) (x : ℂ) :
    ContDiff ℝ 1 fun t => Θ t x :=
  hΘ.comp (contDiff_id.prodMk contDiff_const)

/-- A field with a continuous logarithm has no closed orbit. -/
theorem flow_ne_self (hX : ∀ z, X z = Complex.exp (L z)) (hL : Continuous L)
    (hΘ : ContDiff ℝ 1 fun p : ℝ × ℂ => Θ p.1 p.2) (h0 : ∀ z, Θ 0 z = z)
    (hd : ∀ t z, HasDerivAt (fun s => Θ s z) (X (Θ t z)) t)
    (hadd : ∀ s t z, Θ (s + t) z = Θ s (Θ t z)) {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    Θ t z ≠ z := by
  intro hfix
  have hγ := contDiff_orbit hΘ z
  -- the periods
  let G : AddSubgroup ℝ :=
    { carrier := {T | Θ T z = z}
      zero_mem' := h0 z
      add_mem' := fun {a b} (ha : Θ a z = z) (hb : Θ b z = z) => by
        change Θ (a + b) z = z
        rw [hadd, hb, ha]
      neg_mem' := fun {a} (ha : Θ a z = z) => by
        change Θ (-a) z = z
        conv_lhs => rw [← ha, ← hadd, neg_add_cancel, h0] }
  have hGc : IsClosed (G : Set ℝ) := isClosed_eq hγ.continuous continuous_const
  rcases G.dense_or_cyclic with hG | ⟨T, hT⟩
  · have hconst : (fun s => Θ s z) = fun _ => z := funext fun s =>
      show s ∈ (G : Set ℝ) by rw [← hGc.closure_eq, hG.closure_eq]; trivial
    have := hd 0 z
    rw [hconst] at this
    exact Complex.exp_ne_zero (L z) (by
      rw [← hX, ← h0 z]; exact this.unique (hasDerivAt_const 0 z))
  have hmem : ∀ s, Θ s z = z ↔ ∃ n : ℤ, n • T = s := fun s => by
    change s ∈ G ↔ _
    rw [hT, AddSubgroup.mem_closure_singleton]
  have hT0 : T ≠ 0 := by
    rintro rfl
    obtain ⟨n, hn⟩ := (hmem t).1 hfix
    exact ht (by simpa using hn.symm)
  -- normalise the period to be positive
  have hpos : 0 < |T| := abs_pos.2 hT0
  have hmem' : ∀ s, Θ s z = z ↔ ∃ n : ℤ, n • |T| = s := fun s => by
    rw [hmem]
    rcases abs_choice T with e | e <;> rw [e]
    exact ⟨fun ⟨n, hn⟩ => ⟨-n, by simpa using hn⟩, fun ⟨n, hn⟩ => ⟨-n, by simpa using hn⟩⟩
  set c : ℝ → ℂ := fun s => Θ (s * |T|) z with hcdef
  have hcd : ∀ s, HasDerivAt c (|T| • X (c s)) s := fun s => by
    simpa [hcdef, Function.comp_def] using
      (hd (s * |T|) z).scomp s ((hasDerivAt_id s).mul_const |T|)
  refine not_simple_closed_of_slitPlane hL (c := c)
    (hγ.comp (contDiff_id.mul contDiff_const)) (fun s => ?_) (fun s hs u hu e => ?_) fun s => ?_
  · change Θ ((s + 1) * |T|) z = Θ (s * |T|) z
    have : Θ |T| z = z := (hmem' _).2 ⟨1, one_zsmul _⟩
    rw [add_mul, one_mul, hadd, this]
  · have e' : Θ ((u - s) * |T|) z = z := by
      have e1 := congrArg (Θ (-(s * |T|))) e
      simp only [hcdef, ← hadd, neg_add_cancel, h0] at e1
      rw [show (u - s) * |T| = -(s * |T|) + u * |T| by ring]
      exact e1.symm
    obtain ⟨n, hn⟩ := (hmem' _).1 e'
    rw [zsmul_eq_mul] at hn
    have hn' : (n : ℝ) = u - s := mul_right_cancel₀ hpos.ne' hn
    have : n = 0 := by
      have h1 : |(n : ℝ)| < 1 := by
        rw [hn', abs_lt]; constructor <;> linarith [hs.1, hs.2, hu.1, hu.2]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [this, Int.cast_zero] at hn'
    linarith
  · rw [(hcd s).deriv, ← hX, Complex.real_smul,
      mul_div_cancel_right₀ _ (by rw [hX]; exact Complex.exp_ne_zero _)]
    exact Complex.ofReal_mem_slitPlane.2 hpos

/-- Near a point of a flow without zeros, orbits cross the line through the point that is normal
to the field only once in a short time. -/
theorem exists_transversal (hX : ∀ z, X z = Complex.exp (L z)) (hL : Continuous L)
    (hΘ : ContDiff ℝ 1 fun p : ℝ × ℂ => Θ p.1 p.2) (h0 : ∀ z, Θ 0 z = z)
    (hd : ∀ t z, HasDerivAt (fun s => Θ s z) (X (Θ t z)) t) (p : ℂ) :
    ∃ τ > 0, ∃ δ > 0, ∀ z ∈ closedBall p δ,
      StrictMonoOn (fun u => ((Θ u z - p) / X p).re) (Icc (-τ) τ) := by
  have hXc : Continuous X := by rw [funext hX]; exact Complex.continuous_exp.comp hL
  have hp : X p ≠ 0 := by rw [hX]; exact Complex.exp_ne_zero _
  have hg : Continuous fun q : ℝ × ℂ => (X (Θ q.1 q.2) / X p).re :=
    Complex.continuous_re.comp ((hXc.comp hΘ.continuous).div_const _)
  have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), p), 0 < (X (Θ q.1 q.2) / X p).re :=
    hg.continuousAt.eventually (Ioi_mem_nhds (by simp [h0, hp]))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, by positivity, ε / 2, by positivity, fun z hz => ?_⟩
  set f : ℝ → ℝ := fun u => ((Θ u z - p) / X p).re
  have hf : ∀ u, HasDerivAt f (X (Θ u z) / X p).re u := fun u =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (((hd u z).sub_const p).div_const (X p))
  change StrictMonoOn f (Icc (-(ε / 2)) (ε / 2))
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun u _ => (hf u).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Icc] at hu
  rw [(hf u).deriv]
  apply @hball (u, z)
  rw [Prod.dist_eq]
  refine max_lt ?_ ?_
  · rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.1, hu.2]
  · linarith [mem_closedBall.1 hz]

/-- The signed distance to a line is affine, so it vanishes on a segment with ends on the line. -/
theorem re_eq_zero_of_mem_segment {z w q p v : ℂ} (hz : ((z - p) / v).re = 0)
    (hw : ((w - p) / v).re = 0) (hq : q ∈ segment ℝ z w) : ((q - p) / v).re = 0 := by
  obtain ⟨s, s', -, -, hss, rfl⟩ := hq
  have e : (s : ℂ) + s' = 1 := by exact_mod_cast hss
  have e' : (s • z + s' • w - p) / v = (s : ℂ) * ((z - p) / v) + (s' : ℂ) * ((w - p) / v) := by
    rw [Complex.real_smul, Complex.real_smul, mul_div_assoc', mul_div_assoc', ← add_div]
    congr 1
    linear_combination p * e
  rw [e', Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hz, hw]
  ring

/-- The cut-off used to close up an orbit segment: its derivative is bounded. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ M, 0 ≤ M ∧ ∀ x, |deriv Real.smoothTransition x| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hM x hx).trans (le_max_left _ _)
  · have : deriv Real.smoothTransition x = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds hx] with y hy
          exact Real.smoothTransition.zero_of_nonpos hy.le
        rw [h.deriv_eq, deriv_const]
      · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds hx] with y hy
          exact Real.smoothTransition.one_of_one_le hy.le
        rw [h.deriv_eq, deriv_const]
    rw [this, abs_zero]
    exact le_max_right _ _

/-- Two close crossings of a transversal by one orbit, with no crossing between them in the
segment that they bound, cannot exist. -/
theorem not_closing (hX : ∀ z, X z = Complex.exp (L z)) (hL : Continuous L)
    (hΘ : ContDiff ℝ 1 fun p : ℝ × ℂ => Θ p.1 p.2) (h0 : ∀ z, Θ 0 z = z)
    (hd : ∀ t z, HasDerivAt (fun s => Θ s z) (X (Θ t z)) t)
    (hadd : ∀ s t z, Θ (s + t) z = Θ s (Θ t z)) {p : ℂ} {τ : ℝ} (hτ : 0 < τ) {δ : ℝ}
    (hrig : ∀ z ∈ closedBall p δ, ∀ u ∈ Icc (-τ) τ, ∀ u' ∈ Icc (-τ) τ,
      ((Θ u z - p) / X p).re = ((Θ u' z - p) / X p).re → u = u')
    (hdir : ∀ u ∈ Icc (-τ) τ, ∀ z ∈ closedBall p δ, ∀ w ∈ closedBall (0 : ℂ) δ,
      0 < ((X (Θ u z) + fderiv ℝ (Θ u) z w) / X (Θ u z)).re)
    {x : ℂ} {a b : ℝ} {M : ℝ} (hM : ∀ s, |deriv Real.smoothTransition s| ≤ M)
    (hab : 2 * τ < b - a) (ha : ((Θ a x - p) / X p).re = 0) (hb : ((Θ b x - p) / X p).re = 0)
    (hap : Θ a x ∈ closedBall p δ) (hbp : Θ b x ∈ closedBall p δ)
    (hsmall : (M / τ) * ‖Θ a x - Θ b x‖ ≤ δ)
    (hno : ∀ u ∈ Ioo a b, Θ u x ∉ segment ℝ (Θ a x) (Θ b x)) : False := by
  set γ : ℝ → ℂ := fun t => Θ t x with hγdef
  set η : ℝ → ℝ := fun t => Real.smoothTransition ((t - (b - τ)) / τ) with hηdef
  set σ : ℝ → ℂ := fun t => γ b + η t • (γ a - γ b) with hσdef
  set c₀ : ℝ → ℂ := fun t => Θ (t - b) (σ t) with hc₀def
  have hη : ContDiff ℝ 1 η :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const τ)
  have hσ : ContDiff ℝ 1 σ := contDiff_const.add (hη.smul contDiff_const)
  have hc₀ : ContDiff ℝ 1 c₀ :=
    hΘ.comp ((contDiff_id.sub contDiff_const).prodMk hσ)
  have heq₀ : ∀ t, t ≤ b - τ → c₀ t = γ t := fun t ht => by
    have : η t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le)
    simp only [hc₀def, hσdef, this, zero_smul, add_zero, hγdef, ← hadd, sub_add_cancel]
  have heq₁ : ∀ t, b ≤ t → c₀ t = γ (t - b + a) := fun t ht => by
    have : η t = 1 := Real.smoothTransition.one_of_one_le
      (by rw [le_div_iff₀ hτ]; linarith)
    simp only [hc₀def, hσdef, this, one_smul, add_sub_cancel, hγdef, ← hadd]
  have hσseg : ∀ t, σ t ∈ segment ℝ (γ a) (γ b) := fun t => by
    rw [segment_eq_image']
    refine ⟨1 - η t, ⟨by linarith [Real.smoothTransition.le_one ((t - (b - τ)) / τ)],
      by linarith [Real.smoothTransition.nonneg ((t - (b - τ)) / τ)]⟩, ?_⟩
    simp only [hσdef]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hσball : ∀ t, σ t ∈ closedBall p δ := fun t =>
    (convex_closedBall p δ).segment_subset hap hbp (hσseg t)
  have hline : ∀ w ∈ segment ℝ (γ a) (γ b), ((w - p) / X p).re = 0 := fun w hw =>
    re_eq_zero_of_mem_segment ha hb hw
  -- the velocity
  have hvel : ∀ t, t ≤ b → 0 < (deriv c₀ t / X (c₀ t)).re := by
    intro t ht
    have hηd : HasDerivAt η (deriv Real.smoothTransition ((t - (b - τ)) / τ) * (1 / τ)) t := by
      have h1 : HasDerivAt (fun t => (t - (b - τ)) / τ) (1 / τ) t :=
        ((hasDerivAt_id t).sub_const _).div_const τ
      exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp
        t h1
    set r₀ : ℝ := deriv Real.smoothTransition ((t - (b - τ)) / τ) * (1 / τ) with hr₀
    have hσd : HasDerivAt σ (r₀ • (γ a - γ b)) t :=
      (hηd.smul_const _).const_add _
    set D := fderiv ℝ (fun q : ℝ × ℂ => Θ q.1 q.2) (t - b, σ t) with hD
    have hDd : HasFDerivAt (fun q : ℝ × ℂ => Θ q.1 q.2) D (t - b, σ t) :=
      (hΘ.differentiable one_ne_zero _).hasFDerivAt
    have hcd : HasDerivAt c₀ (D (1, r₀ • (γ a - γ b))) t :=
      hDd.comp_hasDerivAt (f := fun s => (s - b, σ s)) t
        (((hasDerivAt_id t).sub_const b).prodMk hσd)
    have hD1 : D (1, 0) = X (c₀ t) := by
      have h1 : HasDerivAt (fun s => Θ s (σ t)) (D (1, 0)) (t - b) :=
        hDd.comp_hasDerivAt (f := fun s => (s, σ t)) (t - b)
          ((hasDerivAt_id (t - b)).prodMk (hasDerivAt_const (t - b) (σ t)))
      exact h1.unique (hd (t - b) (σ t))
    have hD2 : fderiv ℝ (Θ (t - b)) (σ t) = D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ) :=
      (hDd.comp (σ t) ((hasFDerivAt_const (t - b) (σ t)).prodMk (hasFDerivAt_id (σ t)))).fderiv
    have hval : D (1, r₀ • (γ a - γ b)) =
        X (c₀ t) + fderiv ℝ (Θ (t - b)) (σ t) (r₀ • (γ a - γ b)) := by
      rw [hD2, ← hD1, ContinuousLinearMap.comp_apply, ← map_add]
      congr 1
      simp
    rw [hcd.deriv, hval]
    by_cases htτ : b - τ ≤ t
    · have hu : t - b ∈ Icc (-τ) τ := ⟨by linarith, by linarith⟩
      have hr : ‖r₀ • (γ a - γ b)‖ ≤ δ := by
        rw [norm_smul, hr₀, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.2 hτ)]
        refine le_trans ?_ hsmall
        rw [div_eq_mul_one_div M τ]
        gcongr
        exact hM _
      exact hdir _ hu _ (hσball t) (r₀ • (γ a - γ b)) (by simpa using hr)
    · have : r₀ = 0 := by
        have h : Real.smoothTransition =ᶠ[𝓝 ((t - (b - τ)) / τ)] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (div_neg_of_neg_of_pos (by linarith : t - (b - τ) < 0) hτ)]
            with y hy
          exact Real.smoothTransition.zero_of_nonpos hy.le
        rw [hr₀, h.deriv_eq, deriv_const, zero_mul]
      rw [this, zero_smul, map_zero, add_zero,
        div_self (by rw [hX]; exact Complex.exp_ne_zero _)]
      simp
  -- the closed curve
  set T := b - a with hT
  set c : ℝ → ℂ := fun t => c₀ (a + T * Int.fract t) with hcdef
  have hloc : ∀ t, ∃ u, u ≤ b ∧ ∃ k : ℝ, c =ᶠ[𝓝 t] (fun s => c₀ (T * s + k)) ∧ T * t + k = u := by
    intro t
    by_cases hf : Int.fract t = 0
    · refine ⟨b, le_rfl, b - T * t, ?_, by ring⟩
      have hn : t = ⌊t⌋ := by
        have := Int.floor_add_fract t
        linarith
      have hw : 0 < min 1 (τ / T) := lt_min one_pos (div_pos hτ (by linarith))
      filter_upwards [Ioo_mem_nhds (by linarith : t - min 1 (τ / T) < t)
        (by linarith : t < t + min 1 (τ / T))] with s hs
      have h1 := min_le_left 1 (τ / T)
      rcases lt_or_ge s t with hst | hst
      · have : Int.fract s = s - t + 1 := by
          rw [Int.fract_eq_iff]
          exact ⟨by linarith [hs.1], by linarith, ⟨⌊t⌋ - 1, by push_cast; linarith⟩⟩
        simp only [hcdef, this]
        congr 1
        rw [hT]; ring
      · have : Int.fract s = s - t := by
          rw [Int.fract_eq_iff]
          exact ⟨by linarith, by linarith [hs.2], ⟨⌊t⌋, by linarith⟩⟩
        have hsT : T * (s - t) ≤ τ := by
          have h2 : s - t ≤ τ / T := by linarith [hs.2, min_le_right 1 (τ / T)]
          calc T * (s - t) ≤ T * (τ / T) := by
                exact mul_le_mul_of_nonneg_left h2 (by linarith)
            _ = τ := mul_div_cancel₀ _ (by linarith)
        simp only [hcdef, this]
        have h3 : (0 : ℝ) ≤ T * (s - t) := mul_nonneg (by linarith) (by linarith)
        rw [heq₀ _ (by linarith), heq₁ _ (by linarith)]
        congr 1
        rw [hT]; ring
    · refine ⟨a + T * Int.fract t, ?_, a - T * ⌊t⌋, ?_, ?_⟩
      · have : T * Int.fract t ≤ T := mul_le_of_le_one_right (by linarith) (Int.fract_lt_one t).le
        linarith
      · have hlt : (⌊t⌋ : ℝ) < t := by
          rcases lt_or_eq_of_le (Int.fract_nonneg t) with h | h
          · linarith [Int.floor_add_fract t]
          · exact absurd h.symm hf
        filter_upwards [Ioo_mem_nhds hlt (Int.lt_floor_add_one t)] with s hs
        have : Int.fract s = s - ⌊t⌋ := by
          rw [Int.fract_eq_iff]
          exact ⟨by linarith [hs.1], by linarith [hs.2], ⟨⌊t⌋, by ring⟩⟩
        simp only [hcdef, this]
        congr 1
        ring
      · rw [Int.fract]; ring
  have hc : ContDiff ℝ 1 c := contDiff_iff_contDiffAt.2 fun t => by
    obtain ⟨u, -, k, hev, -⟩ := hloc t
    exact (hc₀.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).contDiffAt
      |>.congr_of_eventuallyEq hev
  refine not_simple_closed_of_slitPlane hL (c := c) hc (fun t => ?_)
    (fun s hs u hu e => ?_) fun t => ?_
  · change c₀ _ = c₀ _
    rw [Int.fract_add_one]
  · -- simplicity
    have key : ∀ v ∈ Ico a b, ∀ w ∈ Ico a b, v ≤ w → c₀ v = c₀ w → v = w := by
      intro v hv w hw hvw e
      rcases le_or_gt w (b - τ) with hw' | hw'
      · rw [heq₀ v (hvw.trans hw'), heq₀ w hw'] at e
        by_contra hne
        refine flow_ne_self hX hL hΘ h0 hd hadd (sub_ne_zero.2 (Ne.symm hne)) (γ v) ?_
        rw [hγdef]
        simp only [← hadd, sub_add_cancel]
        exact e.symm
      rcases le_or_gt v (b - τ) with hv' | hv'
      · exfalso
        rw [heq₀ v hv'] at e
        have e1 := congrArg (Θ (b - w)) e
        simp only [hγdef, hc₀def, ← hadd] at e1
        rw [show b - w + (w - b) = 0 by ring, h0] at e1
        exact hno (b - w + v) ⟨by linarith [hv.1, hw.2], by linarith⟩ (by rw [e1]; exact hσseg w)
      · have e1 := congrArg (Θ (b - w)) e
        simp only [hc₀def, ← hadd] at e1
        rw [show b - w + (w - b) = 0 by ring, h0] at e1
        have := hrig (σ v) (hσball v) (b - w + (v - b))
          ⟨by linarith [hw.2], by linarith⟩ 0 ⟨by linarith, hτ.le⟩ (by
            rw [e1, h0, hline _ (hσseg w), hline _ (hσseg v)])
        linarith
    have hTpos : 0 < T := by linarith
    have hin : ∀ s : ℝ, s ∈ Ico (0 : ℝ) 1 → a + T * s ∈ Ico a b := fun s hs =>
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    simp only [hcdef, Int.fract_eq_self.2 ⟨hs.1, hs.2⟩, Int.fract_eq_self.2 ⟨hu.1, hu.2⟩] at e
    rcases le_total s u with h | h
    · have := key _ (hin s hs) _ (hin u hu) (by nlinarith) e
      exact mul_left_cancel₀ hTpos.ne' (by linarith)
    · have := key _ (hin u hu) _ (hin s hs) (by nlinarith) e.symm
      exact mul_left_cancel₀ hTpos.ne' (by linarith)
  · obtain ⟨u, hu, k, hev, hk⟩ := hloc t
    have hcd : HasDerivAt c (T • deriv c₀ u) t := by
      have h1 : HasDerivAt (fun s => T * s + k) T t := by
        simpa using ((hasDerivAt_id t).const_mul T).add_const k
      have h2 : HasDerivAt c₀ (deriv c₀ u) (T * t + k) := by
        rw [hk]; exact (hc₀.differentiable one_ne_zero u).hasDerivAt
      exact (h2.scomp (h := fun s => T * s + k) t h1).congr_of_eventuallyEq hev
    have hct : c t = c₀ u := by rw [hev.eq_of_nhds, hk]
    rw [hcd.deriv, hct, ← hX, Complex.real_smul, mul_div_assoc]
    refine Or.inl ?_
    rw [Complex.re_ofReal_mul]
    exact mul_pos (by linarith) (hvel u hu)

/-- **No trapped orbit.** A plane field with a continuous logarithm has no forward orbit that
stays in a compact set. -/
theorem exists_time_notMem (hX : ∀ z, X z = Complex.exp (L z)) (hL : Continuous L)
    (hΘ : ContDiff ℝ 1 fun p : ℝ × ℂ => Θ p.1 p.2) (h0 : ∀ z, Θ 0 z = z)
    (hd : ∀ t z, HasDerivAt (fun s => Θ s z) (X (Θ t z)) t)
    (hadd : ∀ s t z, Θ (s + t) z = Θ s (Θ t z)) {K : Set ℂ} (hK : IsCompact K) (x : ℂ)
    (T₀ : ℝ) : ∃ t ≥ T₀, Θ t x ∉ K := by
  by_contra hcon
  push Not at hcon
  have hXc : Continuous X := by rw [funext hX]; exact Complex.continuous_exp.comp hL
  obtain ⟨p, -, hp⟩ := hK.exists_mapClusterPt (f := atTop) (u := fun n : ℕ => Θ (T₀ + n) x)
    (by rw [le_principal_iff, mem_map]; exact univ_mem' fun n => hcon _ (by simp))
  have hp0 : X p ≠ 0 := by rw [hX]; exact Complex.exp_ne_zero _
  obtain ⟨τ₁, hτ₁, δ₁, hδ₁, hrig⟩ := exists_transversal hX hL hΘ h0 hd p
  -- the field dominates small sideways velocities
  have hfd : Continuous fun q : ℝ × ℂ × ℂ =>
      ((X (Θ q.1 q.2.1) + fderiv ℝ (Θ q.1) q.2.1 q.2.2) / X (Θ q.1 q.2.1)).re := by
    have h1 : ContDiff ℝ 0 fun q : ℝ × ℂ => fderiv ℝ (Θ q.1) q.2 :=
      ContDiff.fderiv (f := fun q : ℝ × ℂ => Θ q.1) (hΘ.comp
        ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd le_rfl
    have h2 : Continuous fun q : ℝ × ℂ × ℂ => X (Θ q.1 q.2.1) :=
      hXc.comp (hΘ.continuous.comp (continuous_fst.prodMk continuous_snd.fst))
    refine Complex.continuous_re.comp (Continuous.div ?_ h2 fun q => ?_)
    · exact h2.add ((h1.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).clm_apply
        continuous_snd.snd)
    · rw [hX]; exact Complex.exp_ne_zero _
  have hev : ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 (0, p, 0),
      0 < ((X (Θ q.1 q.2.1) + fderiv ℝ (Θ q.1) q.2.1 q.2.2) / X (Θ q.1 q.2.1)).re :=
    hfd.continuousAt.eventually (Ioi_mem_nhds (by simp [h0, hp0]))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set τ : ℝ := min τ₁ (ε / 2) with hτdef
  set δ : ℝ := min δ₁ (ε / 2) with hδdef
  have hτ : 0 < τ := lt_min hτ₁ (by positivity)
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  have hrig' : ∀ z ∈ closedBall p δ, ∀ u ∈ Icc (-τ) τ, ∀ u' ∈ Icc (-τ) τ,
      ((Θ u z - p) / X p).re = ((Θ u' z - p) / X p).re → u = u' :=
    fun z hz u hu u' hu' => (hrig z (closedBall_subset_closedBall (min_le_left _ _) hz)).injOn
      ⟨by linarith [hu.1, min_le_left τ₁ (ε / 2)], by linarith [hu.2, min_le_left τ₁ (ε / 2)]⟩
      ⟨by linarith [hu'.1, min_le_left τ₁ (ε / 2)], by linarith [hu'.2, min_le_left τ₁ (ε / 2)]⟩
  have hdir : ∀ u ∈ Icc (-τ) τ, ∀ z ∈ closedBall p δ, ∀ w ∈ closedBall (0 : ℂ) δ,
      0 < ((X (Θ u z) + fderiv ℝ (Θ u) z w) / X (Θ u z)).re := by
    intro u hu z hz w hw
    refine @hball (u, z, w) ?_
    have hτε : τ ≤ ε / 2 := min_le_right _ _
    have hδε : δ ≤ ε / 2 := min_le_right _ _
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_lt ?_ (max_lt ?_ ?_)
    · rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.1, hu.2]
    · linarith [mem_closedBall.1 hz]
    · linarith [mem_closedBall.1 hw]
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_smoothTransition
  set ρ : ℝ := min δ (δ * τ / (4 * (M + 1))) with hρdef
  have hρ : 0 < ρ := lt_min hδ (by positivity)
  -- no two crossings near `p`
  have hcross : ∀ n : ℕ, ∀ a b, b - a < n * τ → τ < b - a →
      ((Θ a x - p) / X p).re = 0 → ((Θ b x - p) / X p).re = 0 →
      Θ a x ∈ closedBall p ρ → Θ b x ∈ closedBall p ρ → False := by
    intro n
    induction n with
    | zero => intro a b h1 h2 _ _ _ _; norm_num at h1; linarith
    | succ n ih =>
      intro a b h1 h2 ha hb hap hbp
      have hsub : closedBall p ρ ⊆ closedBall p δ := closedBall_subset_closedBall (min_le_left _ _)
      refine not_closing hX hL hΘ h0 hd hadd (half_pos hτ)
        (fun z hz v hv v' hv' => hrig' z hz v ⟨by linarith [hv.1], by linarith [hv.2]⟩
          v' ⟨by linarith [hv'.1], by linarith [hv'.2]⟩)
        (fun v hv => hdir v ⟨by linarith [hv.1], by linarith [hv.2]⟩)
        hM (by linarith) ha hb (hsub hap) (hsub hbp) ?_ ?_
      · have h3 : ‖Θ a x - Θ b x‖ ≤ 2 * (δ * τ / (4 * (M + 1))) := by
          rw [← dist_eq_norm]
          linarith [dist_triangle_right (Θ a x) (Θ b x) p, mem_closedBall.1 hap,
            mem_closedBall.1 hbp, min_le_right δ (δ * τ / (4 * (M + 1)))]
        calc M / (τ / 2) * ‖Θ a x - Θ b x‖ ≤ M / (τ / 2) * (2 * (δ * τ / (4 * (M + 1)))) := by
              gcongr
          _ = δ * (M / (M + 1)) := by field_simp; ring
          _ ≤ δ := mul_le_of_le_one_right hδ.le (by rw [div_le_one (by linarith)]; linarith)
      · intro u hu hseg
        have hup : Θ u x ∈ closedBall p ρ := (convex_closedBall p ρ).segment_subset hap hbp hseg
        have hu0 : ((Θ u x - p) / X p).re = 0 := re_eq_zero_of_mem_segment ha hb hseg
        have hgap : ∀ v, ((Θ v x - p) / X p).re = 0 → Θ v x ∈ closedBall p ρ → ∀ w,
            ((Θ w x - p) / X p).re = 0 → |w - v| ≤ τ → w = v := by
          intro v hv hvp w hw hwv
          have := hrig' _ (hsub hvp) (w - v) ⟨(abs_le.1 hwv).1, (abs_le.1 hwv).2⟩ 0
            ⟨by linarith, hτ.le⟩ (by rw [← hadd, h0, sub_add_cancel, hw, hv])
          linarith
        have hua : τ < u - a := by
          by_contra h
          have := hgap a ha hap u hu0 (abs_le.2 ⟨by linarith [hu.1], not_lt.1 h⟩)
          linarith [hu.1]
        have hub : τ < b - u := by
          by_contra h
          have := hgap u hu0 hup b hb (abs_le.2 ⟨by linarith [hu.2], not_lt.1 h⟩)
          linarith [hu.2]
        push_cast at h1
        exact ih a u (by linarith) hua ha hu0 hap hup
  -- two visits
  have hev' : ∀ᶠ q : ℝ × ℂ in 𝓝 (0, p), Θ q.1 q.2 ∈ closedBall p ρ :=
    hΘ.continuous.continuousAt.eventually (show ∀ᶠ y in 𝓝 (Θ 0 p), y ∈ closedBall p ρ by
      rw [h0]; exact closedBall_mem_nhds _ hρ)
  obtain ⟨ε', hε', hball'⟩ := Metric.eventually_nhds_iff.1 hev'
  set s : ℝ := min τ (ε' / 2) with hsdef
  have hs0 : 0 < s := lt_min hτ (by positivity)
  have hsτ₁ : s ≤ τ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hsign : ∀ᶠ z in 𝓝 p, ((Θ (-s) z - p) / X p).re < 0 ∧ 0 < ((Θ s z - p) / X p).re := by
    have hm := hrig p (mem_closedBall_self hδ₁.le)
    have h1 := hm (show -s ∈ Icc (-τ₁) τ₁ from ⟨by linarith, by linarith⟩)
      (show (0 : ℝ) ∈ Icc (-τ₁) τ₁ from ⟨by linarith, by linarith⟩) (by linarith)
    have h2 := hm (show (0 : ℝ) ∈ Icc (-τ₁) τ₁ from ⟨by linarith, by linarith⟩)
      (show s ∈ Icc (-τ₁) τ₁ from ⟨by linarith, hsτ₁⟩) hs0
    simp only [h0, sub_self, zero_div, Complex.zero_re] at h1 h2
    have hc : ∀ u : ℝ, Continuous fun z => ((Θ u z - p) / X p).re := fun u =>
      Complex.continuous_re.comp (((hΘ.continuous.comp (Continuous.prodMk_right u)).sub
        continuous_const).div_const _)
    exact ((hc _).continuousAt.eventually (Iio_mem_nhds h1)).and
      ((hc _).continuousAt.eventually (Ioi_mem_nhds h2))
  obtain ⟨ν, hν, hballν⟩ := Metric.eventually_nhds_iff.1 hsign
  have hvisit : ∀ N : ℝ, ∃ u ≥ N, ((Θ u x - p) / X p).re = 0 ∧ Θ u x ∈ closedBall p ρ := by
    intro N
    obtain ⟨n, hn1, hn2⟩ := (((mapClusterPt_iff_frequently.1 hp) _
      (ball_mem_nhds p (lt_min hν (half_pos hε')))).and_eventually
        (eventually_ge_atTop ⌈N + s - T₀⌉₊)).exists
    have hN : N + s - T₀ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn2)
    set z := Θ (T₀ + n) x with hz
    have hzp : dist z p < ν ∧ dist z p < ε' / 2 :=
      ⟨(mem_ball.1 hn1).trans_le (min_le_left _ _), (mem_ball.1 hn1).trans_le (min_le_right _ _)⟩
    obtain ⟨hl, hr⟩ := hballν hzp.1
    obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc (by linarith : -s ≤ s)
      (Complex.continuous_re.comp ((((contDiff_orbit hΘ z).continuous).sub
        continuous_const).div_const (X p))).continuousOn
      (show (0 : ℝ) ∈ Icc ((Θ (-s) z - p) / X p).re ((Θ s z - p) / X p).re from ⟨hl.le, hr.le⟩)
    refine ⟨v + (T₀ + n), by linarith [hv.1], ?_, ?_⟩
    · rw [hadd]; exact hv0
    · rw [hadd]
      apply @hball' (v, z)
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [hv.1, hv.2, min_le_right τ (ε' / 2)]
      · linarith [hzp.2]
  obtain ⟨a, -, ha, hap⟩ := hvisit 0
  obtain ⟨b, hba, hb, hbp⟩ := hvisit (a + 3 * τ)
  exact hcross (⌈(b - a) / τ⌉₊ + 1) a b (by
    have := Nat.le_ceil ((b - a) / τ)
    rw [div_le_iff₀ hτ] at this
    push_cast
    linarith) (by linarith) ha hb hap hbp

end StableMappingClass.DiscDiffeo
