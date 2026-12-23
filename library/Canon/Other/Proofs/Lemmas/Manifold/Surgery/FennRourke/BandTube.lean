import Canon.Other.Proofs.Lemmas.Knot.Satellite.LoopPattern
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.LinearFrame
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.SideChart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.BandArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.Exchange

/-!
# Coordinates about a component of a band slide

The annulus between a component and its parallel copy is thickened, in the chart of the band where
it reaches the band, to a layer. In the layer there are coordinates about the component in which
the copy is the circle of radius one and the band comes in radially, outside the tube of radius
two.

## Main results

* `Canon.exists_bandTube`
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff
open Canon.GaussIntegral (triple triple_def)

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma apply_fract {f : ℝ → E} (hf : Periodic f 1) (x : ℝ) : f (Int.fract x) = f x := by
  simpa using hf.sub_int_mul_eq ⌊x⌋ (x := x)

variable {γ v : ℝ → E} {ε : ℝ} {φ : E → E}

/-- The layer over the annulus: flat in the chart where the outer edge runs along the band. -/
private lemma exists_layer (hγ : ContDiff ℝ ∞ γ) (hγp : Periodic γ 1) (hv : ContDiff ℝ ∞ v)
    (hvp : Periodic v 1) (hε : 0 < ε) (hφ : IsBandChart φ)
    (hind : ∀ s ∈ Icc 0 ε, ∀ t, LinearIndependent ℝ ![deriv (fun t => γ t + s • v t) t, v t])
    (hside : ∀ x, |x| ≤ 9 / 20 → γ x + ε • v x = φ (bandSideEnd 1 (40 / 9 * x)) ∧
      ∃ c : ℝ, 0 < c ∧
        v x = c • fderiv ℝ φ (bandSideEnd 1 (40 / 9 * x)) (EuclideanSpace.single 2 1)) :
    ∃ (K : ℝ → ℂ → E) (τ : ℝ), (τ = 1 ∨ τ = -1) ∧ ContDiff ℝ ∞ (uncurry K) ∧
      (∀ x ζ, K (x + 1) ζ = K x ζ) ∧ (∀ x s : ℝ, K x s = γ x + (s * ε) • v x) ∧
      (∀ x, ∀ s ∈ Icc (0 : ℝ) 1, 0 < τ * triple (fderiv ℝ (uncurry K) (x, (s : ℂ)) (1, 0))
        (fderiv ℝ (uncurry K) (x, (s : ℂ)) (0, 1))
        (fderiv ℝ (uncurry K) (x, (s : ℂ)) (0, Complex.I))) ∧
      ∀ x b : ℝ, |x| ≤ 9 / 20 → K x ⟨1, b⟩ = φ (bandSideEnd (1 - b) (40 / 9 * x)) ∧
        ∃ c : ℝ, 0 < c ∧ fderiv ℝ (uncurry K) (x, ⟨1, b⟩) (0, 1) =
          c • fderiv ℝ φ (bandSideEnd (1 - b) (40 / 9 * x)) (EuclideanSpace.single 2 1) := by
  let p : ℝ × ℝ → E := fun y => γ y.1 + (y.2 * ε) • v y.1
  let px : ℝ × ℝ → E := fun y => deriv γ y.1 + (y.2 * ε) • deriv v y.1
  have hp : ContDiff ℝ ∞ p :=
    (hγ.comp contDiff_fst).add ((contDiff_snd.mul contDiff_const).smul (hv.comp contDiff_fst))
  have hpx : ContDiff ℝ ∞ px := ((contDiff_infty_iff_deriv.mp hγ).2.comp contDiff_fst).add
    ((contDiff_snd.mul contDiff_const).smul ((contDiff_infty_iff_deriv.mp hv).2.comp contDiff_fst))
  have hpd : ∀ x s, HasDerivAt (fun t => p (t, s)) (px (x, s)) x := fun x s =>
    (hγ.differentiable (by simp) x).hasDerivAt.add
      ((hv.differentiable (by simp) x).hasDerivAt.const_smul (s * ε))
  have hli : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ, a • px (x, s) + b • v x = 0 → a = 0 ∧ b = 0 :=
    fun x s hs a b e => LinearIndependent.pair_iff.1 (by
      have h := hind (s * ε) ⟨mul_nonneg hs.1 hε.le, mul_le_of_le_one_left hε.le hs.2⟩ x
      rwa [show deriv (fun t => γ t + (s * ε) • v t) x = px (x, s) from (hpd x s).deriv] at h)
      a b e
  have hcomp : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1,
      0 < triple (px (x, s)) (ε • v x) (frameCompletion (px (x, s)) (ε • v x)) := fun x s hs =>
    triple_frameCompletion_pos
      (fun e => one_ne_zero (hli x s hs 1 0 (by simp [e])).1)
      fun c e => hε.ne' (hli x s hs (-c) ε (by simp [e])).2
  set e₁ : E := bandSideEnd 1 0
  set e₃ : E := EuclideanSpace.single 2 1
  let Φ : ℝ × ℝ → E := fun y => invFun φ (p y)
  have hinv : ∀ q, invFun φ (φ q) = q := leftInverse_invFun hφ.injective
  let W : Set (ℝ × ℝ) := p ⁻¹' range φ
  have hW : IsOpen W := hφ.isOpen_range.preimage hp.continuous
  have hΦ : ∀ y ∈ W, ContDiffAt ℝ ∞ Φ y := fun y ⟨q, hq⟩ =>
    (hq ▸ hφ.contDiffAt_invFun q : ContDiffAt ℝ ∞ (invFun φ) (p y)).comp y hp.contDiffAt
  have hφΦ : ∀ y ∈ W, φ (Φ y) = p y := fun y hy => invFun_eq hy
  -- the side of the layer seen in the chart
  let T : ℝ × ℝ → ℝ := fun y => triple (px y) (ε • v y.1) (-(fderiv ℝ φ (Φ y) e₁))
  have hedge : ∀ x, |x| ≤ 9 / 20 → (x, (1 : ℝ)) ∈ W ∧ Φ (x, 1) = bandSideEnd 1 (40 / 9 * x) :=
    fun x hx => by
      have e : p (x, 1) = φ (bandSideEnd 1 (40 / 9 * x)) := by simpa [p] using (hside x hx).1
      exact ⟨⟨_, e.symm⟩, by simp only [Φ, e, hinv]⟩
  have hTne : ∀ x, |x| ≤ 9 / 20 → T (x, 1) ≠ 0 := by
    intro x hx
    obtain ⟨c, hc, hcv⟩ := (hside x hx).2
    obtain ⟨hxW, hΦx⟩ := hedge x hx
    set D := fderiv ℝ φ (Φ (x, 1))
    have hd : px (x, 1) = D (fderiv ℝ Φ (x, 1) (1, 0)) := by
      have h1 := (hφ.smooth.differentiable (by simp) _).hasFDerivAt.comp (x, (1 : ℝ))
        ((hΦ _ hxW).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt p (D.comp (fderiv ℝ Φ (x, 1))) (x, 1) :=
        h1.congr_of_eventuallyEq ((hW.eventually_mem hxW).mono fun y hy => (hφΦ y hy).symm)
      have h3 : HasDerivAt (fun t => p (t, 1)) (D (fderiv ℝ Φ (x, 1) (1, 0))) x :=
        h2.comp_hasDerivAt (f := fun t : ℝ => (t, (1 : ℝ))) x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x (1 : ℝ)))
      exact (hpd x 1).unique h3
    have hu : fderiv ℝ Φ (x, 1) (1, 0) 1 ≠ 0 := fun h0 => by
      have h2 : HasDerivAt (fun t => Φ (t, 1)) (fderiv ℝ Φ (x, 1) (1, 0)) x :=
        ((hΦ _ hxW).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          (f := fun t : ℝ => (t, (1 : ℝ))) x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x (1 : ℝ)))
      have h1 : HasDerivAt (fun t => Φ (t, 1) 1) (fderiv ℝ Φ (x, 1) (1, 0) 1) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt x h2
      have hI : UniqueDiffWithinAt ℝ (Icc (-(9 / 20)) (9 / 20 : ℝ)) x :=
        uniqueDiffOn_Icc (by norm_num) x (abs_le.1 hx)
      have h2 : HasDerivWithinAt (fun t => Φ (t, 1) 1) (40 / 9 * 1) (Icc (-(9 / 20)) (9 / 20)) x :=
        ((hasDerivAt_id x).const_mul (40 / 9 : ℝ)).hasDerivWithinAt.congr_of_mem
          (fun t ht => by rw [(hedge t (abs_le.2 ht)).2]; simp [bandSideEnd]) (abs_le.1 hx)
      have := hI.eq_deriv _ h1.hasDerivWithinAt h2
      rw [h0] at this
      norm_num at this
    intro h
    rw [← hΦx] at hcv
    have e : T (x, 1) = triple (D (fderiv ℝ Φ (x, 1) (1, 0))) (D ((ε * c) • e₃)) (D (-e₁)) := by
      simp only [T, hd, hcv, map_smul, map_neg, smul_smul]
      rfl
    rw [e, triple_map] at h
    have hdet : D.det ≠ 0 := fun h0 => by
      have := LinearMap.bot_lt_ker_of_det_eq_zero h0
      rw [LinearMap.ker_eq_bot.2 (hφ.deriv_injective _)] at this
      exact lt_irrefl _ this
    have := (mul_eq_zero.1 h).resolve_left hdet
    simp [triple_def, e₁, e₃, bandSideEnd, hu, hε.ne', hc.ne'] at this
  have hTc : ∀ y ∈ W, ContinuousAt T y := fun y hy => by
    have h1 : ContinuousAt (fun y => fderiv ℝ φ (Φ y) e₁) y :=
      ((hφ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt.comp
        (hΦ y hy).continuousAt
    simp only [T, triple_def]
    have := hpx.continuous
    have := hv.continuous
    fun_prop
  obtain ⟨τ, hτ, hτT⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ x, |x| ≤ 9 / 20 → 0 < τ * T (x, 1) := by
    have hc : ContinuousOn (fun x => T (x, 1)) (Icc (-(9 / 20)) (9 / 20)) := fun x hx =>
      ((hTc _ (hedge x (abs_le.2 hx)).1).comp (f := fun x : ℝ => (x, (1 : ℝ)))
        (by fun_prop)).continuousWithinAt
    have hsign : ∀ x, |x| ≤ 9 / 20 → 0 < T (0, 1) * T (x, 1) := fun x hx => by
      by_contra hle
      obtain ⟨r, hr, e⟩ : (0 : ℝ) ∈ (fun x => T (x, 1)) '' uIcc 0 x := by
        refine intermediate_value_uIcc (hc.mono (uIcc_subset_Icc (by norm_num) (abs_le.1 hx))) ?_
        rw [mem_uIcc]
        rcases le_total (T (0, 1)) 0 with h | h
        · exact Or.inl ⟨h, le_of_not_gt fun h' => hle (mul_pos_of_neg_of_neg
            (h.lt_of_ne (hTne 0 (by norm_num))) h')⟩
        · exact Or.inr ⟨le_of_not_gt fun h' => hle (mul_pos
            (h.lt_of_ne' (hTne 0 (by norm_num))) h'), h⟩
      exact hTne r (abs_le.2 (uIcc_subset_Icc (by norm_num) (abs_le.1 hx) hr)) e
    rcases (hTne 0 (by norm_num)).lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, fun x hx => by nlinarith [hsign x hx]⟩
    · exact ⟨1, Or.inl rfl, fun x hx => by nlinarith [hsign x hx]⟩
  -- the box in which the layer is flat
  have hbox : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ x ∈ Icc (-(9 / 20)) (9 / 20 : ℝ),
      (x + z.1, 1 + z.2) ∈ W ∧ 0 < τ * T (x + z.1, 1 + z.2) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
    have hx' := abs_le.2 hx
    have hm : Tendsto (fun w : (ℝ × ℝ) × ℝ => (w.2 + w.1.1, 1 + w.1.2)) (𝓝 (0, x))
        (𝓝 (x, 1)) := (by fun_prop : Continuous fun w : (ℝ × ℝ) × ℝ =>
          (w.2 + w.1.1, 1 + w.1.2)).tendsto' _ _ (by simp)
    filter_upwards [hm.eventually (hW.eventually_mem (hedge x hx').1),
      hm.eventually (((hTc _ (hedge x hx').1).const_mul τ).eventually (lt_mem_nhds (hτT x hx')))]
      with w h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨r, hr, hrbox⟩ := Metric.eventually_nhds_iff.1 hbox
  set δ := min (r / 2) (1 / 25)
  have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδ' : δ ≤ 1 / 25 := min_le_right _ _
  set c₀ := Real.cos (2 * Real.pi * (9 / 20 + δ))
  set c₁ := Real.cos (2 * Real.pi * (9 / 20))
  have hcos : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 / 2 →
      Real.cos (2 * Real.pi * b) < Real.cos (2 * Real.pi * a) := fun ha hab hb =>
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  have hc01 : c₀ < c₁ := hcos (by norm_num) (by linarith) (by linarith)
  have hpper : ∀ (y : ℝ × ℝ) (m : ℤ), p (y.1 + m, y.2) = p y ∧ px (y.1 + m, y.2) = px y ∧
      v (y.1 + m) = v y.1 := fun y m => by
    have h : ∀ {f : ℝ → E}, Periodic f 1 → f (y.1 + m) = f y.1 := fun hf => by
      simpa using hf.int_mul m y.1
    have hd : ∀ {f : ℝ → E}, Periodic f 1 → Periodic (deriv f) 1 := fun {f} hf t => by
      rw [← deriv_comp_add_const]; exact congrArg (deriv · t) (funext hf)
    simp only [p, px, h hγp, h hvp, h (hd hγp), h (hd hvp), and_self]
  have hB : ∀ x s, c₀ ≤ Real.cos (2 * Real.pi * x) → |s - 1| ≤ δ →
      (x, s) ∈ W ∧ 0 < τ * T (x, s) := fun x s hx hs => by
    set x' := x - round x
    have hx' : |x'| ≤ 9 / 20 + δ := le_of_not_gt fun h => by
      have := hcos (by linarith) h (abs_sub_round x)
      rw [show Real.cos (2 * Real.pi * |x'|) = Real.cos (2 * Real.pi * x) by
        rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← abs_mul, Real.cos_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), show 2 * Real.pi * x' =
            2 * Real.pi * x - (round x : ℤ) * (2 * Real.pi) by simp only [x']; ring,
          Real.cos_sub_int_mul_two_pi]] at this
      linarith
    set x'' := max (-(9 / 20)) (min (9 / 20) x')
    have hx'' : |x' - x''| ≤ δ := by
      have := abs_le.1 hx'
      rw [abs_le]
      simp only [x'']
      rcases max_cases (-(9 / 20)) (min (9 / 20) x') with h | h <;>
        rcases min_cases (9 / 20 : ℝ) x' with h' | h' <;> constructor <;> linarith [h.1, h'.1]
    have hr' : dist ((x' - x'', s - 1) : ℝ × ℝ) 0 < r := by
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (max_le hx'' hs).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
    obtain ⟨h1, h2⟩ := hrbox hr' x'' ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    rw [add_sub_cancel, add_sub_cancel] at h1 h2
    obtain ⟨e1, e2, e3⟩ := hpper (x', s) (round x)
    rw [show x' + round x = x by simp [x']] at e1 e2 e3
    refine ⟨show p (x, s) ∈ range φ from e1 ▸ h1, ?_⟩
    simpa only [T, Φ, e1, e2, e3] using h2
  -- the cut-off
  let μ : ℝ × ℝ → ℝ := fun y =>
    Real.smoothTransition ((Real.cos (2 * Real.pi * y.1) - c₀) / (c₁ - c₀)) *
      Real.smoothTransition (2 * (δ ^ 2 - (y.2 - 1) ^ 2) / δ ^ 2)
  have hμ : ContDiff ℝ ∞ μ :=
    (Real.smoothTransition.contDiff.comp (((Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_fst)).sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
        (contDiff_const.sub ((contDiff_snd.sub contDiff_const).pow 2))).div_const _))
  let B : Set (ℝ × ℝ) := {y | c₀ ≤ Real.cos (2 * Real.pi * y.1)} ∩ {y | |y.2 - 1| ≤ δ}
  have hBc : IsClosed B := (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)
  have hμ0 : ∀ y, y ∉ B → μ y = 0 := fun y hy => by
    rcases not_and_or.1 hy with h | h <;> simp only [mem_ofPred_eq, not_le] at h
    · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))) _
    · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs (y.2 - 1)]) (sq_nonneg _)))
  have hμ1 : ∀ x, |x| ≤ 9 / 20 → ∀ᶠ s in 𝓝 (1 : ℝ), μ (x, s) = 1 := fun x hx => by
    have h1 : 1 ≤ (Real.cos (2 * Real.pi * x) - c₀) / (c₁ - c₀) := by
      rw [le_div_iff₀ (by linarith), one_mul, sub_le_sub_iff_right, ← Real.cos_abs (_ * x),
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      rcases hx.eq_or_lt with h | h
      · rw [h]
      · exact (hcos (abs_nonneg x) h (by norm_num)).le
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (half_pos hδ)] with s hs
    rw [mem_ball, Real.dist_eq] at hs
    have h2 : 1 ≤ 2 * (δ ^ 2 - (s - 1) ^ 2) / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_abs (s - 1), abs_nonneg (s - 1)]
    simp only [μ, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2,
      mul_one]
  let n : ℝ × ℝ → E := fun y => τ • frameCompletion (px y) (ε • v y.1)
  let K : ℝ → ℂ → E := fun x ζ => p (x, ζ.re) +
    ((1 - μ (x, ζ.re)) • ζ.im • n (x, ζ.re) +
      μ (x, ζ.re) • (φ (Φ (x, ζ.re) - ζ.im • e₁) - p (x, ζ.re)))
  have hKs : ContDiff ℝ ∞ (uncurry K) := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    have hπ : ContDiff ℝ ∞ fun y : ℝ × ℂ => (y.1, y.2.re) :=
      contDiff_fst.prodMk (Complex.reCLM.contDiff.comp contDiff_snd)
    have him : ContDiff ℝ ∞ fun y : ℝ × ℂ => y.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    refine (hp.comp hπ).contDiffAt.add ((((contDiff_const.sub (hμ.comp hπ))).smul
      (him.smul (((contDiff_frameCompletion hpx ((hv.comp contDiff_fst).const_smul ε)).const_smul
        τ).comp hπ))).contDiffAt.add ?_)
    by_cases hy : (y.1, y.2.re) ∈ W
    · have hA : ContDiffAt ℝ ∞ (fun z : ℝ × ℂ => Φ (z.1, z.2.re) - z.2.im • e₁) y :=
        ((hΦ _ hy).comp y (f := fun z : ℝ × ℂ => (z.1, z.2.re)) hπ.contDiffAt).sub
          (him.smul contDiff_const).contDiffAt
      exact (hμ.comp hπ).contDiffAt.smul
        ((hφ.smooth.contDiffAt.comp y hA).sub (hp.comp hπ).contDiffAt)
    · refine contDiffAt_const (c := (0 : E)).congr_of_eventuallyEq ?_
      have hn : (y.1, y.2.re) ∉ B := fun h => hy (hB _ _ h.1 h.2).1
      filter_upwards [hπ.continuous.continuousAt.eventually
        (hBc.isOpen_compl.eventually_mem hn)] with z hz
      simp [hμ0 _ hz]
  have hreal : ∀ x s : ℝ, K x s = γ x + (s * ε) • v x := fun x s => by
    by_cases h : (x, s) ∈ B
    · have := hφΦ _ (hB x s h.1 h.2).1
      simp only [p] at this
      simp [K, this, p]
    · simp [K, hμ0 _ h, p]
  refine ⟨K, τ, hτ, hKs, fun x ζ => ?_, hreal, fun x s hs => ?_, fun x b hx => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := hpper (x, ζ.re) 1
    simp only [Int.cast_one] at e1 e2 e3
    simp only [K, Φ, n, μ, e1, e2, e3, mul_add, mul_one, Real.cos_add_two_pi]
  · have hdiff := (hKs.differentiable (by simp) (x, (s : ℂ))).hasFDerivAt
    have h10 : fderiv ℝ (uncurry K) (x, (s : ℂ)) (1, 0) = px (x, s) := by
      have h := hdiff.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x (s : ℂ)))
      rw [show uncurry K ∘ (fun t => (id t, (s : ℂ))) = fun t => p (t, s) from
        funext fun t => hreal t s] at h
      exact h.unique (hpd x s)
    have h01 : fderiv ℝ (uncurry K) (x, (s : ℂ)) (0, 1) = ε • v x := by
      have h := hdiff.comp_hasDerivAt s
        ((hasDerivAt_const s x).prodMk Complex.ofRealCLM.hasDerivAt)
      rw [show uncurry K ∘ (fun t : ℝ => (x, (Complex.ofRealCLM t : ℂ))) =
        fun t => γ x + (t * ε) • v x from funext fun t => hreal x t] at h
      refine (Eq.trans (by simp) ((h.unique ?_)))
      simpa using (((hasDerivAt_id s).mul_const ε).smul_const (v x)).const_add (γ x)
    have h0I : fderiv ℝ (uncurry K) (x, (s : ℂ)) (0, Complex.I) =
        (1 - μ (x, s)) • n (x, s) + μ (x, s) • -(fderiv ℝ φ (Φ (x, s)) e₁) := by
      have hline : HasDerivAt (fun b : ℝ => (x, (s : ℂ) + b • Complex.I)) (0, Complex.I) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) x).prodMk
          (((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add (s : ℂ))
      have h := (by simpa using hdiff : HasFDerivAt (uncurry K)
        (fderiv ℝ (uncurry K) (x, (s : ℂ))) (x, (s : ℂ) + (0 : ℝ) • Complex.I)).comp_hasDerivAt
          (0 : ℝ) hline
      refine h.unique ?_
      have e : uncurry K ∘ (fun b : ℝ => (x, (s : ℂ) + b • Complex.I)) = fun b => p (x, s) +
          ((1 - μ (x, s)) • b • n (x, s) + μ (x, s) • (φ (Φ (x, s) - b • e₁) - p (x, s))) :=
        funext fun b => by simp [K]
      rw [e]
      have h1 : HasDerivAt (fun b : ℝ => φ (Φ (x, s) - b • e₁))
          (-(fderiv ℝ φ (Φ (x, s)) e₁)) 0 := by
        have hl : HasDerivAt (fun b : ℝ => Φ (x, s) - b • e₁) (-e₁) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_sub (Φ (x, s))
        have := ((hφ.smooth.differentiable (by simp)) (Φ (x, s) - (0 : ℝ) • e₁)).hasFDerivAt
          |>.comp_hasDerivAt (0 : ℝ) hl
        exact this.congr_deriv (by simp)
      simpa using ((((hasDerivAt_id (0 : ℝ)).smul_const (n (x, s))).const_smul (1 - μ (x, s))).add
        ((h1.sub_const (p (x, s))).const_smul (μ (x, s)))).const_add (p (x, s))
    have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
    have hμI : μ (x, s) ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _), mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
    have hn : τ * triple (px (x, s)) (ε • v x) (n (x, s)) =
        triple (px (x, s)) (ε • v x) (frameCompletion (px (x, s)) (ε • v x)) := by
      rw [show τ * triple (px (x, s)) (ε • v x) (n (x, s)) = τ * τ *
        triple (px (x, s)) (ε • v x) (frameCompletion (px (x, s)) (ε • v x)) by
          simp [n, triple_def]; ring, hττ, one_mul]
    rw [h10, h01, h0I, triple_add_smul, mul_add, mul_left_comm, hn, mul_left_comm τ (μ (x, s))]
    by_cases h : (x, s) ∈ B
    · rcases hμI.2.eq_or_lt with h1 | h1
      · simpa [h1, T] using (hB x s h.1 h.2).2
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) (hcomp x s hs))
          (mul_nonneg hμI.1 (hB x s h.1 h.2).2.le)
    · simpa [hμ0 _ h] using hcomp x s hs
  · obtain ⟨hxW, hΦx⟩ := hedge x hx
    have hq : ∀ b : ℝ, Φ (x, 1) - b • e₁ = bandSideEnd (1 - b) (40 / 9 * x) := fun b => by
      rw [hΦx]; ext i; fin_cases i <;> simp [e₁, bandSideEnd]
    refine ⟨by simp [K, (hμ1 x hx).self_of_nhds, hq], ?_⟩
    obtain ⟨c, hc, hcv⟩ := (hside x hx).2
    have hl : HasDerivAt (fun s : ℝ => (x, s)) (0, 1) 1 :=
      (hasDerivAt_const 1 x).prodMk (hasDerivAt_id 1)
    have hΦs := ((hΦ _ hxW).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 1 hl
    have hWs : ∀ᶠ s in 𝓝 (1 : ℝ), (x, s) ∈ W :=
      hl.continuousAt.eventually (hW.eventually_mem hxW)
    -- the vertical is constant along the edge
    have hu : fderiv ℝ Φ (x, 1) (0, 1) = (ε * c) • e₃ := by
      have h1 := (hφ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 1 hΦs
      have h2 : HasDerivAt (fun s => γ x + (s * ε) • v x) (ε • v x) 1 := by
        simpa using (((hasDerivAt_id (1 : ℝ)).mul_const ε).smul_const (v x)).const_add (γ x)
      refine hφ.deriv_injective (Φ (x, 1)) ?_
      rw [map_smul]
      exact ((h1.congr_of_eventuallyEq (hWs.mono fun s hs => (hφΦ _ hs).symm)).unique h2).trans
        (by rw [hcv, hΦx, smul_smul])
    refine ⟨ε * c, mul_pos hε hc, ?_⟩
    have hline : HasDerivAt (fun s : ℝ => (x, (⟨s, b⟩ : ℂ))) (0, 1) 1 := by
      have := (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).add_const ((b : ℂ) * Complex.I)
      exact (hasDerivAt_const (1 : ℝ) x).prodMk (this.congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp [Complex.mk_eq_add_mul_I]) |>.congr_deriv (by simp))
    have h1 := (hKs.differentiable (by simp) (x, (⟨1, b⟩ : ℂ))).hasFDerivAt.comp_hasDerivAt 1 hline
    have h2 := (hφ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 1
      (hΦs.sub_const (b • e₁))
    rw [h1.unique (h2.congr_of_eventuallyEq (((hμ1 x hx).and hWs).mono fun s hs => by
      simp [K, hs.1])), hu, map_smul]
    simp only [comp_apply, hq]

/-- Inside a thin layer the annulus is embedded, misses a closed set that the annulus misses, and
reaches the band only along the inward lines of its side. -/
private lemma exists_thin (hφ : IsBandChart φ) {K : ℝ → ℂ → E}
    (hK : ContDiff ℝ ∞ (uncurry K)) (hKp : ∀ x ζ, K (x + 1) ζ = K x ζ)
    (hne : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (uncurry K) (x, (s : ℂ))))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t u, K t s = K u r →
      s = r ∧ ∃ m : ℤ, u = t + m)
    (hband : ∀ x, |x| ≤ 9 / 20 → ∀ b, K x ⟨1, b⟩ = φ (bandSideEnd (1 - b) (40 / 9 * x)))
    (hoff : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t, K t s ∉ φ '' bandSquare)
    (hedge : ∀ t, ∀ q ∈ bandSquare, φ q = K t (1 : ℝ) → q 0 = 1)
    {S : Set E} (hS : IsClosed S) (hSmiss : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, K t s ∉ S) :
    ∃ η : ℝ, 0 < η ∧
      IsEmbeddedNear K {p | p.2.re ∈ Icc (-η) (1 + η) ∧ |p.2.im| ≤ η} ∧
      ∀ x ζ, ζ.re ∈ Icc (-η) (1 + η) → |ζ.im| ≤ η → K x ζ ∉ S ∧
        ∀ q ∈ bandSquare, φ q = K x ζ → ζ = ⟨1, 1 - q 0⟩ := by
  have hKm : ∀ (x : ℝ) (m : ℤ) ζ, K (x + m) ζ = K x ζ := fun x m ζ => by
    simpa using Periodic.int_mul (f := fun x => K x ζ) (fun x => hKp x ζ) m x
  have hloc : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 (x, (s : ℂ)), InjOn (uncurry K) U :=
    fun x s hs => by
      obtain ⟨G, -, hG⟩ := exists_contDiffAt_leftInverse hK.contDiffAt (hne x s hs)
      exact ⟨_, hG, fun p hp q hq e => hp.symm.trans ((congrArg G e).trans hq)⟩
  have hdet : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ᶠ y in 𝓝 (x, (s : ℂ)), Injective (fderiv ℝ (uncurry K) y) := fun x s hs =>
    (hK.continuous_fderiv (by simp)).continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds (hne x s hs))
  have hnear : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ y : ℝ × ℂ in 𝓝 (x, (s : ℂ)),
      uncurry K y ∉ S ∧ ∀ q ∈ bandSquare, φ q = uncurry K y → y.2 = ⟨1, 1 - q 0⟩ := by
    intro x s hs
    have hc := hK.continuous.continuousAt (x := (x, (s : ℂ)))
    refine (hc.eventually (hS.isOpen_compl.eventually_mem (hSmiss s hs x))).and ?_
    by_cases hb : K x s ∈ φ '' bandSquare
    swap
    · filter_upwards [hc.eventually (hφ.isClosed_image.isOpen_compl.eventually_mem hb)] with y hy
      exact fun q hq e => absurd (mem_image_of_mem φ hq) (e ▸ hy)
    obtain ⟨q₀, hq₀, e₀⟩ := hb
    obtain rfl : s = 1 := hs.2.eq_or_lt.resolve_right fun h => hoff s ⟨hs.1, h⟩ x ⟨q₀, hq₀, e₀⟩
    have h0 : q₀ 0 = 1 := hedge x q₀ hq₀ e₀
    have hline : ∀ q ∈ bandSquare, K (9 / 40 * q 1) ⟨1, 1 - q 0⟩ = φ q := fun q hq => by
      have hq1 : |q 1| ≤ 2 := hq.1 1
      rw [hband _ (by rw [abs_mul]; norm_num; linarith)]
      congr 1
      ext i
      fin_cases i <;> simp [bandSideEnd, show q 2 = 0 from hq.2]
      ring
    obtain ⟨m, hm⟩ : ∃ m : ℤ, x = 9 / 40 * q₀ 1 + m := by
      refine (hinj 1 hs 1 hs _ x ?_).2
      rw [← e₀, ← hline q₀ hq₀, h0]
      simp [Complex.mk_eq_add_mul_I]
    obtain ⟨U, hU, hUi⟩ := hloc x 1 hs
    let Q : ℝ × ℂ → ℝ × ℂ := fun y =>
      (9 / 40 * invFun φ (uncurry K y) 1 + m, ⟨1, 1 - invFun φ (uncurry K y) 0⟩)
    have hQ : Tendsto Q (𝓝 (x, ((1 : ℝ) : ℂ))) (𝓝 (x, ((1 : ℝ) : ℂ))) := by
      have hi : ContinuousAt (fun y => invFun φ (uncurry K y)) (x, ((1 : ℝ) : ℂ)) := by
        refine ContinuousAt.comp (g := invFun φ) (f := uncurry K) ?_ hc
        rw [show uncurry K (x, ((1 : ℝ) : ℂ)) = φ q₀ from e₀.symm]
        exact hφ.continuous_invFun q₀
      have hF : Continuous fun q : E =>
          ((9 / 40 * q 1 + m, (1 : ℂ) + ((1 - q 0 : ℝ) : ℂ) * Complex.I) : ℝ × ℂ) := by fun_prop
      have h := (hF.continuousAt.comp hi).tendsto
      simp only [comp_def, show uncurry K (x, ((1 : ℝ) : ℂ)) = φ q₀ from e₀.symm,
        leftInverse_invFun hφ.injective q₀, h0, ← hm] at h
      refine (h.congr fun y => ?_).trans_eq ?_ <;>
        simp [Q, Complex.ext_iff]
    filter_upwards [eventually_mem_set.2 hU, hQ.eventually hU] with y hy hQy q hq e
    have hqy : invFun φ (uncurry K y) = q := by rw [← e, leftInverse_invFun hφ.injective q]
    have heq : uncurry K (Q y) = uncurry K y := by
      simp only [Q, hqy]
      show K (9 / 40 * q 1 + m) _ = _
      rw [hKm, hline q hq, e]
    rw [← hUi hQy hy heq]
    simp [Q, hqy]
  have key : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ),
      ∀ y ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
        (K y.1.1 (y.1.2 + z.1) = K y.2.1 (y.2.2 + z.2) →
          ∃ k : ℤ, y.2.1 = y.1.1 + k ∧ (y.2.2 : ℂ) + z.2 = y.1.2 + z.1) ∧
        Injective (fderiv ℝ (uncurry K) (y.1.1, y.1.2 + z.1)) ∧
        (uncurry K (y.1.1, y.1.2 + z.1) ∉ S ∧ ∀ q ∈ bandSquare,
          φ q = uncurry K (y.1.1, y.1.2 + z.1) → (y.1.2 : ℂ) + z.1 = ⟨1, 1 - q 0⟩) := by
    refine ((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually ?_
    rintro ⟨⟨x, s⟩, ⟨x', s'⟩⟩ ⟨⟨-, hs⟩, -, hs'⟩
    have ha : Tendsto (fun w : (ℂ × ℂ) × (ℝ × ℝ) × ℝ × ℝ => (w.2.1.1, (w.2.1.2 : ℂ) + w.1.1))
        (𝓝 ((0 : ℂ × ℂ), (x, s), x', s')) (𝓝 (x, (s : ℂ))) :=
      (by fun_prop : Continuous fun w : (ℂ × ℂ) × (ℝ × ℝ) × ℝ × ℝ =>
        (w.2.1.1, (w.2.1.2 : ℂ) + w.1.1)).tendsto' _ _ (by simp)
    have hb : Tendsto (fun w : (ℂ × ℂ) × (ℝ × ℝ) × ℝ × ℝ => (w.2.2.1, (w.2.2.2 : ℂ) + w.1.2))
        (𝓝 ((0 : ℂ × ℂ), (x, s), x', s')) (𝓝 (x', (s' : ℂ))) :=
      (by fun_prop : Continuous fun w : (ℂ × ℂ) × (ℝ × ℝ) × ℝ × ℝ =>
        (w.2.2.1, (w.2.2.2 : ℂ) + w.1.2)).tendsto' _ _ (by simp)
    refine Eventually.and ?_ ((ha.eventually (hdet x s hs)).and (ha.eventually (hnear x s hs)))
    by_cases he : K x s = K x' s'
    · obtain ⟨rfl, m, rfl⟩ := hinj s hs s' hs' x x' he
      obtain ⟨U, hU, hUi⟩ := hloc x s hs
      have hb' : Tendsto (fun w : (ℂ × ℂ) × (ℝ × ℝ) × ℝ × ℝ =>
          (w.2.2.1 - m, (w.2.2.2 : ℂ) + w.1.2))
          (𝓝 ((0 : ℂ × ℂ), (x, s), x + m, s)) (𝓝 (x, (s : ℂ))) :=
        (by fun_prop : Continuous fun w : (ℂ × ℂ) × (ℝ × ℝ) × ℝ × ℝ =>
          (w.2.2.1 - m, (w.2.2.2 : ℂ) + w.1.2)).tendsto' _ _ (by simp)
      filter_upwards [ha.eventually hU, hb'.eventually hU]
      rintro ⟨⟨z, z'⟩, ⟨a, r⟩, ⟨a', r'⟩⟩ h₁ h₂ heq
      have hper : K (a' - m) ((r' : ℂ) + z') = K a' ((r' : ℂ) + z') := by
        rw [← hKm (a' - m) m, sub_add_cancel]
      have h := Prod.ext_iff.1 (hUi h₁ h₂ (heq.trans hper.symm))
      exact ⟨m, by simp only at h ⊢; linarith [h.1], h.2.symm⟩
    · filter_upwards [(hK.continuous.continuousAt.tendsto.comp ha).prodMk_nhds
        (hK.continuous.continuousAt.tendsto.comp hb) |>.eventually
          (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds he)] with w hw heq
      exact absurd heq hw
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 key
  set η := r / 3
  have hη : 0 < η := by positivity
  let cl : ℂ → ℝ := fun ζ => max 0 (min 1 ζ.re)
  have hclm : ∀ ζ, cl ζ ∈ Icc (0 : ℝ) 1 := fun ζ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hz : ∀ ζ : ℂ, ζ.re ∈ Icc (-η) (1 + η) → |ζ.im| ≤ η → ‖ζ - (cl ζ : ℂ)‖ < r := by
    intro ζ h1 h2
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have : |ζ.re - cl ζ| ≤ η := by
      rw [abs_le]
      simp only [cl]
      rcases max_cases 0 (min 1 ζ.re) with h | h <;> rcases min_cases 1 ζ.re with h' | h' <;>
        constructor <;> linarith [h.1, h'.1, h1.1, h1.2]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    linarith [show η + η < r by simp only [η]; linarith]
  have hI : ∀ x : ℝ, Int.fract x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hfr : ∀ x ζ, K (Int.fract x) ζ = K x ζ := fun x ζ =>
    apply_fract (f := fun x => K x ζ) (fun x => hKp x ζ) x
  have hget : ∀ {x ζ x' ζ'}, (ζ.re ∈ Icc (-η) (1 + η) ∧ |ζ.im| ≤ η) →
      (ζ'.re ∈ Icc (-η) (1 + η) ∧ |ζ'.im| ≤ η) →
      (K x ζ = K x' ζ' → ∃ k : ℤ, Int.fract x' = Int.fract x + k ∧ ζ' = ζ) ∧
        Injective (fderiv ℝ (uncurry K) (Int.fract x, ζ)) ∧
        (K x ζ ∉ S ∧ ∀ q ∈ bandSquare, φ q = K x ζ → ζ = ⟨1, 1 - q 0⟩) := by
    intro x ζ x' ζ' h h'
    have := hball (y := (ζ - (cl ζ : ℂ), ζ' - (cl ζ' : ℂ))) (by
      rw [dist_zero_right, Prod.norm_def]; exact max_lt (hz ζ h.1 h.2) (hz ζ' h'.1 h'.2))
      ((Int.fract x, cl ζ), (Int.fract x', cl ζ')) ⟨⟨hI x, hclm ζ⟩, hI x', hclm ζ'⟩
    simpa [uncurry, hfr] using this
  refine ⟨η, hη, ⟨fun p hp p' hp' e => ?_, fun p hp => ?_⟩,
    fun x ζ h1 h2 => (hget (x' := x) ⟨h1, h2⟩ ⟨h1, h2⟩).2.2⟩
  · obtain ⟨k, hk, he⟩ := (hget hp hp').1 e
    refine ⟨k + ⌊p'.1⌋ - ⌊p.1⌋, Prod.ext ?_ (by simpa using he)⟩
    simp only [Int.fract] at hk
    push_cast
    simp only [Prod.fst_add]
    linarith
  · have h := (hget (x := p.1) (x' := p.1) hp hp).2.1
    have e : uncurry K = fun y => uncurry K (y + (((-⌊p.1⌋ : ℤ) : ℝ), (0 : ℂ))) :=
      funext fun y => by simp only [uncurry, Prod.fst_add, Prod.snd_add, add_zero, hKm]
    rw [e, fderiv_comp_add_right]
    simpa [Int.fract, sub_eq_add_neg, Prod.add_def] using h

/-- The radial part of the map of the disc onto the layer. -/
private def tubeRe (d r : ℝ) : ℝ :=
  Real.smoothTransition (3 * r) + d * r * (1 - Real.smoothTransition (3 * r))

/-- The map of the disc onto a thin strip about the unit interval: the point one goes to one and
the real ray beyond `1/3` goes up vertically from there. -/
private def tubePlane (d τ : ℝ) (w : ℂ) : ℂ :=
  ⟨tubeRe d w.re - d * τ * w.im,
    d * (w.re - 1 + Real.smoothTransition (1 - 2 * (tubeRe d w.re - d * τ * w.im)))⟩

private lemma contDiff_complexMk {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => (⟨f x, g x⟩ : ℂ) := by
  simpa [Complex.mk_eq_add_mul_I] using (Complex.ofRealCLM.contDiff.comp hf).add
    ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)

private lemma contDiff_tubePlane (d τ : ℝ) : ContDiff ℝ ∞ (tubePlane d τ) := by
  have hre : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
  have hst : ContDiff ℝ ∞ fun w : ℂ => Real.smoothTransition (3 * w.re) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hre)
  have hA : ContDiff ℝ ∞ fun w : ℂ => tubeRe d w.re - d * τ * w.im :=
    (hst.add ((contDiff_const.mul hre).mul (contDiff_const.sub hst))).sub (contDiff_const.mul him)
  exact contDiff_complexMk hA (contDiff_const.mul ((hre.sub contDiff_const).add
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hA)))))

private lemma exists_leftInverse_tubePlane {d τ : ℝ} (hd : d ≠ 0) (hτ : τ ≠ 0) :
    ∃ L : ℂ → ℂ, ContDiff ℝ ∞ L ∧ LeftInverse L (tubePlane d τ) := by
  refine ⟨fun ζ => ⟨ζ.im / d + 1 - Real.smoothTransition (1 - 2 * ζ.re),
    (tubeRe d (ζ.im / d + 1 - Real.smoothTransition (1 - 2 * ζ.re)) - ζ.re) / (d * τ)⟩, ?_,
    fun w => ?_⟩
  · have hr : ContDiff ℝ ∞ fun ζ : ℂ =>
        ζ.im / d + 1 - Real.smoothTransition (1 - 2 * ζ.re) :=
      ((Complex.imCLM.contDiff.div_const d).add contDiff_const).sub
        (Real.smoothTransition.contDiff.comp
          (contDiff_const.sub (contDiff_const.mul Complex.reCLM.contDiff)))
    have hst := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)).comp
      ((contDiff_const (c := (3 : ℝ))).mul hr)
    exact contDiff_complexMk hr (((hst.add ((contDiff_const.mul hr).mul
      (contDiff_const.sub hst))).sub Complex.reCLM.contDiff).div_const _)
  · have h1 : d * (w.re - 1 + Real.smoothTransition (1 - 2 * (tubeRe d w.re - d * τ * w.im))) / d +
        1 - Real.smoothTransition (1 - 2 * (tubeRe d w.re - d * τ * w.im)) = w.re := by
      field_simp; ring
    refine Complex.ext h1 ?_
    simp only [tubePlane, h1]
    field_simp
    ring

private lemma tubeRe_of_le {d r : ℝ} (hr : 1 / 3 ≤ r) : tubeRe d r = 1 := by
  simp [tubeRe, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 3 * r)]

private lemma tubePlane_ofReal {d τ r : ℝ} (hr : 1 / 3 ≤ r) :
    tubePlane d τ r = ⟨1, d * (r - 1)⟩ := by
  simp [tubePlane, tubeRe_of_le hr,
    Real.smoothTransition.zero_of_nonpos (by norm_num : (1 : ℝ) - 2 ≤ 0)]

private lemma tubePlane_mem {d τ : ℝ} (hd : 0 < d) (hτ : |τ| = 1) {w : ℂ} (hw : ‖w‖ ≤ 3) :
    (tubePlane d τ w).re ∈ Icc (-(6 * d)) (1 + 6 * d) ∧ |(tubePlane d τ w).im| ≤ 6 * d := by
  obtain ⟨a1, a2⟩ := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  obtain ⟨t1, t2⟩ := abs_le.1 (show |τ * w.im| ≤ 3 by
    rw [abs_mul, hτ, one_mul]; exact (Complex.abs_im_le_norm w).trans hw)
  have b0 := Real.smoothTransition.nonneg (3 * w.re)
  have b1 := Real.smoothTransition.le_one (3 * w.re)
  set g := Real.smoothTransition (3 * w.re)
  have c0 := Real.smoothTransition.nonneg (1 - 2 * (tubeRe d w.re - d * τ * w.im))
  have c1 := Real.smoothTransition.le_one (1 - 2 * (tubeRe d w.re - d * τ * w.im))
  set g' := Real.smoothTransition (1 - 2 * (tubeRe d w.re - d * τ * w.im))
  obtain ⟨r1, r2⟩ := abs_le.1 (show |d * w.re * (1 - g)| ≤ 3 * d by
    rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_nonneg (sub_nonneg.2 b1)]
    nlinarith [abs_nonneg w.re, abs_le.2 ⟨a1, a2⟩, mul_nonneg hd.le (abs_nonneg w.re)])
  refine ⟨⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> show _ ≤ _ <;> simp only [tubePlane]
  · simp only [tubeRe]; nlinarith
  · simp only [tubeRe]; nlinarith
  · nlinarith
  · nlinarith

private lemma hasDerivAt_tubePlane_im {d τ r : ℝ}
    (hst : HasDerivAt Real.smoothTransition 0 (1 - 2 * tubeRe d r)) :
    HasDerivAt (fun t : ℝ => tubePlane d τ ⟨r, t⟩) (-(d * τ) : ℝ) 0 := by
  have hr : HasDerivAt (fun t : ℝ => tubeRe d r - d * τ * t) (-(d * τ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (d * τ)).const_sub (tubeRe d r)
  have hg : HasDerivAt (fun t : ℝ => d * (r - 1 +
      Real.smoothTransition (1 - 2 * (tubeRe d r - d * τ * t)))) 0 0 := by
    have := ((show HasDerivAt Real.smoothTransition 0
      (1 - 2 * (tubeRe d r - d * τ * 0)) by simpa using hst).comp (0 : ℝ)
      ((hr.const_mul 2).const_sub 1)).const_add (r - 1) |>.const_mul d
    simpa [comp_def] using this
  have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hr).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg).mul_const Complex.I)
  simp only [map_zero, zero_mul, add_zero, Complex.ofRealCLM_apply] at h
  exact h.congr_of_eventuallyEq
    (Eventually.of_forall fun t => by simp [tubePlane, Complex.mk_eq_add_mul_I])

private lemma hasDerivAt_smoothTransition_zero {y : ℝ} (h : y ≤ 0 ∨ 1 ≤ y) :
    HasDerivAt Real.smoothTransition 0 y := by
  have hc := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hd := hc.differentiable (by simp) y
  have hd' : Continuous (deriv Real.smoothTransition) := hc.continuous_deriv (by simp)
  suffices deriv Real.smoothTransition y = 0 from this ▸ hd.hasDerivAt
  have hS : IsClosed {t | deriv Real.smoothTransition t = 0} := isClosed_eq hd' continuous_const
  rcases h with h | h
  · refine (hS.closure_subset_iff.2 fun (t : ℝ) (ht : t < 0) => ?_) ((closure_Iio (0 : ℝ)).symm ▸ h)
    exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ((eventually_lt_nhds ht).mono
      fun u hu => Real.smoothTransition.zero_of_nonpos hu.le)).deriv
  · refine (hS.closure_subset_iff.2 fun (t : ℝ) (ht : 1 < t) => ?_) ((closure_Ioi (1 : ℝ)).symm ▸ h)
    exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ((eventually_gt_nhds ht).mono
      fun u hu => Real.smoothTransition.one_of_one_le hu.le)).deriv

/-- Coordinates about a component in which its parallel copy is the circle of radius one and the
band comes in radially along it, outside the tube of radius two. -/
theorem exists_bandTube (hγ : ContDiff ℝ ∞ γ) (hγp : Periodic γ 1) (hv : ContDiff ℝ ∞ v)
    (hvp : Periodic v 1) (hε : 0 < ε) (hφ : IsBandChart φ)
    (hind : ∀ s ∈ Icc 0 ε, ∀ t, LinearIndependent ℝ ![deriv (fun t => γ t + s • v t) t, v t])
    (hinj : ∀ s ∈ Icc 0 ε, ∀ r ∈ Icc 0 ε, ∀ t u, γ t + s • v t = γ u + r • v u →
      s = r ∧ ∃ m : ℤ, u = t + m)
    (hside : ∀ x, |x| ≤ 9 / 20 → γ x + ε • v x = φ (bandSideEnd 1 (40 / 9 * x)) ∧
      ∃ c : ℝ, 0 < c ∧
        v x = c • fderiv ℝ φ (bandSideEnd 1 (40 / 9 * x)) (EuclideanSpace.single 2 1))
    (hoff : ∀ s ∈ Ico 0 ε, ∀ t, γ t + s • v t ∉ φ '' bandSquare)
    (hedge : ∀ t, ∀ q ∈ bandSquare, φ q = γ t + ε • v t → q 0 = 1)
    {S : Set E} (hS : IsClosed S) (hSmiss : ∀ s ∈ Icc 0 ε, ∀ t, γ t + s • v t ∉ S) :
    ∃ (G : ℝ → ℂ → E) (d σ : ℝ), 0 < d ∧ d ≤ 1 / 4 ∧ (σ = 1 ∨ σ = -1) ∧ IsFrameMap G ∧
      IsEmbeddedNear G {p | ‖p.2‖ < 3} ∧ (∀ x, G x 0 = γ x) ∧
      AreFramingsHomotopic γ v (frameField G) ∧
      (∀ x r : ℝ, |x| ≤ 9 / 20 → r ∈ Icc (1 / 3 : ℝ) 3 →
        G x r = φ (bandSideEnd (1 - d * (r - 1)) (40 / 9 * x)) ∧ ∃ c : ℝ, 0 < c ∧
          σ • tubeNormal G (x, (r : ℂ)) = c • fderiv ℝ φ
            (bandSideEnd (1 - d * (r - 1)) (40 / 9 * x)) (EuclideanSpace.single 2 1)) ∧
      (∀ x, G x 1 = γ x + ε • v x ∧ ∃ c : ℝ, 0 < c ∧ σ • tubeNormal G (x, 1) = c • v x) ∧
      ∀ x w, ‖w‖ < 2 → G x w ∉ S ∧
        ∀ X Y : ℝ, -2 ≤ X → X ≤ 1 - d → |Y| ≤ 2 → G x w ≠ φ (bandSideEnd X Y) := by
  obtain ⟨K, τ, hτ, hK, hKp, hKr, hpos, hflat⟩ :=
    exists_layer hγ hγp hv hvp hε hφ hind hside
  have hscale : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → s * ε ∈ Icc 0 ε := fun hs =>
    ⟨mul_nonneg hs.1 hε.le, mul_le_of_le_one_left hε.le hs.2⟩
  have hDinj : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (uncurry K) (x, (s : ℂ))) :=
    fun x s hs => injective_of_triple_ne_zero _ (right_ne_zero_of_mul (hpos x s hs).ne')
  obtain ⟨η, hη, hemb, hclear⟩ := exists_thin hφ hK hKp hDinj
    (fun s hs r hr t u e => by
      obtain ⟨h1, h2⟩ := hinj _ (hscale hs) _ (hscale hr) t u (by simpa [hKr] using e)
      exact ⟨mul_right_cancel₀ hε.ne' h1, h2⟩)
    (fun x hx b => (hflat x b hx).1)
    (fun s hs t => by
      rw [hKr]
      exact hoff _ ⟨mul_nonneg hs.1 hε.le, by simpa using mul_lt_mul_of_pos_right hs.2 hε⟩ t)
    (fun t q hq e => hedge t q hq (by rw [hKr t 1, one_mul] at e; exact e))
    hS (fun s hs t => by rw [hKr]; exact hSmiss _ (hscale hs) t)
  set d := min (1 / 4) (η / 6)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hdη : 6 * d ≤ η := by linarith [min_le_right (1 / 4 : ℝ) (η / 6)]
  have hτ1 : |τ| = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  obtain ⟨L, hL, hLP⟩ := exists_leftInverse_tubePlane hd.ne' hτ0
  have hP := contDiff_tubePlane d τ
  have hmem : ∀ w : ℂ, ‖w‖ ≤ 3 →
      (tubePlane d τ w).re ∈ Icc (-η) (1 + η) ∧ |(tubePlane d τ w).im| ≤ η := fun w hw => by
    obtain ⟨h1, h2⟩ := tubePlane_mem hd hτ1 hw
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2.trans hdη⟩
  let G : ℝ → ℂ → E := fun x w => K x (tubePlane d τ w)
  have hG : ContDiff ℝ ∞ (uncurry G) := hK.comp (contDiff_fst.prodMk (hP.comp contDiff_snd))
  have hGd : ∀ (x : ℝ) (w : ℂ) (a : ℝ) (b : ℂ), fderiv ℝ (uncurry G) (x, w) (a, b) =
      fderiv ℝ (uncurry K) (x, tubePlane d τ w) (a, fderiv ℝ (tubePlane d τ) w b) := by
    intro x w a b
    exact DFunLike.congr_fun ((hK.differentiable (by simp) _).hasFDerivAt.comp (x, w)
      (f := fun p : ℝ × ℂ => (p.1, tubePlane d τ p.2))
      (hasFDerivAt_fst.prodMk ((hP.differentiable (by simp) w).hasFDerivAt.comp (x, w)
        (f := Prod.snd) hasFDerivAt_snd))).fderiv (a, b)
  have hI : ∀ {r : ℝ}, (r = 0 ∨ 1 / 3 ≤ r) →
      fderiv ℝ (tubePlane d τ) r Complex.I = ((-(d * τ) : ℝ) : ℂ) := fun {r} hr => by
    have h := hasDerivAt_tubePlane_im (d := d) (τ := τ) (r := r) (hasDerivAt_smoothTransition_zero
      (by rcases hr with rfl | hr
          · exact Or.inr (by simp [tubeRe, Real.smoothTransition.zero_of_nonpos])
          · exact Or.inl (by rw [tubeRe_of_le hr]; norm_num)))
    refine HasDerivAt.unique ?_ h
    have hline : HasDerivAt (fun t : ℝ => (⟨r, t⟩ : ℂ)) Complex.I 0 := by
      simpa [Complex.mk_eq_add_mul_I] using
        ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add (r : ℂ)
    exact (by simpa [Complex.mk_eq_add_mul_I] using (hP.differentiable (by simp) r).hasFDerivAt :
      HasFDerivAt (tubePlane d τ) (fderiv ℝ (tubePlane d τ) r) ⟨r, 0⟩).comp_hasDerivAt 0 hline
  have h0 : tubePlane d τ 0 = ((0 : ℝ) : ℂ) := by
    simp [tubePlane, tubeRe, Complex.ext_iff, Real.smoothTransition.zero_of_nonpos,
      Real.smoothTransition.one_of_one_le]
  have h1 : fderiv ℝ (tubePlane d τ) 0 1 = ⟨d, d⟩ := by
    have hst := hasDerivAt_smoothTransition_zero (Or.inl le_rfl)
    have hg := hasDerivAt_smoothTransition_zero (Or.inr le_rfl)
    have hA : HasDerivAt (fun r => tubeRe d r) d 0 := by
      have e := (show HasDerivAt Real.smoothTransition 0 (3 * (0 : ℝ)) by simpa using hst).comp
        (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul 3)
      have := e.add (((hasDerivAt_id (0 : ℝ)).const_mul d).mul (e.const_sub 1))
      exact this.congr_deriv (by simp [Real.smoothTransition.zero_of_nonpos])
    have hB : HasDerivAt (fun r => d * (r - 1 + Real.smoothTransition (1 - 2 * tubeRe d r))) d 0 := by
      have e0 : 1 - 2 * tubeRe d 0 = 1 := by
        simp [tubeRe, Real.smoothTransition.zero_of_nonpos]
      have := (((hasDerivAt_id (0 : ℝ)).sub_const 1).add
        ((e0.symm ▸ hg : HasDerivAt Real.smoothTransition 0 (1 - 2 * tubeRe d 0)).comp (0 : ℝ)
          ((hA.const_mul 2).const_sub 1))).const_mul d
      simpa using this
    have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hA).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hB).mul_const Complex.I)
    have h' : HasDerivAt (fun r : ℝ => tubePlane d τ r) ⟨d, d⟩ 0 := by
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_ <;>
        simp [tubePlane, Complex.mk_eq_add_mul_I]
    exact ((by simpa using (hP.differentiable (by simp) (0 : ℂ)).hasFDerivAt :
      HasFDerivAt (tubePlane d τ) (fderiv ℝ (tubePlane d τ) 0) ((0 : ℝ) : ℂ)).comp_hasDerivAt
        (0 : ℝ) Complex.ofRealCLM.hasDerivAt).unique h' |> fun h => by simpa using h
  have hsmul : ∀ (p : ℝ × ℂ) (a : ℝ), fderiv ℝ (uncurry K) p (0, (a : ℂ)) =
      a • fderiv ℝ (uncurry K) p (0, 1) := fun p a => by
    rw [← map_smul]; simp
  have haxis : ∀ x, G x 0 = γ x := fun x => by simp only [G, h0, hKr]; simp
  have hx0 : ∀ x, fderiv ℝ (uncurry K) (x, ((0 : ℝ) : ℂ)) (0, 1) = ε • v x := fun x => by
    have hl : HasDerivAt (fun t : ℝ => (x, (t : ℂ))) (0, 1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) x).prodMk
        (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
    have h := (hK.differentiable (by simp) (x, ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt 0 hl
    rw [show uncurry K ∘ (fun t : ℝ => (x, (t : ℂ))) = fun t => γ x + (t * ε) • v x from
      funext fun t => hKr x t] at h
    exact h.unique (by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ε).smul_const (v x)).const_add (γ x))
  have hnormal : ∀ {x r : ℝ}, 1 / 3 ≤ r → (-τ) • tubeNormal G (x, (r : ℂ)) =
      d • fderiv ℝ (uncurry K) (x, ⟨1, d * (r - 1)⟩) (0, 1) := fun {x r} hr => by
    rw [tubeNormal, hGd, hI (Or.inr hr), tubePlane_ofReal hr, hsmul, smul_smul]
    congr 1
    rcases hτ with rfl | rfl <;> ring
  have hframe : IsFrameMap G := by
    refine ⟨hG, fun x w => hKp x _, fun x x' e => ?_, fun x => ?_⟩
    · rw [haxis, haxis] at e
      exact (hinj 0 (left_mem_Icc.2 hε.le) 0 (left_mem_Icc.2 hε.le) x x' (by simpa using e)).2
    · have hI0 : fderiv ℝ (tubePlane d τ) 0 Complex.I = ((-(d * τ) : ℝ) : ℂ) := by
        simpa using hI (r := 0) (Or.inl rfl)
      have hz : fderiv ℝ (tubePlane d τ) 0 0 = 0 := map_zero _
      rw [hGd, hGd, hGd, hI0, h1, hz, h0, hsmul,
        show ((0 : ℝ), (⟨d, d⟩ : ℂ)) = d • ((0 : ℝ), (1 : ℂ)) + d • ((0 : ℝ), Complex.I) by
          simp [Complex.ext_iff], map_add, map_smul, map_smul]
      have := hpos x 0 (left_mem_Icc.2 zero_le_one)
      simp only [triple_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at this ⊢
      nlinarith [mul_pos (mul_pos hd hd) this]
  refine ⟨G, d, -τ, hd, min_le_left _ _, by rcases hτ with rfl | rfl <;> norm_num, hframe,
    ⟨fun p hp q hq e => ?_, fun p hp => ?_⟩, haxis, ?_, fun x r hx hr => ?_, fun x => ?_,
    fun x w hw => ?_⟩
  · obtain ⟨k, hk⟩ := hemb.1 (p.1, tubePlane d τ p.2) (hmem _ (le_of_lt hp))
      (q.1, tubePlane d τ q.2) (hmem _ (le_of_lt hq)) e
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at hk
    exact ⟨k, Prod.ext hk.1 (by simpa using hLP.injective hk.2)⟩
  · intro a b hab
    rw [show a = (a.1, a.2) from rfl, show b = (b.1, b.2) from rfl, show p = (p.1, p.2) from rfl,
      hGd, hGd] at hab
    have h := Prod.ext_iff.1 (hemb.2 _ (hmem _ (le_of_lt hp)) hab)
    have hLd : (fderiv ℝ L (tubePlane d τ p.2)).comp (fderiv ℝ (tubePlane d τ) p.2) =
        ContinuousLinearMap.id ℝ ℂ := by
      have := (hL.differentiable (by simp) _).hasFDerivAt.comp p.2
        (hP.differentiable (by simp) p.2).hasFDerivAt
      rw [hLP.comp_eq_id] at this
      exact this.unique (hasFDerivAt_id _)
    refine Prod.ext h.1 ?_
    have := congrArg (fderiv ℝ L (tubePlane d τ p.2)) h.2
    simpa [← ContinuousLinearMap.comp_apply, hLd] using this
  · let V : ℝ → E := fun x => fderiv ℝ (uncurry K) (x, ((0 : ℝ) : ℂ)) (0, Complex.I)
    have hfield : frameField G = fun x => (d * ε) • v x + d • V x := funext fun x => by
      rw [frameField, hGd, h1, h0,
        show ((0 : ℝ), (⟨d, d⟩ : ℂ)) = d • ((0 : ℝ), (1 : ℂ)) + d • ((0 : ℝ), Complex.I) by
          simp [Complex.ext_iff], map_add, map_smul, map_smul, hx0, smul_smul]
    have hVp : Periodic V 1 := fun x => by
      show fderiv ℝ (uncurry K) (x + 1, _) _ = _
      rw [show ((x + 1, ((0 : ℝ) : ℂ)) : ℝ × ℂ) = (x, ((0 : ℝ) : ℂ)) + ((1 : ℝ), (0 : ℂ)) by simp,
        ← fderiv_comp_add_right, show (fun y => uncurry K (y + ((1 : ℝ), (0 : ℂ)))) = uncurry K
          from funext fun y => by simp [uncurry, hKp]]
    have hV : ContDiff ℝ ∞ V := ((hK.fderiv_right le_rfl).comp
      (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
    have hdγ : ∀ x, fderiv ℝ (uncurry K) (x, ((0 : ℝ) : ℂ)) (1, 0) = deriv γ x := fun x => by
      have h := (hK.differentiable (by simp) (x, ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x ((0 : ℝ) : ℂ)))
      rw [show uncurry K ∘ (fun t => (id t, ((0 : ℝ) : ℂ))) = γ from
        funext fun t => by simp only [comp_apply, uncurry, id, hKr]; simp] at h
      exact h.deriv.symm
    let s : ℝ → ℝ := Real.smoothTransition
    refine ⟨fun u x => ((1 - s u) + s u * (d * ε)) • v x + (s u * d) • V x, ?_,
      fun u => ⟨((hv.const_smul _).add (hV.const_smul _)),
        fun x => by simp only [hvp x, hVp x], fun x c e => ?_⟩, ?_, ?_⟩
    · have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => s p.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      exact (((contDiff_const.sub hs).add (hs.mul contDiff_const)).smul
        (hv.comp contDiff_snd)).add ((hs.mul contDiff_const).smul (hV.comp contDiff_snd))
    · have hne : 0 < (1 - s u) + s u * (d * ε) := by
        rcases (Real.smoothTransition.le_one u).eq_or_lt with h | h
        · simp only [s, h]; simpa using mul_pos hd hε
        · exact add_pos_of_pos_of_nonneg (sub_pos.2 h)
            (mul_nonneg (Real.smoothTransition.nonneg u) (mul_pos hd hε).le)
      have e' : fderiv ℝ (uncurry K) (x, ((0 : ℝ) : ℂ))
          (c, ⟨-((1 - s u) + s u * (d * ε)) / ε, -(s u * d)⟩) = 0 := by
        rw [show ((c, ⟨-((1 - s u) + s u * (d * ε)) / ε, -(s u * d)⟩) : ℝ × ℂ) =
          c • ((1 : ℝ), (0 : ℂ)) + (-((1 - s u) + s u * (d * ε)) / ε) • ((0 : ℝ), (1 : ℂ)) +
            (-(s u * d)) • ((0 : ℝ), Complex.I) by simp [Complex.ext_iff],
          map_add, map_add, map_smul, map_smul, map_smul, hdγ, hx0, smul_smul,
          div_mul_cancel₀ _ hε.ne', ← e]
        simp only [V, neg_smul]
        abel
      have h := congrArg Prod.snd
        ((hDinj x 0 (left_mem_Icc.2 zero_le_one)) (e'.trans (map_zero _).symm))
      simp [Complex.ext_iff, hε.ne'] at h
      linarith [h.1]
    · funext x; simp [s]
    · rw [hfield]; funext x; simp [s]
  · obtain ⟨hb, c, hc, hcv⟩ := hflat x (d * (r - 1)) hx
    refine ⟨by simp only [G, tubePlane_ofReal hr.1, hb], d * c, mul_pos hd hc, ?_⟩
    rw [hnormal hr.1, hcv, smul_smul]
  · have e : tubePlane d τ ((1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [tubePlane_ofReal (by norm_num)]; simp [Complex.ext_iff]
    refine ⟨by simpa [G, hKr] using congrArg (K x) e |>.trans (hKr x 1), d * ε, mul_pos hd hε, ?_⟩
    have h := hnormal (x := x) (r := 1) (by norm_num)
    simp only [Complex.ofReal_one] at h
    rw [h, sub_self, mul_zero, show (⟨1, 0⟩ : ℂ) = ((1 : ℝ) : ℂ) from rfl]
    have hl : HasDerivAt (fun t : ℝ => (x, (t : ℂ))) (0, 1) 1 := by
      simpa using (hasDerivAt_const (1 : ℝ) x).prodMk
        (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ)))
    have h' := (hK.differentiable (by simp) (x, ((1 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt 1 hl
    rw [show uncurry K ∘ (fun t : ℝ => (x, (t : ℂ))) = fun t => γ x + (t * ε) • v x from
      funext fun t => hKr x t] at h'
    rw [h'.unique (by simpa using
      (((hasDerivAt_id (1 : ℝ)).mul_const ε).smul_const (v x)).const_add (γ x)), smul_smul]
  · obtain ⟨hm1, hm2⟩ := hmem w (hw.le.trans (by norm_num))
    obtain ⟨hS', hband⟩ := hclear x _ hm1 hm2
    refine ⟨hS', fun X Y hX hX' hY e => ?_⟩
    have hq : bandSideEnd X Y ∈ bandSquare := ⟨fun i => by
      fin_cases i
      · exact abs_le.2 ⟨by simpa [bandSideEnd] using hX, by
          simpa [bandSideEnd] using (show X ≤ 2 by linarith)⟩
      · simpa [bandSideEnd] using hY
      · simp [bandSideEnd], by simp [bandSideEnd]⟩
    have hc := hband _ hq e.symm
    have him := congrArg Complex.im hc
    have hre := congrArg Complex.re hc
    simp only [tubePlane, bandSideEnd] at him hre
    rw [hre] at him
    simp [Real.smoothTransition.zero_of_nonpos (by norm_num : (1 : ℝ) - 2 ≤ 0)] at him
    nlinarith [(Complex.re_le_norm w).trans_lt hw]

end Canon
