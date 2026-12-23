/-
An ancient flow of closed surfaces is round once its normalised limits are.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceCompact.Evolution
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceCompact.Excess
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceSoliton

/-!
# Ancient flows of closed surfaces

For a flow of closed surfaces on `(-∞, 0]` with `R > 0`, the entropy `H = ∫ R log R + c log area`,
`c = ∫ R`, is scale invariant and does not increase when `∫ R Q ≤ c² / area`.

* `Riemannian.Global.sq_div_le_entropyRate_deriv`: `(∫ R Q)² / ∫ R ≤ ∫ R Q² + ∫ R E`.
* `Riemannian.Global.entropy_le_of_rate_le`: with equality there, on a connected surface, the
  entropy is the minimal `c log (c / area)`, as the surface is then a soliton.
* `Riemannian.IsRicciFlowOn.integral_scal_eq`, `area_eq`: `c` is constant and the area is linear.
* `Riemannian.IsRicciFlowOn.scal_eq_of_entropy_limits`: if moreover `R · area` is bounded, `Q ≥ 0`,
  and along every sequence of times tending to `-∞` a subsequence of the normalised integrals has
  limits for which a vanishing rate forces the minimal entropy, then every slice has constant `R`.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter

namespace Riemannian

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- Cauchy–Schwarz for the rate of the entropy. -/
theorem Global.sq_div_le_entropyRate_deriv [Nonempty M]
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M => TangentSpace (𝓡 2) x)) (hpos : ∀ x, 0 < Global.scal g x) :
    (∫ x, Global.scal g x * Global.surfaceHarnack g x ∂(Riemannian.volumeMeasure g)) ^ 2 /
        ∫ x, Global.scal g x ∂(Riemannian.volumeMeasure g) ≤
      (∫ x, Global.scal g x * Global.surfaceHarnack g x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        ∫ x, Global.scal g x * Global.hessDefect g x ∂(Riemannian.volumeMeasure g) := by
  have := isFiniteMeasure_volumeMeasure g
  have := Riemannian.isOpenPosMeasure_volumeMeasure g
  by_contra h
  have heq := KappaSolutions.eq_of_weighted_sq_le (Riemannian.volumeMeasure g)
    (Global.contMDiff_scal g).continuous (Global.contMDiff_surfaceHarnack hpos).continuous
    (Global.contMDiff_hessDefect hpos).continuous hpos (Global.hessDefect_nonneg hpos)
    (not_le.1 h).le
  refine h (le_of_eq ?_)
  set q := (∫ x, Global.scal g x * Global.surfaceHarnack g x ∂(Riemannian.volumeMeasure g)) /
    ∫ x, Global.scal g x ∂(Riemannian.volumeMeasure g)
  simp only [fun x => (heq x).1, fun x => (heq x).2, mul_zero, integral_zero, add_zero,
    integral_mul_const]
  rcases eq_or_ne (∫ x, Global.scal g x ∂(Riemannian.volumeMeasure g)) 0 with hc | hc
  · simp [hc]
  · field_simp

/-- A connected surface with vanishing excess of the rate is round, so its entropy is minimal. -/
theorem Global.entropy_le_of_rate_le [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M => TangentSpace (𝓡 2) x)) (hpos : ∀ x, 0 < Global.scal g x)
    (h : (∫ x, Global.scal g x * Global.surfaceHarnack g x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        (∫ x, Global.scal g x * Global.hessDefect g x ∂(Riemannian.volumeMeasure g)) ≤
      (∫ x, Global.scal g x * Global.surfaceHarnack g x ∂(Riemannian.volumeMeasure g)) ^ 2 /
        ∫ x, Global.scal g x ∂(Riemannian.volumeMeasure g)) :
    ∫ x, Global.scal g x * Real.log (Global.scal g x) ∂(Riemannian.volumeMeasure g) ≤
      (∫ x, Global.scal g x ∂(Riemannian.volumeMeasure g)) *
        Real.log ((∫ x, Global.scal g x ∂(Riemannian.volumeMeasure g)) /
          (Riemannian.volumeMeasure g).real univ) := by
  have := isFiniteMeasure_volumeMeasure g
  have := Riemannian.isOpenPosMeasure_volumeMeasure g
  have heq := KappaSolutions.eq_of_weighted_sq_le (Riemannian.volumeMeasure g)
    (Global.contMDiff_scal g).continuous (Global.contMDiff_surfaceHarnack hpos).continuous
    (Global.contMDiff_hessDefect hpos).continuous hpos (Global.hessDefect_nonneg hpos) h
  have hE : ∀ x, Global.lap g (Real.log ∘ Global.scal g) x ^ 2 =
      2 * Coord.tensorInner (Global.chartG g x)
        (Coord.hess (Global.chartG g x)
          ((Real.log ∘ Global.scal g) ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm))
        (Coord.hess (Global.chartG g x)
          ((Real.log ∘ Global.scal g) ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm))
        (Global.chartPt x) := fun x => by
    have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) x
    have hy := Global.chartPt_mem (n := 2) x
    have hd := Global.hessDefect_eq hpos he hy
    rw [Global.chartPt, (chartAt (EuclideanSpace ℝ (Fin 2)) x).left_inv (mem_chart_source _ x),
      (heq x).1] at hd
    have hev : ((Real.log ∘ Global.scal g) ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm)
        =ᶠ[𝓝 (Global.chartPt x)] Real.log ∘ Coord.scal (Global.chartG g x) :=
      Global.comp_symm_eventuallyEq_of_eqOn (fun z hz => Global.log_scal_symm he hz) hy
    rw [show Global.lap g (Real.log ∘ Global.scal g) x =
        Coord.lap (Global.chartG g x) (Real.log ∘ Coord.scal (Global.chartG g x)) (Global.chartPt x)
      from Entropy.lap_congr hev]
    simp only [Coord.tensorInner, Coord.hess_congr_of_eventuallyEq hev]
    exact (sub_eq_zero.1 hd.symm).symm
  have hconst := Global.scal_eq_of_surface_soliton g hpos (fun x => (heq x).2) hE
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  set r := Global.scal g x₀
  simp only [fun x => hconst x x₀, integral_const, smul_eq_mul]
  rcases eq_or_ne ((Riemannian.volumeMeasure g).real univ) 0 with hA | hA
  · simp [hA]
  · rw [mul_div_cancel_left₀ _ hA, mul_assoc]

namespace IsRicciFlowOn

variable {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
  (fun x : M => TangentSpace (𝓡 2) x)} (hg : IsRicciFlowOn g (Iic 0))
include hg

/-- The total curvature is the same at all times. -/
theorem integral_scal_eq {t : ℝ} (ht : t ≤ 0) :
    ∫ x, Global.scal (g t) x ∂(Riemannian.volumeMeasure (g t)) =
      ∫ x, Global.scal (g 0) x ∂(Riemannian.volumeMeasure (g 0)) := by
  have h : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt
      (fun s => ∫ x, Global.scal (g s) x ∂(Riemannian.volumeMeasure (g s))) 0 (Iic 0) s :=
    fun s hs => hg.hasDerivWithinAt_integral_scal hs
  have h' := (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le h
    (fun s _ => (norm_zero (E := ℝ)).le) (mem_Iic.2 le_rfl) (mem_Iic.2 ht)
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h'

/-- The area grows linearly backwards in time. -/
theorem area_eq {t : ℝ} (ht : t ≤ 0) :
    (Riemannian.volumeMeasure (g t)).real univ = (Riemannian.volumeMeasure (g 0)).real univ +
      (∫ x, Global.scal (g 0) x ∂(Riemannian.volumeMeasure (g 0))) * -t := by
  set c := ∫ x, Global.scal (g 0) x ∂(Riemannian.volumeMeasure (g 0))
  have h : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt
      (fun s => (Riemannian.volumeMeasure (g s)).real univ + c * s) 0 (Iic 0) s := fun s hs =>
    ((hg.hasDerivWithinAt_area hs).fun_add ((hasDerivWithinAt_id s _).const_mul c)).congr_deriv
      (by rw [hg.integral_scal_eq hs]; ring)
  have h' := (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le h
    (fun s _ => (norm_zero (E := ℝ)).le) (mem_Iic.2 le_rfl) (mem_Iic.2 ht)
  rw [zero_mul, norm_le_zero_iff, mul_zero, add_zero] at h'
  linarith

variable [Nonempty M] (hpos : ∀ t ≤ 0, ∀ x, 0 < Global.scal (g t) x)
include hpos

/-- **Ancient surface flows with round limits are round.** -/
theorem scal_eq_of_entropy_limits
    (hQ : ∀ t ≤ 0, ∀ x, 0 ≤ Global.surfaceHarnack (g t) x)
    (hle : ∀ t ≤ 0,
      ∫ x, Global.scal (g t) x * Global.surfaceHarnack (g t) x ∂(Riemannian.volumeMeasure (g t)) ≤
        (∫ x, Global.scal (g t) x ∂(Riemannian.volumeMeasure (g t))) ^ 2 /
          (Riemannian.volumeMeasure (g t)).real univ)
    {C : ℝ} (hC : ∀ t ≤ (-2 : ℝ), ∀ x,
      Global.scal (g t) x * (Riemannian.volumeMeasure (g t)).real univ ≤ C)
    (hlim : ∀ τ : ℕ → ℝ, Tendsto τ atTop atBot → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ a N Z q e : ℝ, 0 < a ∧
        Tendsto (fun k => (Riemannian.volumeMeasure (g (τ (φ k)))).real univ / -τ (φ k))
          atTop (𝓝 a) ∧
        Tendsto (fun k => (∫ x, Global.scal (g (τ (φ k))) x * Real.log (Global.scal (g (τ (φ k))) x)
            ∂(Riemannian.volumeMeasure (g (τ (φ k))))) +
          (∫ x, Global.scal (g 0) x ∂(Riemannian.volumeMeasure (g 0))) * Real.log (-τ (φ k)))
          atTop (𝓝 N) ∧
        Tendsto (fun k => -τ (φ k) * ∫ x, Global.scal (g (τ (φ k))) x *
            Global.surfaceHarnack (g (τ (φ k))) x ∂(Riemannian.volumeMeasure (g (τ (φ k)))))
          atTop (𝓝 Z) ∧
        Tendsto (fun k => τ (φ k) ^ 2 * ∫ x, Global.scal (g (τ (φ k))) x *
            Global.surfaceHarnack (g (τ (φ k))) x ^ 2 ∂(Riemannian.volumeMeasure (g (τ (φ k)))))
          atTop (𝓝 q) ∧
        Tendsto (fun k => τ (φ k) ^ 2 * ∫ x, Global.scal (g (τ (φ k))) x *
            Global.hessDefect (g (τ (φ k))) x ∂(Riemannian.volumeMeasure (g (τ (φ k)))))
          atTop (𝓝 e) ∧
        (q + e ≤ Z ^ 2 / (∫ x, Global.scal (g 0) x ∂(Riemannian.volumeMeasure (g 0))) →
          N ≤ (∫ x, Global.scal (g 0) x ∂(Riemannian.volumeMeasure (g 0))) *
            Real.log ((∫ x, Global.scal (g 0) x ∂(Riemannian.volumeMeasure (g 0))) / a)))
    {t : ℝ} (ht : t ≤ 0) (x y : M) : Global.scal (g t) x = Global.scal (g t) y := by
  set μ := fun s => Riemannian.volumeMeasure (g s)
  have hfin : ∀ s, IsFiniteMeasure (μ s) := fun s => isFiniteMeasure_volumeMeasure (g s)
  have hop : ∀ s, (μ s).IsOpenPosMeasure := fun s => Riemannian.isOpenPosMeasure_volumeMeasure (g s)
  set R := fun s => Global.scal (g s)
  have hRc : ∀ s, Continuous (R s) := fun s => (Global.contMDiff_scal (g s)).continuous
  set c := ∫ x, R 0 x ∂(μ 0)
  set A := fun s => (μ s).real univ
  set N := fun s => ∫ x, R s x * Real.log (R s x) ∂(μ s)
  set Z := fun s => ∫ x, R s x * Global.surfaceHarnack (g s) x ∂(μ s)
  set Z' := fun s => (∫ x, R s x * Global.surfaceHarnack (g s) x ^ 2 ∂(μ s)) +
    ∫ x, R s x * Global.hessDefect (g s) x ∂(μ s)
  have hI : ∀ {F : M → ℝ} (s : ℝ), Continuous F → Integrable F (μ s) := fun {F} s hF =>
    Global.integrable_of_hasCompactSupport (g s) hF (HasCompactSupport.of_compactSpace F)
  have hc : 0 < c := integral_pos_of_integrable_nonneg_nonzero (hRc 0) (hI 0 (hRc 0))
    (fun z => (hpos 0 le_rfl z).le) (hpos 0 le_rfl (Classical.arbitrary M)).ne'
  have hcs : ∀ s ≤ (0 : ℝ), ∫ x, R s x ∂(μ s) = c := fun s hs => hg.integral_scal_eq hs
  have hA : ∀ s ≤ (0 : ℝ), A s = A 0 + c * -s := fun s hs => hg.area_eq hs
  have hA0 : ∀ s, 0 < A s := fun s =>
    ENNReal.toReal_pos (isOpen_univ.measure_pos (μ s) univ_nonempty).ne' (measure_lt_top _ _).ne
  set H := fun s => N s + c * Real.log (A s)
  -- the minimal value and its equality case
  have hmin : ∀ s ≤ (0 : ℝ), c * Real.log c ≤ H s ∧
      (H s ≤ c * Real.log c → ∀ z, R s z = c / A s) := by
    intro s hs
    have h := KappaSolutions.mul_log_le_integral (μ s) (hRc s) (hpos s hs)
    rw [hcs s hs, Real.log_div hc.ne' (hA0 s).ne'] at h
    exact ⟨by simp only [H]; linarith [h.1],
      fun h' => h.2 (by simp only [H] at h'; linarith)⟩
  have hH : ∀ s ≤ (0 : ℝ), HasDerivWithinAt H (Z s - c ^ 2 / A s) (Iic 0) s := fun s hs =>
    ((hg.hasDerivWithinAt_surfaceEntropy hpos hs).fun_add
      (((hg.hasDerivWithinAt_area hs).log (hA0 s).ne').const_mul c)).congr_deriv (by
        change Z s + c * (-(∫ x, R s x ∂(μ s)) / A s) = _
        rw [hcs s hs]
        ring)
  have hanti : AntitoneOn H (Iic 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
    (fun s hs => (hH s hs).continuousWithinAt)
    (fun s hs => (hH s (mem_Iic.1 (interior_subset hs))).mono interior_subset) fun s hs => by
      have h := hle s (mem_Iic.1 (interior_subset hs))
      rw [hcs s (mem_Iic.1 (interior_subset hs))] at h
      exact sub_nonpos.2 h
  have hb : ∀ s ≤ (0 : ℝ), H s ≤ c * Real.log C := by
    intro s hs
    set u := min s (-2)
    have hu : u ≤ -2 := min_le_right _ _
    refine (hanti (mem_Iic.2 (by linarith)) (mem_Iic.2 hs) (min_le_left _ _)).trans ?_
    have hC0 : 0 < C := lt_of_lt_of_le (mul_pos (hpos u (by linarith) (Classical.arbitrary M)) (hA0 u))
      (hC u hu _)
    have hle : N u ≤ ∫ x, R u x * (Real.log C - Real.log (A u)) ∂(μ u) :=
      integral_mono (hI u ((hRc u).mul ((hRc u).log fun z => (hpos u (by linarith) z).ne')))
        (hI u ((hRc u).mul continuous_const)) fun z => by
          refine mul_le_mul_of_nonneg_left ?_ (hpos u (by linarith) z).le
          rw [← Real.log_div hC0.ne' (hA0 u).ne']
          exact Real.log_le_log (hpos u (by linarith) z) ((le_div_iff₀ (hA0 u)).2 (hC u hu z))
    rw [integral_mul_const, hcs u (by linarith)] at hle
    simp only [H]
    linarith
  -- times where the rate of the excess is small
  have hnhds : ∀ s < (0 : ℝ), Iic (0 : ℝ) ∈ 𝓝 s := fun s hs => Iic_mem_nhds hs
  have hZle : ∀ s ≤ (0 : ℝ), Z s ≤ c ^ 2 / A s := fun s hs => by
    have h := hle s hs
    rw [hcs s hs] at h
    exact h
  have hZge : ∀ s ≤ (0 : ℝ), Z s ^ 2 / c ≤ Z' s := fun s hs => by
    have h := Global.sq_div_le_entropyRate_deriv (g s) (hpos s hs)
    rw [hcs s hs] at h
    exact h
  have hDd : ∀ s < (0 : ℝ),
      HasDerivAt (fun u => c ^ 2 / A u - Z u) (c ^ 3 / A s ^ 2 - Z' s) s := fun s hs => by
    have hA' : HasDerivAt A (-c) s :=
      ((hg.hasDerivWithinAt_area hs.le).congr_deriv (neg_inj.2 (hcs s hs.le))).hasDerivAt (hnhds s hs)
    have hZd : HasDerivAt Z (Z' s) s :=
      (hg.hasDerivWithinAt_entropyRate hpos hs.le).hasDerivAt (hnhds s hs)
    exact (((hasDerivAt_const s (c ^ 2)).fun_div hA' (hA0 s).ne').fun_sub hZd).congr_deriv (by ring)
  obtain ⟨τ, hτ, hτV⟩ := KappaSolutions.exists_tendsto_sq_mul_rate (H := H)
    (D := fun s => c ^ 2 / A s - Z s) (D' := fun s => c ^ 3 / A s ^ 2 - Z' s)
    (V := fun s => Z' s - Z s ^ 2 / c) (A₀ := A 0) hc (hA0 0).le
    (fun s hs => ((hH s hs.le).hasDerivAt (hnhds s hs)).congr_deriv (by ring))
    hDd (fun s hs => sub_nonneg.2 (hZle s hs.le)) (fun s hs => sub_nonneg.2 (hZge s hs.le))
    (fun s hs => by
      have hD : 0 ≤ c ^ 2 / A s - Z s := sub_nonneg.2 (hZle s hs.le)
      have hZ : 0 ≤ Z s := integral_nonneg fun z =>
        mul_nonneg (hpos s hs.le z).le (hQ s hs.le z)
      have hsum : c ^ 2 / A s + Z s ≤ 2 * (c ^ 2 / A s) := by linarith
      have e : c ^ 3 / A s ^ 2 - Z s ^ 2 / c = (c ^ 2 / A s - Z s) * (c ^ 2 / A s + Z s) / c := by
        field_simp
        ring
      have : (c ^ 2 / A s - Z s) * (c ^ 2 / A s + Z s) / c ≤
          2 * c / A s * (c ^ 2 / A s - Z s) := by
        rw [div_le_iff₀ hc]
        calc _ ≤ (c ^ 2 / A s - Z s) * (2 * (c ^ 2 / A s)) := mul_le_mul_of_nonneg_left hsum hD
          _ = _ := by ring
      rw [← hA s hs.le]
      linarith)
    (fun s hs => hb s hs.le)
  obtain ⟨φ, hφ, a, N₀, Z₀, q, e, ha, hlA, hlN, hlZ, hlq, hle', hround⟩ := hlim τ hτ
  have hτφ : Tendsto (fun k => τ (φ k)) atTop atBot := hτ.comp hφ.tendsto_atTop
  have hev : ∀ᶠ k in atTop, τ (φ k) < 0 := hτφ.eventually (eventually_lt_atBot 0)
  have hzero : q + e ≤ Z₀ ^ 2 / c := by
    have h1 : Tendsto (fun k => τ (φ k) ^ 2 * (Z' (τ (φ k)) - Z (τ (φ k)) ^ 2 / c)) atTop
        (𝓝 (q + e - Z₀ ^ 2 / c)) :=
      ((hlq.add hle').sub ((hlZ.pow 2).div_const c)).congr fun k => by
        simp only [Z', Z, R, μ]
        ring
    have h2 : Tendsto (fun k => τ (φ k) ^ 2 * (Z' (τ (φ k)) - Z (τ (φ k)) ^ 2 / c)) atTop
        (𝓝 ((a ^ 2)⁻¹ * 0)) := by
      refine Tendsto.congr' ?_
        (((hlA.pow 2).inv₀ (by positivity)).mul (hτV.comp hφ.tendsto_atTop))
      filter_upwards [hev] with k hk
      have hne : A (τ (φ k)) ≠ 0 := (hA0 _).ne'
      have hk' : τ (φ k) ≠ 0 := hk.ne
      simp only [Function.comp_apply, ← hA _ hk.le, A, μ] at hne ⊢
      field_simp
    rw [mul_zero] at h2
    linarith [tendsto_nhds_unique h1 h2]
  -- the entropy is at its minimum at all times
  have hH0 : H t ≤ c * Real.log c := by
    have hlH : Tendsto (fun k => H (τ (φ k))) atTop (𝓝 (N₀ + c * Real.log a)) := by
      refine (hlN.add ((hlA.log ha.ne').const_mul c)).congr' ?_
      filter_upwards [hev] with k hk
      simp only [H, N, A, R, μ]
      rw [Real.log_div (hA0 _).ne' (neg_pos.2 hk).ne']
      ring
    have h := ge_of_tendsto hlH ((hτφ.eventually (eventually_le_atBot t)).mono fun k hk =>
      hanti (mem_Iic.2 (hk.trans ht)) (mem_Iic.2 ht) hk)
    have h' := hround hzero
    rw [Real.log_div hc.ne' ha.ne'] at h'
    linarith
  have := (hmin t ht).2 hH0
  exact (this x).trans (this y).symm

end IsRicciFlowOn

end Riemannian
