/-
A generic tangency to the third axis in coordinates.
-/
import Canon.Lemmas.Analysis.VersalCusp
import Canon.Lemmas.SkeinCount.Tangency.Stretch

/-!
# Generic tangencies to the third axis

Let a family of curves in `ℝ³` have a tangency to the third axis at one time, and let the projection
along this axis unfold a semi-cubical cusp versally.  Then diffeomorphisms of neighbourhoods of the
point of tangency onto `ℝ³`, which preserve the direction of the axis, carry the curves to the
boundaries of the tangency model.

## Main results

* `SkeinsOnBranes.exists_axialFamily_of_versal_cusp`: the diffeomorphisms.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {f : ℝ × ℝ → Fin 3 → ℝ} {t₀ x₀ : ℝ}

/-- The normal form of the projected family, with the third coordinate as a function of the same
parameter. -/
theorem exists_unfolding_coordinates (hf : ContDiff ℝ ∞ f)
    (hF1 : deriv (fun x => f (t₀, x) 0) x₀ = 0) (hF2 : deriv^[2] (fun x => f (t₀, x) 0) x₀ ≠ 0)
    (hG1 : deriv (fun x => f (t₀, x) 1) x₀ = 0) (hG2 : deriv^[2] (fun x => f (t₀, x) 1) x₀ = 0)
    (hG3 : deriv^[3] (fun x => f (t₀, x) 1) x₀ ≠ 0)
    (hGt : deriv (fun t => deriv (fun x => f (t, x) 1) x₀) t₀ ≠ 0)
    (hh : deriv (fun x => f (t₀, x) 2) x₀ ≠ 0) :
    ∃ (e k : ℝ) (m g : ℝ → ℝ) (A C Y ζ : ℝ × ℝ → ℝ), (e = 1 ∨ e = -1) ∧ k * k = 1 ∧
      ContDiff ℝ ∞ m ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ C ∧ ContDiff ℝ ∞ Y ∧
      ContDiff ℝ ∞ ζ ∧ g t₀ = 0 ∧ deriv g t₀ ≠ 0 ∧ Y (t₀, 0) = x₀ ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 (t₀, 0), 0 < C (t₀, 0) * C q ∧ 0 < fderiv ℝ Y q (0, 1) ∧
        ζ (q.1, f (q.1, Y q) 2) = q.2 ∧ f (q.1, Y q) 0 = m q.1 + k * q.2 ^ 2 / 2 ∧
        f (q.1, Y q) 1 = A (q.1, q.2 ^ 2) + q.2 * (q.2 ^ 2 + g q.1) * C (q.1, q.2 ^ 2)) ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (t₀, f (t₀, x₀) 2), f (q.1, Y (q.1, ζ q)) 2 = q.2 ∧
        0 < e * k * C (t₀, 0) * fderiv ℝ ζ q (0, 1) := by
  have hfi (i : Fin 3) : ContDiff ℝ ∞ fun q => f q i := contDiff_pi.1 hf i
  obtain ⟨k, m, g, A, C, Y, hk, hm, hg, hA, hC, hY, hg0, hg1, hC0, hY0, hY1, hn⟩ :=
    VersalCusp.exists_normal_form (hfi 0) (hfi 1) hF1 hF2 hG1 hG2 hG3 hGt
  have hz : ContDiff ℝ ∞ fun q => f (q.1, Y q) 2 := (hfi 2).comp (contDiff_fst.prodMk hY)
  have hz1 : fderiv ℝ (fun q => f (q.1, Y q) 2) (t₀, 0) (0, 1) ≠ 0 := by
    have h1 := (VersalCusp.hasDerivAt_slice (hfi 2) t₀ (Y (t₀, 0))).comp 0
      (VersalCusp.hasDerivAt_slice hY t₀ 0)
    rw [← h1.unique (VersalCusp.hasDerivAt_slice hz t₀ 0), hY0,
      ← (VersalCusp.hasDerivAt_slice (hfi 2) t₀ x₀).deriv]
    exact mul_ne_zero hh hY1.ne'
  -- the parameter as a function of the third coordinate
  obtain ⟨ζ, ε, δ, hε, hδ, -, hζ, hζ0, hζz⟩ := ParametricMorse.exists_contDiff_implicit
    (P := ℝ × ℝ) (Φ := fun q => f (q.1.1, Y (q.1.1, q.2)) 2 - q.1.2) (p₀ := (t₀, f (t₀, x₀) 2))
    (y₀ := 0) ((hz.comp (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_fst.snd)
    (by rw [hY0, sub_self]) (by
      rwa [((VersalCusp.hasDerivAt_slice hz t₀ 0).sub_const _).deriv]) one_pos
  have hζ1 : fderiv ℝ ζ (t₀, f (t₀, x₀) 2) (0, 1) ≠ 0 := by
    intro h0
    have h1 : HasDerivAt (fun z => ζ (t₀, z)) 0 (f (t₀, x₀) 2) :=
      (VersalCusp.hasDerivAt_slice hζ t₀ _).congr_deriv h0
    have h2 := HasDerivAt.comp (h := fun z => ζ (t₀, z)) (f (t₀, x₀) 2)
      (VersalCusp.hasDerivAt_slice hz t₀ (ζ (t₀, f (t₀, x₀) 2))) h1
    have h3 : (fun z => z) =ᶠ[𝓝 (f (t₀, x₀) 2)]
        (fun y => f (t₀, Y (t₀, y)) 2) ∘ fun z => ζ (t₀, z) := by
      filter_upwards [Metric.ball_mem_nhds _ hε] with z hz'
      refine (sub_eq_zero.1 (hζz (t₀, z) ?_).2.1).symm
      rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    have h4 := (h2.congr_of_eventuallyEq h3).unique (hasDerivAt_id _)
    simp at h4
  obtain ⟨e, he, hec⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      0 < e * k * C (t₀, 0) * fderiv ℝ ζ (t₀, f (t₀, x₀) 2) (0, 1) := by
    have h1 : k * C (t₀, 0) * fderiv ℝ ζ (t₀, f (t₀, x₀) 2) (0, 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (fun h => by simp [h] at hk) hC0) hζ1
    rcases h1.lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hfst : ContinuousAt (fun q : ℝ × ℝ => (q.1, f (q.1, Y q) 2)) (t₀, 0) :=
    (continuous_fst.prodMk hz.continuous).continuousAt
  refine ⟨e, k, m, g, A, C, Y, ζ, he, by rw [← abs_mul_abs_self, hk, one_mul], hm, hg, hA, hC, hY,
    hζ, hg0, hg1, hY0, ?_, ?_⟩
  · filter_upwards [hn,
      (continuous_const.mul hC.continuous).continuousAt.eventually_const_lt (mul_self_pos.2 hC0),
      (VersalCusp.contDiff_slice hY).continuous.continuousAt.eventually_const_lt hY1,
      hfst.eventually (Metric.ball_mem_nhds _ hε),
      continuousAt_snd.eventually (Metric.ball_mem_nhds _ hδ)] with q h1 h2 h3 h4 h5
    simp only [hY0] at h4
    exact ⟨h2, h3, ((hζz _ h4).2.2 q.2 h5 (sub_self _)).symm, h1⟩
  · filter_upwards [Metric.ball_mem_nhds _ hε, (continuous_const.mul
      (VersalCusp.contDiff_slice hζ).continuous).continuousAt.eventually_const_lt hec] with q h1 h2
    exact ⟨sub_eq_zero.1 (hζz q h1).2.1, h2⟩

/-- A family of increasing functions takes the values near a given one in a given interval. -/
theorem exists_nhds_forall_exists_eq {Y : ℝ × ℝ → ℝ} (hY : Continuous Y) {δ : ℝ} (hδ : 0 < δ)
    (hmono : StrictMonoOn (fun y => Y (t₀, y)) (Icc (-δ) δ)) (hY0 : Y (t₀, 0) = x₀) :
    ∃ O ∈ 𝓝 x₀, ∀ᶠ t in 𝓝 t₀, ∀ x ∈ O, ∃ y ∈ Icc (-δ) δ, Y (t, y) = x := by
  have h1 : Y (t₀, -δ) < x₀ := hY0 ▸ hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, hδ.le⟩ (by linarith)
  have h2 : x₀ < Y (t₀, δ) := hY0 ▸ hmono ⟨by linarith, hδ.le⟩ ⟨by linarith, le_rfl⟩ hδ
  obtain ⟨a, ha1, ha2⟩ := exists_between h1
  obtain ⟨b, hb1, hb2⟩ := exists_between h2
  have hc (y : ℝ) : ContinuousAt (fun t => Y (t, y)) t₀ :=
    (hY.comp (continuous_id.prodMk continuous_const)).continuousAt
  refine ⟨Ioo a b, Ioo_mem_nhds ha2 hb1, ?_⟩
  filter_upwards [(hc (-δ)).eventually_lt_const ha1, (hc δ).eventually_const_lt hb2]
    with t h3 h4 x hx
  exact intermediate_value_Icc (by linarith)
    (hY.comp (continuous_const.prodMk continuous_id)).continuousOn
    ⟨(h3.trans hx.1).le, (hx.2.trans h4).le⟩

/-- A smooth function with a simple zero is a change of time near it. -/
theorem exists_isTimeChange {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : g t₀ = 0)
    (hg1 : deriv g t₀ ≠ 0) {S : Set ℝ} (hS : S ∈ 𝓝 t₀) : ∃ T ⊆ S, IsTimeChange g T t₀ := by
  have hc : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hmono : ∃ r > 0, StrictMonoOn g (Metric.ball t₀ r) ∨ StrictAntiOn g (Metric.ball t₀ r) := by
    rcases hg1.lt_or_gt with h | h
    · obtain ⟨r, hr, h1⟩ :=
        Metric.eventually_nhds_iff_ball.1 (hc.continuousAt.eventually_lt_const h)
      exact ⟨r, hr, Or.inr (strictAntiOn_of_deriv_neg (convex_ball _ _) hg.continuous.continuousOn
        fun t ht => h1 t (interior_subset ht))⟩
    · obtain ⟨r, hr, h1⟩ :=
        Metric.eventually_nhds_iff_ball.1 (hc.continuousAt.eventually_const_lt h)
      exact ⟨r, hr, Or.inl (strictMonoOn_of_deriv_pos (convex_ball _ _) hg.continuous.continuousOn
        fun t ht => h1 t (interior_subset ht))⟩
  obtain ⟨r, hr, hmono⟩ := hmono
  obtain ⟨r', hr', hS'⟩ := Metric.mem_nhds_iff.1 hS
  have h1 : Metric.ball t₀ (min r r') ⊆ Metric.ball t₀ r :=
    Metric.ball_subset_ball (min_le_left _ _)
  exact ⟨Metric.ball t₀ (min r r'), (Metric.ball_subset_ball (min_le_right _ _)).trans hS',
    Metric.isOpen_ball, Metric.mem_ball_self (lt_min hr hr'), hg.continuous.continuousOn,
    hmono.imp (fun h => h.mono h1) fun h => h.mono h1, hg0, hg1⟩

theorem strictMonoOn_stretchLine : StrictMonoOn stretchLine (Ioo (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun u hu => (hasDerivAt_stretchLine hu).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Ioo] at hu
  have h := one_sub_sq_pos hu
  rw [(hasDerivAt_stretchLine hu).deriv]
  positivity

/-- A change of time can be stretched. -/
theorem IsTimeChange.stretchLine {g : ℝ → ℝ} {T : Set ℝ} (h : IsTimeChange g T t₀) {c : ℝ}
    (hc : 0 < c) (hT : ∀ t ∈ T, g t / c ∈ Ioo (-1) 1) :
    IsTimeChange (fun t => stretchLine (g t / c)) T t₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h0 := hasDerivAt_stretchLine (u := g t₀ / c) (hT t₀ h2)
  have hd := h0.comp t₀ ((differentiableAt_of_deriv_ne_zero h6).hasDerivAt.div_const c)
  refine ⟨h1, h2, fun t ht =>
    (hasDerivAt_stretchLine (hT t ht)).continuousAt.comp_continuousWithinAt (f := fun t => g t / c)
      ((h3 t ht).div_const c), ?_, by simp [h5, SkeinsOnBranes.stretchLine], ?_⟩
  · refine h4.imp (fun h s hs t ht hst => ?_) fun h s hs t ht hst => ?_
    · exact strictMonoOn_stretchLine (hT s hs) (hT t ht) (div_lt_div_of_pos_right (h hs ht hst) hc)
    · exact strictMonoOn_stretchLine (hT t ht) (hT s hs) (div_lt_div_of_pos_right (h hs ht hst) hc)
  · refine ne_of_eq_of_ne hd.deriv (mul_ne_zero ?_ (div_ne_zero h6 hc.ne'))
    simp [h5]

/-- **A generic tangency to the third axis is the model.** -/
theorem exists_axialFamily_of_versal_cusp (hf : ContDiff ℝ ∞ f)
    (hF1 : deriv (fun x => f (t₀, x) 0) x₀ = 0) (hF2 : deriv^[2] (fun x => f (t₀, x) 0) x₀ ≠ 0)
    (hG1 : deriv (fun x => f (t₀, x) 1) x₀ = 0) (hG2 : deriv^[2] (fun x => f (t₀, x) 1) x₀ = 0)
    (hG3 : deriv^[3] (fun x => f (t₀, x) 1) x₀ ≠ 0)
    (hGt : deriv (fun t => deriv (fun x => f (t, x) 1) x₀) t₀ ≠ 0)
    (hh : deriv (fun x => f (t₀, x) 2) x₀ ≠ 0)
    (hsep : ∀ O ∈ 𝓝 x₀, ∀ᶠ q : ℝ × (Fin 3 → ℝ) in 𝓝 (t₀, f (t₀, x₀)),
      ∀ x, f (q.1, x) = q.2 → x ∈ O) {T₀ : Set ℝ} (hT₀ : T₀ ∈ 𝓝 t₀) :
    ∃ (e : ℝ) (T : Set ℝ) (g : ℝ → ℝ) (V : ℝ → Set (Fin 3 → ℝ))
      (ψ : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (θ : ℝ → ℝ → ℝ), (e = 1 ∨ e = -1) ∧ T ⊆ T₀ ∧
      IsTimeChange g T t₀ ∧ IsAxialFamily T V (fun _ => univ) ψ ∧ f (t₀, x₀) ∈ V t₀ ∧
      ∀ t ∈ T, ContDiff ℝ ∞ (θ t) ∧ (∀ y, 0 < deriv (θ t) y) ∧
        BijOn (θ t) univ {x | f (t, x) ∈ V t} ∧
          ∀ y, ψ t (f (t, θ t y)) = tangencyArc e (g t) y := by
  obtain ⟨e, k, m, g, A, C, Y, ζ, he, hk, hm, hg, hA, hC, hY, hζ, hg0, hg1, hY0, hn, hζn⟩ :=
    exists_unfolding_coordinates hf hF1 hF2 hG1 hG2 hG3 hGt hh
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  -- a box on which the normal form holds
  obtain ⟨δ, hδ, hδn⟩ := Metric.eventually_nhds_iff.1 hn
  have hbox {t y : ℝ} (ht : dist t t₀ < δ) (hy : |y| < δ) : dist (t, y) (t₀, 0) < δ := by
    rw [Prod.dist_eq, Real.dist_0_eq_abs]
    exact max_lt ht hy
  obtain ⟨O, hO, hOY⟩ := exists_nhds_forall_exists_eq (t₀ := t₀) (x₀ := x₀) hY.continuous
    (half_pos hδ) (strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hY.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn fun y hy => by
        rw [(VersalCusp.hasDerivAt_slice hY t₀ y).deriv]
        rw [interior_Icc] at hy
        exact (hδn (hbox (by rwa [dist_self])
          (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩))).2.1) hY0
  -- the first new coordinate, and the inverse of the change of coordinates
  let p : ℝ × ℝ → ℝ := fun q => 2 * k * (q.2 - m q.1)
  have hp : ContDiff ℝ ∞ p := contDiff_const.mul (contDiff_snd.sub (hm.comp contDiff_fst))
  let I : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun q =>
    ![m q.1 + k * q.2 0 / 2, A (q.1, q.2 0) + C (q.1, q.2 0) * q.2 1, f (q.1, Y (q.1, e * q.2 2)) 2]
  have hci (i : Fin 3) : Continuous fun q : ℝ × (Fin 3 → ℝ) => (q.1, q.2 i) :=
    continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
  have hI : Continuous I := by
    have h0 : Continuous fun q : ℝ × (Fin 3 → ℝ) => m q.1 + k * q.2 0 / 2 :=
      (hm.continuous.comp continuous_fst).add ((continuous_const.mul (hci 0).snd).div_const 2)
    have h1 : Continuous fun q : ℝ × (Fin 3 → ℝ) => A (q.1, q.2 0) + C (q.1, q.2 0) * q.2 1 :=
      (hA.continuous.comp (hci 0)).add ((hC.continuous.comp (hci 0)).mul (hci 1).snd)
    have h2 : Continuous fun q : ℝ × (Fin 3 → ℝ) => f (q.1, Y (q.1, e * q.2 2)) 2 :=
      (continuous_apply 2).comp (hf.continuous.comp (continuous_fst.prodMk (hY.continuous.comp
        (continuous_fst.prodMk (continuous_const.mul (hci 2).snd)))))
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [h0, h1, h2]
  have hf0 := (hδn (hbox (t := t₀) (y := 0) (by rwa [dist_self]) (by rwa [abs_zero]))).2.2
  simp only [hY0] at hf0
  have hI0 : I (t₀, 0) = f (t₀, x₀) := by
    funext i
    fin_cases i
    · simp [I, hf0.2.1]
    · simp [I, hf0.2.2]
    · simp [I, hY0]
  have hΩ : ∀ᶠ q : ℝ × (Fin 3 → ℝ) in 𝓝 (t₀, f (t₀, x₀)),
      0 < C (t₀, 0) * C (q.1, p (q.1, q.2 0)) ∧ (f (q.1, Y (q.1, ζ (q.1, q.2 2))) 2 = q.2 2 ∧
        0 < e * k * C (t₀, 0) * fderiv ℝ ζ (q.1, q.2 2) (0, 1)) ∧
          ∀ x, f (q.1, x) = q.2 → x ∈ O := by
    have h1 : Continuous fun q : ℝ × (Fin 3 → ℝ) => C (t₀, 0) * C (q.1, p (q.1, q.2 0)) :=
      continuous_const.mul (hC.continuous.comp (continuous_fst.prodMk (hp.continuous.comp (hci 0))))
    have h2 : p (t₀, f (t₀, x₀) 0) = 0 := by simp [p, hf0.2.1]
    filter_upwards [h1.continuousAt.eventually_const_lt
      (by simpa only [h2] using hn.self_of_nhds.1), (hci 2).continuousAt.eventually hζn,
      hsep O hO] with q h3 h4 h5
    exact ⟨h3, h4, h5⟩
  obtain ⟨Ω, hΩ, hΩo, hΩ0⟩ := eventually_nhds_iff.1 hΩ
  have hw : ∀ᶠ q : ℝ × (Fin 3 → ℝ) in 𝓝 (t₀, 0), (q.1, I q) ∈ Ω ∧
      0 < C (t₀, 0) * C (q.1, q.2 0) ∧
        ζ (q.1, f (q.1, Y (q.1, e * q.2 2)) 2) = e * q.2 2 := by
    have h1 : Tendsto (fun q : ℝ × (Fin 3 → ℝ) => (q.1, e * q.2 2)) (𝓝 (t₀, 0)) (𝓝 (t₀, 0)) := by
      simpa using (continuous_fst.prodMk (continuous_const.mul (hci 2).snd)).tendsto
        (t₀, (0 : Fin 3 → ℝ))
    filter_upwards [(continuous_fst.prodMk hI).continuousAt.preimage_mem_nhds
      (hΩo.mem_nhds (show (t₀, I (t₀, 0)) ∈ Ω by rwa [hI0])), (hci 0).continuousAt.eventually hn,
      h1.eventually hn] with q h2 h3 h4
    exact ⟨h2, h3.1, h4.2.2.1⟩
  obtain ⟨δ', hδ', hδw⟩ := Metric.eventually_nhds_iff.1 hw
  -- the scale and the times
  obtain ⟨ε, hε, hε1, hεδ, hεδ'⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε < δ ∧ 3 * ε < δ' :=
    ⟨min 1 (min δ (δ' / 3)) / 2, by positivity, by
      linarith [min_le_left 1 (min δ (δ' / 3))], by
      linarith [(min_le_right 1 (min δ (δ' / 3))).trans (min_le_left _ _)], by
      linarith [(min_le_right 1 (min δ (δ' / 3))).trans (min_le_right _ _)]⟩
  obtain ⟨T, hTS, hT⟩ := exists_isTimeChange hg hg0 hg1 (S := {t | t ∈ T₀ ∧ |g t| < ε ^ 2 ∧
      dist t t₀ < min δ δ' ∧ ∀ x ∈ O, ∃ y ∈ Icc (-(δ / 2)) (δ / 2), Y (t, y) = x}) (by
    have h1 : ∀ᶠ t in 𝓝 t₀, |g t| < ε ^ 2 :=
      hg.continuous.abs.continuousAt.eventually_lt_const (by simpa [hg0] using pow_pos hε 2)
    filter_upwards [hT₀, h1, Metric.ball_mem_nhds t₀ (lt_min hδ hδ'), hOY] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩)
  -- the change of coordinates, scaled
  have hn0 {r : ℝ} (h : 0 < C (t₀, 0) * r) : r ≠ 0 := fun h0 => by simp [h0] at h
  let n : ℝ × ℝ → ℝ := fun q => (3 * ε ^ 3 * C (q.1, p q))⁻¹
  let E : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun t => triangular (fun x => p (t, x) / ε ^ 2)
    (fun x => n (t, x)) (fun x => -A (t, p (t, x)) * n (t, x)) id fun x => e * ζ (t, x) / ε
  let V : ℝ → Set (Fin 3 → ℝ) := fun t => {v | (t, v) ∈ Ω ∧ E t v ∈ openCube}
  -- the inverse
  have hEI : ∀ t ∈ T, ∀ u ∈ openCube, (t, I (t, ![ε ^ 2 * u 0, 3 * ε ^ 3 * u 1, ε * u 2])) ∈ Ω ∧
      E t (I (t, ![ε ^ 2 * u 0, 3 * ε ^ 3 * u 1, ε * u 2])) = u := by
    intro t ht u hu
    set w : Fin 3 → ℝ := ![ε ^ 2 * u 0, 3 * ε ^ 3 * u 1, ε * u 2] with hw'
    have hd : dist (t, w) (t₀, 0) < δ' := by
      rw [Prod.dist_eq, dist_zero_right]
      refine max_lt ((hTS ht).2.2.1.trans_le (min_le_right _ _))
        ((pi_norm_lt_iff hδ').2 fun i => ?_)
      have h1 (r : ℝ) (hr : 0 < r) (hr' : r ≤ 3 * ε) (i : Fin 3) : |r * u i| < δ' := by
        rw [abs_mul, abs_of_pos hr]
        exact (mul_lt_of_lt_one_right hr (abs_lt.2 (hu i))).trans (hr'.trans_lt hεδ')
      fin_cases i
      · exact h1 _ (by positivity) (by nlinarith) 0
      · exact h1 _ (by positivity) (by nlinarith [mul_pos hε hε]) 1
      · exact h1 _ hε (by linarith) 2
    obtain ⟨h1, h2, h3⟩ := hδw hd
    refine ⟨h1, ?_⟩
    have hp0 : p (t, I (t, w) 0) = w 0 := by
      show 2 * k * (m t + k * w 0 / 2 - m t) = w 0
      linear_combination w 0 * hk
    have hC0 := hn0 h2
    funext i
    fin_cases i
    · show p (t, I (t, w) 0) / ε ^ 2 = u 0
      rw [hp0, div_eq_iff (pow_pos hε 2).ne', mul_comm]
      rfl
    · show n (t, I (t, w) 0) * (A (t, w 0) + C (t, w 0) * w 1) +
        -A (t, p (t, I (t, w) 0)) * n (t, I (t, w) 0) = u 1
      simp only [n, hp0]
      rw [show w 1 = 3 * ε ^ 3 * u 1 from rfl]
      field_simp
      ring
    · show e * ζ (t, f (t, Y (t, e * w 2)) 2) / ε = u 2
      rw [h3, ← mul_assoc, he2, one_mul, div_eq_iff hε.ne', mul_comm]
      rfl
  have hgT : ∀ t ∈ T, g t / ε ^ 2 ∈ Ioo (-1) 1 := fun t ht => by
    rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos (pow_pos hε 2), div_lt_one (pow_pos hε 2)]
    exact (hTS ht).2.1
  -- the arcs in the cube
  have harc : ∀ t ∈ T, ∀ y ∈ Ioo (-1) 1, f (t, Y (t, ε * y)) ∈ V t ∧
      E t (f (t, Y (t, ε * y))) = ![y ^ 2, y * (y ^ 2 + g t / ε ^ 2) / 3, e * y] := by
    intro t ht y hy
    set u : Fin 3 → ℝ := ![y ^ 2, y * (y ^ 2 + g t / ε ^ 2) / 3, e * y] with hu'
    have hy' : |ε * y| < δ := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_lt_of_lt_one_right hε (abs_lt.2 hy)).trans hεδ
    obtain ⟨-, -, -, h0, h1⟩ := hδn (hbox ((hTS ht).2.2.1.trans_le (min_le_left _ _)) hy')
    have hu : u ∈ openCube := by
      have h2 : y ^ 2 < 1 := by linarith [one_sub_sq_pos hy]
      have h3 : |y * (y ^ 2 + g t / ε ^ 2)| < 2 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_lt.2 hy).le).trans_lt
          (abs_lt.2 ⟨by linarith [(hgT t ht).1, sq_nonneg y], by linarith [(hgT t ht).2]⟩)
      have m0 : y ^ 2 ∈ Ioo (-1) 1 := ⟨by linarith [sq_nonneg y], h2⟩
      have m1 : y * (y ^ 2 + g t / ε ^ 2) / 3 ∈ Ioo (-1) 1 :=
        ⟨by linarith [(abs_lt.1 h3).1], by linarith [(abs_lt.1 h3).2]⟩
      have m2 : e * y ∈ Ioo (-1) 1 := by
        rcases he with rfl | rfl
        exacts [by rwa [one_mul], ⟨by linarith [hy.2], by linarith [hy.1]⟩]
      intro i
      fin_cases i
      exacts [m0, m1, m2]
    have hfI : f (t, Y (t, ε * y)) = I (t, ![ε ^ 2 * u 0, 3 * ε ^ 3 * u 1, ε * u 2]) := by
      funext i
      fin_cases i
      · refine h0.trans ?_
        show m t + k * (ε * y) ^ 2 / 2 = m t + k * (ε ^ 2 * y ^ 2) / 2
        ring
      · refine h1.trans ?_
        show _ = A (t, ε ^ 2 * y ^ 2) + C (t, ε ^ 2 * y ^ 2) *
          (3 * ε ^ 3 * (y * (y ^ 2 + g t / ε ^ 2) / 3))
        rw [mul_pow]
        field_simp
      · show f (t, Y (t, ε * y)) 2 = f (t, Y (t, e * (ε * (e * y)))) 2
        rw [show e * (ε * (e * y)) = e * e * (ε * y) by ring, he2, one_mul]
    obtain ⟨h2, h3⟩ := hEI t ht u hu
    rw [hfI, h3]
    exact ⟨⟨h2, by rwa [h3]⟩, rfl⟩
  have hE : IsAxialFamily T V (fun _ => openCube) E := by
    have hs {t : ℝ} {v : Fin 3 → ℝ} (hv : (t, v) ∈ Ω) : ContDiffAt ℝ ∞ n (t, v 0) := by
      have h1 := hn0 (hΩ _ hv).1
      exact (contDiffAt_const.mul (hC.comp (contDiff_fst.prodMk hp)).contDiffAt).inv
        (mul_ne_zero (by positivity) h1)
    have hs' {t : ℝ} {v : Fin 3 → ℝ} (hv : (t, v) ∈ Ω) :
        ContDiffAt ℝ ∞ (fun q => -A (q.1, p q) * n q) (t, v 0) :=
      (hA.comp (contDiff_fst.prodMk hp)).neg.contDiffAt.mul (hs hv)
    refine isAxialFamily_triangular (a := fun q => p q / ε ^ 2) (n := n)
      (m := fun q => -A (q.1, p q) * n q) (l := id) (c := fun q => e * ζ q / ε) ?_
      (fun t _ v hv => ⟨(hp.div_const _).contDiffAt, hs hv.1, hs' hv.1, contDiffAt_id,
        ((contDiff_const.mul hζ).div_const _).contDiffAt⟩)
      (fun t ht => ⟨fun v hv => hv.2, fun v hv v' hv' hvv => ?_, fun u hu => ?_⟩)
      fun t ht v hv => ?_
    · have h0 : ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) => p (q.1, q.2 0) / ε ^ 2) Ω :=
        ((hp.continuous.comp (hci 0)).div_const _).continuousOn
      have h1 : ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) => n (q.1, q.2 0) * q.2 1 +
          -A (q.1, p (q.1, q.2 0)) * n (q.1, q.2 0)) Ω := fun q hq =>
        have hc {K : ℝ × ℝ → ℝ} (hK : ContDiffAt ℝ ∞ K (q.1, q.2 0)) :
            ContinuousAt (fun q : ℝ × (Fin 3 → ℝ) => K (q.1, q.2 0)) q :=
          ContinuousAt.comp (f := fun q : ℝ × (Fin 3 → ℝ) => (q.1, q.2 0)) hK.continuousAt
            (hci 0).continuousAt
        (((hc (hs hq)).mul (hci 1).snd.continuousAt).add (hc (hs' hq))).continuousWithinAt
      have h2 : ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) => e * ζ (q.1, q.2 2) / ε) Ω :=
        ((continuous_const.mul (hζ.continuous.comp (hci 2))).div_const _).continuousOn
      have h3 : ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) => E q.1 q.2) Ω := by
        refine continuousOn_pi.2 fun i => ?_
        fin_cases i
        exacts [h0, h1, h2]
      exact (hT.1.preimage continuous_fst).inter (h3.isOpen_inter_preimage hΩo isOpen_openCube)
    · have h0 : p (t, v 0) / ε ^ 2 = p (t, v' 0) / ε ^ 2 := congrFun hvv 0
      have h1 : n (t, v 0) * v 1 + -A (t, p (t, v 0)) * n (t, v 0) =
        n (t, v' 0) * v' 1 + -A (t, p (t, v' 0)) * n (t, v' 0) := congrFun hvv 1
      have h2 : e * ζ (t, v 2) / ε = e * ζ (t, v' 2) / ε := congrFun hvv 2
      have e0 : v 0 = v' 0 := by
        have h3 := (div_left_inj' (pow_pos hε 2).ne').1 h0
        have h4 : k * k * (v 0 - v' 0) = 0 := by linear_combination k / 2 * h3
        rw [hk, one_mul] at h4
        exact sub_eq_zero.1 h4
      have e1 : v 1 = v' 1 := by
        rw [e0] at h1
        exact mul_left_cancel₀ (inv_ne_zero (mul_ne_zero (by positivity) (hn0 (hΩ _ hv'.1).1)))
          (add_right_cancel h1)
      have e2 : v 2 = v' 2 := by
        have h3 : ζ (t, v 2) = ζ (t, v' 2) := mul_left_cancel₀ (fun h => by simp [h] at he2)
          ((div_left_inj' hε.ne').1 h2)
        have h4 := (hΩ _ hv.1).2.1.1
        rw [h3] at h4
        exact h4.symm.trans (hΩ _ hv'.1).2.1.1
      funext i
      fin_cases i
      exacts [e0, e1, e2]
    · obtain ⟨h1, h2⟩ := hEI t ht u hu
      exact ⟨_, ⟨h1, by rwa [h2]⟩, h2⟩
    · have h1 := (hΩ _ hv.1).1
      have h2 := (hΩ _ hv.1).2.1.2
      have h3 : HasDerivAt (fun x => p (t, x) / ε ^ 2) (2 * k / ε ^ 2) (v 0) :=
        ((((hasDerivAt_id' (v 0)).sub_const (m t)).const_mul (2 * k)).div_const _).congr_deriv
          (by rw [mul_one])
      rw [h3.deriv, deriv_id,
        (((VersalCusp.hasDerivAt_slice hζ t (v 2)).const_mul e).div_const ε).deriv]
      have h4 := hn0 h1
      have h5 : C (t₀, 0) ≠ 0 := fun h => by simp [h] at h1
      refine (div_pos (mul_pos (show 0 < 2 / (3 * ε ^ 6) by positivity) (mul_pos h2 h1))
        (pow_pos h1 2)).trans_eq ?_
      simp only [n]
      field_simp
  have hθ : ∀ t ∈ T, ∀ y, stretchCube (g t / ε ^ 2) (E t (f (t, Y (t, ε * shrinkRoot y)))) =
      tangencyArc e (stretchLine (g t / ε ^ 2)) y := fun t ht y => by
    rw [(harc t ht _ (shrinkRoot_mem y)).2, stretchCube_arc he (hgT t ht) (shrinkRoot_mem y),
      stretchRoot_shrinkRoot]
  refine ⟨e, T, fun t => stretchLine (g t / ε ^ 2), V, fun t => stretchCube (g t / ε ^ 2) ∘ E t,
    fun t y => Y (t, ε * shrinkRoot y), he, fun t ht => (hTS ht).1,
    hT.stretchLine (pow_pos hε 2) hgT,
    hE.comp (isAxialFamily_stretchCube hT.1 (hg.div_const _) hgT), ?_, fun t ht =>
      ⟨?_, fun y => ?_, ⟨fun y _ => (harc t ht _ (shrinkRoot_mem y)).1, fun y _ y' _ hy => ?_,
        fun x hx => ?_⟩, hθ t ht⟩⟩
  · have h1 := (harc t₀ hT.2.1 0 ⟨by norm_num, by norm_num⟩).1
    rwa [mul_zero, hY0] at h1
  · exact hY.comp (contDiff_const.prodMk (contDiff_const.mul contDiff_shrinkRoot))
  · have hy : |ε * shrinkRoot y| < δ := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_lt_of_lt_one_right hε (abs_lt.2 (shrinkRoot_mem y))).trans hεδ
    have h1 := (hδn (hbox ((hTS ht).2.2.1.trans_le (min_le_left _ _)) hy)).2.1
    have h2 := HasDerivAt.comp (h := fun y => ε * shrinkRoot y) y
      (VersalCusp.hasDerivAt_slice hY t (ε * shrinkRoot y))
      ((contDiff_shrinkRoot.differentiable (by simp) y).hasDerivAt.const_mul ε)
    exact (mul_pos h1 (mul_pos hε (deriv_shrinkRoot_pos y))).trans_eq h2.deriv.symm
  · have h1 := (hθ t ht y).symm.trans
      ((congrArg (fun x => stretchCube (g t / ε ^ 2) (E t (f (t, x)))) hy).trans (hθ t ht y'))
    exact mul_left_cancel₀ (fun h => by simp [h] at he2) (congrFun h1 2)
  · obtain ⟨y, hy, rfl⟩ := (hTS ht).2.2.2 x ((hΩ _ hx.1).2.2 x rfl)
    have h1 : ζ (t, f (t, Y (t, y)) 2) = y :=
      (hδn (hbox ((hTS ht).2.2.1.trans_le (min_le_left _ _))
        (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩))).2.2.1
    have h2 : e * ζ (t, f (t, Y (t, y)) 2) / ε ∈ Ioo (-1) 1 := hx.2 2
    rw [h1, mul_div_assoc] at h2
    have h3 : y / ε ∈ Ioo (-1) 1 := by
      rcases he with rfl | rfl
      exacts [by rwa [one_mul] at h2, ⟨by linarith [h2.2], by linarith [h2.1]⟩]
    refine ⟨stretchRoot (y / ε), mem_univ _, ?_⟩
    show Y (t, ε * shrinkRoot (stretchRoot (y / ε))) = Y (t, y)
    rw [bijOn_stretchRoot.injOn (shrinkRoot_mem _) h3 (stretchRoot_shrinkRoot _),
      mul_div_cancel₀ _ hε.ne']

end SkeinsOnBranes
