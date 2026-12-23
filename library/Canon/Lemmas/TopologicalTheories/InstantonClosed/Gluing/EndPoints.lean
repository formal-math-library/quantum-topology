/-
Half-lines of solutions in temporal gauge as curves in a space of continuous paths.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndsSeparate
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalStable
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedFrame

/-!
# Half-lines in temporal gauge

Solutions whose corrections carry weights which grow linearly at both ends have time components
which decay at one rate, locally uniformly in the length of the neck.  So their transforms to the
temporal gauge, each time in its frame, depend continuously on the length, for compact
convergence.  Far out the half-line is injective once it is so at short distances: two lengths
far apart would make the trajectory nearly periodic, and it tends to its end without being
constant.

* `FarTopology.InstantonClosed.tendsto_deriv_of_temporalGauge`: the gauge is one at `-∞` with its
  derivatives.
* `FarTopology.InstantonClosed.norm_weighted_le`,
  `FarTopology.InstantonClosed.norm_weighted_sub_le`: the decay.
* `FarTopology.InstantonClosed.continuousOn_temporalPoints`: continuity.
* `FarTopology.InstantonClosed.exists_injOn_Ici`: injectivity far out.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

section Weights

/-- A weight which grows linearly towards `-∞` times one which grows linearly towards `+∞` from
the time `h` decays at both ends, at the price `exp (δ h)`. -/
theorem exp_neg_weights_le {φ₀ φ₁ : ℝ → ℝ} {δ C : ℝ} (hδ : 0 ≤ δ)
    (h₀ : ∀ s, 0 ≤ φ₀ s ∧ -δ * s - C ≤ φ₀ s) (h₁ : ∀ s, 0 ≤ φ₁ s ∧ δ * s - C ≤ φ₁ s) {h : ℝ}
    (hh : 0 ≤ h) (s : ℝ) :
    Real.exp (-(φ₀ s + φ₁ (s - h))) ≤ Real.exp (C + δ * h) * Real.exp (-δ * |s|) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := h₀ s
  have := h₁ (s - h)
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    linarith
  · rw [abs_of_nonpos hs]
    nlinarith [mul_nonneg hδ hh]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A weighted value decays at both ends. -/
theorem norm_weighted_le {φ₀ φ₁ : ℝ → ℝ} {δ C : ℝ} (hδ : 0 ≤ δ)
    (h₀ : ∀ s, 0 ≤ φ₀ s ∧ -δ * s - C ≤ φ₀ s) (h₁ : ∀ s, 0 ≤ φ₁ s ∧ δ * s - C ≤ φ₁ s) {h : ℝ}
    (hh : 0 ≤ h) {N : ℝ} {x : X} (hx : ‖x‖ ≤ N) (s : ℝ) :
    ‖Real.exp (-(φ₀ s + φ₁ (s - h))) • x‖ ≤
      Real.exp (C + δ * h) * N * Real.exp (-δ * |s|) := by
  rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_right_comm]
  exact mul_le_mul (exp_neg_weights_le hδ h₀ h₁ hh s) hx (norm_nonneg _) (by positivity)

/-- Weighted values for two times `h`, `h'` differ, in the weighted supremum, as the values and
the times do. -/
theorem norm_weighted_sub_le {φ₀ φ₁ d₁ : ℝ → ℝ} {δ C D : ℝ} (hδ : 0 ≤ δ)
    (h₀ : ∀ s, 0 ≤ φ₀ s ∧ -δ * s - C ≤ φ₀ s) (h₁ : ∀ s, 0 ≤ φ₁ s ∧ δ * s - C ≤ φ₁ s)
    (hd : ∀ s, HasDerivAt φ₁ (d₁ s) s ∧ |d₁ s| ≤ D) {h h' H : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hH : h ≤ H) (hH' : h' ≤ H) {N E : ℝ} {x x' : X} (hx : ‖x‖ ≤ N) (hxx : ‖x - x'‖ ≤ E) (s : ℝ) :
    ‖Real.exp (-(φ₀ s + φ₁ (s - h))) • x - Real.exp (-(φ₀ s + φ₁ (s - h'))) • x'‖ ≤
      Real.exp (C + δ * H) * (E + D * |h - h'| * N) * Real.exp (-δ * |s|) := by
  have hw : ∀ r, 0 ≤ r → r ≤ H →
      Real.exp (-(φ₀ s + φ₁ (s - r))) ≤ Real.exp (C + δ * H) * Real.exp (-δ * |s|) :=
    fun r h0 h1 => (exp_neg_weights_le hδ h₀ h₁ h0 s).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le)
  have hmv : |Real.exp (-(φ₀ s + φ₁ (s - h))) - Real.exp (-(φ₀ s + φ₁ (s - h')))| ≤
      D * (Real.exp (C + δ * H) * Real.exp (-δ * |s|)) * |h - h'| := by
    have hm := (convex_uIcc h h').norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => Real.exp (-(φ₀ s + φ₁ (s - r))))
      (f' := fun r => Real.exp (-(φ₀ s + φ₁ (s - r))) * d₁ (s - r))
      (C := D * (Real.exp (C + δ * H) * Real.exp (-δ * |s|)))
      (fun r _ => by
        have h1 := (((hd (s - r)).1.comp r ((hasDerivAt_id r).const_sub s)).const_add (φ₀ s)).neg
        exact (h1.exp.congr_deriv (by simp)).hasDerivWithinAt)
      (fun r hr => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, mul_comm D]
        exact mul_le_mul (hw r ((le_min hh hh').trans hr.1) (hr.2.trans (max_le hH hH')))
          (hd _).2 (abs_nonneg _) (by positivity))
      right_mem_uIcc left_mem_uIcc
    simpa [Real.norm_eq_abs] using hm
  have hN : 0 ≤ N := (norm_nonneg _).trans hx
  have hsplit : Real.exp (-(φ₀ s + φ₁ (s - h))) • x - Real.exp (-(φ₀ s + φ₁ (s - h'))) • x' =
      Real.exp (-(φ₀ s + φ₁ (s - h'))) • (x - x') +
        (Real.exp (-(φ₀ s + φ₁ (s - h))) - Real.exp (-(φ₀ s + φ₁ (s - h')))) • x := by
    module
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul (hw h' hh' hH') hxx (norm_nonneg _) (by positivity))
    (mul_le_mul hmv hx (norm_nonneg _) ((abs_nonneg _).trans hmv))).trans (le_of_eq ?_)
  ring

end Weights

section Periodic

variable {Y : Type*} [MetricSpace Y]

/-- A path which nearly agrees, on half-lines bounded above, with its translates by amounts
bounded below by a positive one is the constant of its limit at `-∞`. -/
theorem eq_of_almost_periodic {p : ℝ → Y} {q : Y} {η : ℝ} (hη : 0 < η) {d : ℕ → ℝ}
    (hd : ∀ n, η ≤ d n) (hq : Tendsto p atBot (𝓝 q))
    (hp : ∀ K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ≤ K, t + d n ≤ K → dist (p t) (p (t + d n)) ≤ ε)
    (t : ℝ) : p t = q := by
  refine eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg)
  obtain ⟨s₀, hs₀⟩ := eventually_atBot.1
    (hq.eventually (Metric.closedBall_mem_nhds q (half_pos hε)))
  obtain ⟨m, hm⟩ := exists_nat_ge ((t - s₀) / η)
  obtain ⟨n, hn⟩ := (hp t (ε / (2 * (m + 1))) (by positivity)).exists
  have hstep : ∀ j : ℕ, dist (p t) (p (t - j * d n)) ≤ j * (ε / (2 * (m + 1))) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have h0 : 0 ≤ (j : ℝ) * d n := mul_nonneg (Nat.cast_nonneg j) (hη.le.trans (hd n))
      have h1 := hn (t - (j + 1 : ℕ) * d n) (by push_cast; linarith [hη.le.trans (hd n)])
        (by push_cast; linarith)
      rw [show t - ((j + 1 : ℕ) : ℝ) * d n + d n = t - j * d n by push_cast; ring] at h1
      refine (dist_triangle _ (p (t - j * d n)) _).trans ?_
      rw [dist_comm (p (t - j * d n))]
      push_cast at h1 ⊢
      linarith
  have hfar := Metric.mem_closedBall.1 (hs₀ (t - m * d n) (by
    rw [div_le_iff₀ hη] at hm
    nlinarith [hd n, Nat.cast_nonneg (α := ℝ) m]))
  have hsum : (m : ℝ) * (ε / (2 * (m + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  linarith [dist_triangle (p t) (p (t - m * d n)) q, hstep m]

end Periodic

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [CompactSpace M]

/-- **The gauge to the temporal gauge is one at `-∞` with its derivatives**: the solution of
`∂u/∂t = -γ u` with limit one is the gauge of `exists_temporalGauge`. -/
theorem tendsto_deriv_of_temporalGauge {γ u : ℝ → M → ℍ[ℝ]} (hγ : IsSmoothFamily γ)
    (hre : ∀ t x, (γ t x).re = 0) {δ : ℝ} (hδ : 0 < δ)
    (hγb : ∀ n, IsFamilyBounded e univ (fun t => Real.exp (-δ * |t|)) n γ)
    (hud : ∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t)
    (h1 : ∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) (a : Fin 3) (x : M) :
    Tendsto (fun t => e.deriv a (u t) x) atBot (𝓝 0) := by
  obtain ⟨v, g, hv, hvg, -, hvd, hvm, -⟩ := exists_temporalGauge (e := e) hγ hre hδ hγb
  have hexp : Tendsto (fun t : ℝ => Real.exp (-δ * |t|)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_abs_atBot_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hδ))
  have hv1 : ∀ y, Tendsto (fun t => v t y) atBot (𝓝 1) := fun y => by
    obtain ⟨C, -, hC⟩ := hvm 0
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (eventually_of_mem (Iic_mem_atBot (0 : ℝ)) fun t ht => hC t ht y)
      (by simpa using hexp.const_mul C))
  have huv : ∀ t y, u t y = v t y := fun t y => by
    have hc := fun s => star_mul_eq_zero_time (c := fun r => -γ r y) (fun r => by simp [hre])
      (hvd · y) (hud · y) s
    have hlim : star (v 0 y) * u 0 y = 1 := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun s => (hc s).symm)
      (by simpa using ((continuous_star.tendsto _).comp (hv1 y)).mul (h1 y))
    have h := congrArg (v t y * ·) ((hc t).trans hlim)
    simpa [← mul_assoc, mul_star_of_mem_gaugeGroup (hvg t) y] using h
  obtain ⟨C, -, hC⟩ := (hvm 1).2.2 a
  refine squeeze_zero_norm' (eventually_of_mem (Iic_mem_atBot (0 : ℝ)) fun t ht => ?_)
    (by simpa using hexp.const_mul C)
  have hd := hC t ht x
  simp only [familyFrameDeriv, sub_eq_add_neg] at hd
  rw [e.deriv_fun_add a ((contMDiff_slice hv t x).mdifferentiableAt (by simp))
    mdifferentiableAt_const, deriv_of_const, add_zero] at hd
  simpa only [show u t = v t from funext (huv t), neg_mul] using hd

omit [CompactSpace M] in
/-- In another frame two transforms differ as in the first one, up to the entries of the
transition times the differences of the transforms of zero. -/
theorem norm_gaugeTransform_sub_le_of_transition {f : OrientedFrame o} {p p' : M → ℍ[ℝ]}
    {B B' : Form M} {x : M} {D D₀ Λ : ℝ} (hΛ : ∀ a c, |e.transition f x a c| ≤ Λ)
    (h : ∀ a, ‖gaugeTransform e p B a x - gaugeTransform e p' B' a x‖ ≤ D)
    (h0 : ∀ a, ‖gaugeTransform e p 0 a x - gaugeTransform e p' 0 a x‖ ≤ D₀) (a : Fin 3) :
    ‖gaugeTransform f p B a x - gaugeTransform f p' B' a x‖ ≤ D + (1 + 3 * Λ) * D₀ := by
  have key : ∀ (q : M → ℍ[ℝ]) (C : Form M), gaugeTransform f q C a x =
      gaugeTransform e q C a x - gaugeTransform e q 0 a x +
        ∑ c, e.transition f x a c • gaugeTransform e q 0 c x := fun q C => by
    simp [gaugeTransform, deriv_eq_sum_transition e f, Finset.mul_sum]
  rw [key, key]
  have hsum : ‖∑ c, e.transition f x a c • gaugeTransform e p 0 c x -
      ∑ c, e.transition f x a c • gaugeTransform e p' 0 c x‖ ≤ 3 * Λ * D₀ := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ => Λ * D₀) fun c _ => ?_).trans_eq (by simp; ring))
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hΛ a c) (h0 c) (norm_nonneg _) ((abs_nonneg _).trans (hΛ a c))
  rw [add_sub_add_comm, sub_sub_sub_comm]
  refine (norm_add_le _ _).trans ?_
  linarith [norm_sub_le (gaugeTransform e p B a x - gaugeTransform e p' B' a x)
    (gaugeTransform e p 0 a x - gaugeTransform e p' 0 a x), h a, h0 a]

omit [CompactSpace M] in
/-- **A half-line in temporal gauge is continuous.**  Let the points be the transforms of paths
to the temporal gauge, in frames with bounded transition, and near each length let the paths move
at a bounded speed and the time components and their derivatives in the weighted supremum too.
Then the points depend continuously on the length. -/
theorem continuousOn_temporalPoints {X : Set C(ℝ × M, Fin 3 → ℍ[ℝ])} {δ Λ : ℝ} (hδ : 0 < δ)
    (F : ℝ → OrientedFrame o) (hΛ : ∀ t a c x, |e.transition (F t) x a c| ≤ Λ) {s : Set ℝ}
    (E : ℝ → X) (B : ℝ → ℝ → Form M) (γ u : ℝ → ℝ → M → ℍ[ℝ])
    (hE : ∀ T ∈ s, ∀ t x i, (E T).1 (t, x) i = gaugeTransform (F t) (u T t) (B T t) i x)
    (hγ : ∀ T ∈ s, IsSmoothFamily (γ T) ∧ ∀ t x, (γ T t x).re = 0)
    (hu : ∀ T ∈ s, IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun r => u T r x) (-γ T t x * u T t x) t) ∧
      (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
      ∀ a x, Tendsto (fun t => e.deriv a (u T t) x) atBot (𝓝 0))
    (hloc : ∀ T₁ ∈ s, ∃ L, 0 ≤ L ∧ ∀ᶠ T in 𝓝[s] T₁, ∀ t x,
      ‖γ T t x - γ T₁ t x‖ ≤ L * |T - T₁| * Real.exp (-δ * |t|) ∧
      ∀ a, ‖e.deriv a (γ T t) x‖ ≤ L * Real.exp (-δ * |t|) ∧
        ‖e.deriv a (γ T t) x - e.deriv a (γ T₁ t) x‖ ≤ L * |T - T₁| * Real.exp (-δ * |t|) ∧
        ‖B T₁ t a x‖ ≤ L ∧ ‖B T t a x - B T₁ t a x‖ ≤ L * |T - T₁|) :
    ContinuousOn E s := by
  intro T₁ hT₁
  obtain ⟨L, hL, hev⟩ := hloc T₁ hT₁
  have hev₁ := hev.self_of_nhdsWithin hT₁
  obtain ⟨C, hC, hstab⟩ := exists_norm_temporalGauge_sub_le (M := M) (o := o) (e := e) hδ hL
  have hb : ∀ᶠ T in 𝓝[s] T₁, ∀ t x i, ‖(E T).1 (t, x) i - (E T₁).1 (t, x) i‖ ≤
      (L + C * L * (1 + 3 * L + (1 + 3 * |Λ|))) * |T - T₁| := by
    filter_upwards [hev, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds T₁ one_pos)] with T h hT h1 t x i
    have hD : |T - T₁| ≤ 1 := by simpa [Real.dist_eq] using h1
    rw [hE T hT, hE T₁ hT₁]
    have hst := fun (B B' : ℝ → Form M) => hstab (γ T) (γ T₁) (u T) (u T₁) B B' (L * |T - T₁|)
      (hγ T hT).1 (hγ T₁ hT₁).1 (hu T hT).1 (hu T₁ hT₁).1 (hγ T hT).2 (hγ T₁ hT₁).2 (hu T hT).2.1
      (hu T₁ hT₁).2.1 (hu T hT).2.2.1 (hu T₁ hT₁).2.2.1 (hu T hT).2.2.2.1 (hu T₁ hT₁).2.2.2.1
      (hu T hT).2.2.2.2 (hu T₁ hT₁).2.2.2.2 (fun a t x => ((h t x).2 a).1)
      (fun a t x => ((hev₁ t x).2 a).1) (fun t x => (h t x).1)
      (fun a t x => ((h t x).2 a).2.1) t
    have hBn : ∀ a, ‖B T t a x‖ ≤ 2 * L := fun a => by
      have h2 := norm_le_insert' (B T t a x) (B T₁ t a x)
      nlinarith [((h t x).2 a).2.2.1, ((h t x).2 a).2.2.2]
    refine (norm_gaugeTransform_sub_le_of_transition (e := e)
      (fun a c => (hΛ t a c x).trans (le_abs_self Λ))
      (D := L * |T - T₁| + C * (L * |T - T₁|) * (1 + 3 * L)) (D₀ := C * (L * |T - T₁|))
      (fun a => (hst (B T) (B T₁) a x).trans (add_le_add ((h t x).2 a).2.2.2
        (mul_le_mul_of_nonneg_left (by linarith [hBn a, ((h t x).2 a).2.2.1]) (by positivity))))
      (fun a => (hst 0 0 a x).trans_eq (by simp)) i).trans_eq (by ring)
  refine tendsto_subtype_rng.2 (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
    fun K _ => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
  have h0 : Tendsto (fun T => (L + C * L * (1 + 3 * L + (1 + 3 * |Λ|))) * |T - T₁|) (𝓝[s] T₁)
      (𝓝 0) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using ((tendsto_id.sub_const T₁).abs.const_mul
      (L + C * L * (1 + 3 * L + (1 + 3 * |Λ|))) : Tendsto _ (𝓝 T₁) _)
  filter_upwards [hb, h0.eventually (gt_mem_nhds hε)] with T h hsmall p _
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) hsmall
  exact h p.1 p.2 i

variable {f : OrientedFrame o}

/-- **The half-line is injective far out.**  Let it be so at distances up to `η`, and let it have
far out, in the times moved by `κ T` and bounded above, read in the direction `σ`, uniformly the
classes of a path which tends at `-∞` to a class without being constant. -/
theorem exists_injOn_Ici {X : Set C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hX : ∀ F ∈ X, ∀ t, IsConnection (pathForm F t)) (E : ℝ → X) {κ η T₀ : ℝ} (σ : ℝ) (hκ : κ ≠ 0)
    (hη : 0 < η) (hshort : ∀ T, T₀ ≤ T → ∀ T', T < T' → T' ≤ T + η → E T ≠ E T')
    {p : ℝ → SeparationQuotient (GaugeSpace f)} {q : SeparationQuotient (GaugeSpace f)}
    (hq : Tendsto p atBot (𝓝 q)) (hne : ∃ t, p t ≠ q)
    (hE : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
      (GaugeSpace.point (e := f) (pathForm (E T).1 (σ * (t + κ * T))) (hX _ (E T).2 _)) (p t) ≤ ε) :
    ∃ T₁, InjOn E (Ici T₁) := by
  by_contra hcon
  push Not at hcon
  have hpair : ∀ n : ℕ, ∃ a ≥ (n : ℝ), ∃ b ≥ (n : ℝ), E a = E b ∧ |κ| * η ≤ κ * a - κ * b := by
    intro n
    obtain ⟨a, ha, b, hb, hab, hne'⟩ : ∃ a ∈ Ici (max T₀ n), ∃ b ∈ Ici (max T₀ n),
        E a = E b ∧ a ≠ b := by
      have h := hcon (max T₀ n)
      unfold InjOn at h
      push Not at h
      exact h
    obtain ⟨a, ha, b, hb, hab, hlt⟩ : ∃ a ≥ max T₀ n, ∃ b ≥ max T₀ n, E a = E b ∧ a < b := by
      rcases hne'.lt_or_gt with h | h
      · exact ⟨a, ha, b, hb, hab, h⟩
      · exact ⟨b, hb, a, ha, hab.symm, h⟩
    have hfar : η ≤ b - a := le_of_lt (lt_of_not_ge fun h =>
      hshort a ((le_max_left _ _).trans ha) b hlt (by linarith) hab)
    rcases hκ.lt_or_gt with h | h
    · exact ⟨a, (le_max_right _ _).trans ha, b, (le_max_right _ _).trans hb, hab, by
        rw [abs_of_neg h]; nlinarith⟩
    · exact ⟨b, (le_max_right _ _).trans hb, a, (le_max_right _ _).trans ha, hab.symm, by
        rw [abs_of_pos h]; nlinarith⟩
  choose a ha b hb hab hd using hpair
  have hat : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_natCast_atTop_atTop
  have hbt : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_natCast_atTop_atTop
  obtain ⟨t, ht⟩ := hne
  refine ht (eq_of_almost_periodic (η := |κ| * η) (by positivity) hd hq (fun K ε hε => ?_) t)
  filter_upwards [hat.eventually (hE K (ε / 2) (half_pos hε)),
    hbt.eventually (hE K (ε / 2) (half_pos hε))] with n hn hn' r hr hrd
  have h1 := hn r hr
  have h2 := hn' _ hrd
  have hpt : GaugeSpace.point (e := f)
      (pathForm (E (b n)).1 (σ * (r + (κ * a n - κ * b n) + κ * b n)))
      (hX _ (E (b n)).2 _) =
      GaugeSpace.point (e := f) (pathForm (E (a n)).1 (σ * (r + κ * a n))) (hX _ (E (a n)).2 _) :=
    by
    simp only [hab n, show r + (κ * a n - κ * b n) + κ * b n = r + κ * a n by ring]
  rw [hpt] at h2
  linarith [dist_triangle_left (p r) (p (r + (κ * a n - κ * b n)))
    (GaugeSpace.point (e := f) (pathForm (E (a n)).1 (σ * (r + κ * a n))) (hX _ (E (a n)).2 _))]

end FarTopology.InstantonClosed

end
