/-
The continuation of a solution of the flow equation across a time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Limit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SmoothFamilyJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GradientFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.UniformDecay
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Continuation across a time

Let a solution of a flow equation `A' = X t A` be given on an interval without the time `t₀`,
with bounded derivatives in time and along the frame of every order, and with one and the same
limit from the two sides.  On each side every derivative has a limit.  Comparing the solution with the polynomial
path of the limits of order at most `j` shows that the limit of order `j + 1` is the derivative of
order `j` of the vector field along that path, so by induction the two sides agree in every order
and the continuation is a smooth solution.

## Main results

* `FarTopology.InstantonClosed.IsFlowField`: the fields `X`; that of a perturbation is one.
* `FarTopology.InstantonClosed.exists_side_limits`: the limits from one side.
* `FarTopology.InstantonClosed.side_limit_succ_eq`: the recursion for them.
* `FarTopology.InstantonClosed.exists_smooth_continuation_field`: the continuation;
  `exists_smooth_continuation` for the flow equation of a perturbation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

section OneSided

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A bounded derivative on a convex set gives a limit at a point of its closure. -/
theorem exists_limit_of_bounded_deriv [CompleteSpace V] {S : Set ℝ} (hS : Convex ℝ S) {t₀ : ℝ}
    (ht₀ : t₀ ∈ closure S) {g g' : ℝ → V} {C : ℝ} (hg : ∀ t ∈ S, HasDerivAt g (g' t) t)
    (hC : ∀ t ∈ S, ‖g' t‖ ≤ C) :
    ∃ l, Tendsto g (𝓝[S] t₀) (𝓝 l) ∧ ∀ t ∈ S, ‖g t - l‖ ≤ C * |t - t₀| := by
  have hlip : ∀ s ∈ S, ∀ t ∈ S, ‖g t - g s‖ ≤ C * ‖t - s‖ := fun s hs t ht =>
    hS.norm_image_sub_le_of_norm_hasDerivWithin_le (fun q hq => (hg q hq).hasDerivWithinAt) hC hs ht
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 ht₀
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (hu 0))
  have hcau : CauchySeq fun n => g (u n) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (ε / (C + 1)) (by positivity)
    refine ⟨N, fun m hm k hk => ?_⟩
    rw [dist_eq_norm]
    calc ‖g (u m) - g (u k)‖ ≤ C * ‖u m - u k‖ := hlip _ (hu k) _ (hu m)
      _ ≤ C * (ε / (C + 1)) := by
          rw [← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hN m hm k hk).le hC0
      _ < ε := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
          nlinarith
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcau
  have hb : ∀ t ∈ S, ‖g t - l‖ ≤ C * |t - t₀| := fun t ht =>
    le_of_tendsto_of_tendsto' (hl.const_sub (g t)).norm
      ((hlim.const_sub t).norm.const_mul C) fun n => hlip _ (hu n) t ht
  refine ⟨l, tendsto_iff_norm_sub_tendsto_zero.2 ?_, hb⟩
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (eventually_nhdsWithin_of_forall hb) ?_
  have h : Tendsto (fun t => C * |t - t₀|) (𝓝 t₀) (𝓝 (C * |t₀ - t₀|)) :=
    ((continuous_id.sub continuous_const).abs.const_mul C).tendsto t₀
  simpa using h.mono_left nhdsWithin_le_nhds

/-- **One sided Taylor estimate**: if the derivatives up to order `n` tend to zero and the next is
bounded by `B`, the function is at most `B` times the power `n + 1` of the distance. -/
theorem norm_le_pow_of_tendsto_zero [CompleteSpace V] {S : Set ℝ} (hS : Convex ℝ S) {t₀ : ℝ}
    (ht₀ : t₀ ∈ closure S) {B : ℝ} :
    ∀ (n : ℕ) {D : ℕ → ℝ → V}, (∀ m ≤ n, ∀ t ∈ S, HasDerivAt (D m) (D (m + 1) t) t) →
      (∀ m ≤ n, Tendsto (D m) (𝓝[S] t₀) (𝓝 0)) → (∀ t ∈ S, ‖D (n + 1) t‖ ≤ B) →
        ∀ t ∈ S, ‖D 0 t‖ ≤ B * |t - t₀| ^ (n + 1) := by
  have := mem_closure_iff_nhdsWithin_neBot.1 ht₀
  intro n
  induction n with
  | zero =>
    intro D hd h0 hB t ht
    obtain ⟨l, hl, hb⟩ := exists_limit_of_bounded_deriv hS ht₀ (hd 0 le_rfl) hB
    obtain rfl : l = 0 := tendsto_nhds_unique hl (h0 0 le_rfl)
    simp only [zero_add, pow_one]
    simpa using hb t ht
  | succ n ih =>
    intro D hd h0 hB t ht
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t ht)
    have h1 := ih (D := fun m => D (m + 1)) (fun m hm => hd (m + 1) (Nat.succ_le_succ hm))
      (fun m hm => h0 (m + 1) (Nat.succ_le_succ hm)) hB
    have hev : ∀ᶠ s in 𝓝[S] t₀,
        ‖D 0 t - D 0 s‖ ≤ B * max |t - t₀| |s - t₀| ^ (n + 1) * ‖t - s‖ :=
      eventually_nhdsWithin_of_forall fun s hs =>
        (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun q hq => (hd 0 n.succ.zero_le q
            (hS.ordConnected.uIcc_subset hs ht hq)).hasDerivWithinAt)
          (fun q hq => (h1 q (hS.ordConnected.uIcc_subset hs ht hq)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by
              rcases mem_uIcc.1 hq with h | h
              · rw [max_comm]; exact abs_le_max_abs_abs (by linarith [h.1]) (by linarith [h.2])
              · exact abs_le_max_abs_abs (by linarith [h.1]) (by linarith [h.2])) _) hB0))
          left_mem_uIcc right_mem_uIcc
    have hl : Tendsto (fun s => B * max |t - t₀| |s - t₀| ^ (n + 1) * ‖t - s‖) (𝓝[S] t₀)
        (𝓝 (B * max |t - t₀| |t₀ - t₀| ^ (n + 1) * ‖t - t₀‖)) :=
      (((continuous_const.max ((continuous_id.sub continuous_const).abs)).pow _).const_mul B
        |>.mul (continuous_const.sub continuous_id).norm).tendsto t₀ |>.mono_left nhdsWithin_le_nhds
    refine (le_of_tendsto_of_tendsto (by
      simpa using ((h0 0 (Nat.zero_le _)).const_sub (D 0 t)).norm)
      hl hev).trans_eq ?_
    simp [pow_succ, mul_assoc]

omit [NormedSpace ℝ V] in
/-- The monomials `h ^ k / k!` differentiate into each other. -/
theorem hasDerivAt_taylorMonomial (t₀ : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (s - t₀) ^ (k + 1) / (k + 1).factorial)
      ((t - t₀) ^ k / k.factorial) t := by
  refine ((((hasDerivAt_id t).sub_const t₀).fun_pow (k + 1)).div_const _).congr_deriv ?_
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  simp

/-- The Taylor sums differentiate into each other. -/
theorem hasDerivAt_taylorSum (c : ℕ → V) (t₀ : ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (fun s => ∑ k ∈ Finset.range (N + 1), ((s - t₀) ^ k / k.factorial) • c k)
      (∑ k ∈ Finset.range N, ((t - t₀) ^ k / k.factorial) • c (k + 1)) t := by
  simp only [Finset.sum_range_succ' _ N, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_smul]
  exact (HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_taylorMonomial t₀ k t).smul_const (c (k + 1))).add_const (c 0)

/-- The limits of the derivatives of a function that vanishes to order `n + 1` vanish up to the
order `n`. -/
theorem eq_zero_of_norm_le_pow [CompleteSpace V] {S : Set ℝ} (hS : Convex ℝ S) {t₀ : ℝ}
    (ht₀ : t₀ ∈ closure S) (hne : t₀ ∉ S) {n : ℕ} {D : ℕ → ℝ → V} {e : ℕ → V} {B K : ℝ}
    (hd : ∀ m ≤ n, ∀ t ∈ S, HasDerivAt (D m) (D (m + 1) t) t)
    (hb : ∀ m ≤ n + 1, ∀ t ∈ S, ‖D m t‖ ≤ B)
    (hlim : ∀ m ≤ n, Tendsto (D m) (𝓝[S] t₀) (𝓝 (e m)))
    (hK : ∀ t ∈ S, ‖D 0 t‖ ≤ K * |t - t₀| ^ (n + 1)) : ∀ m ≤ n, e m = 0 := by
  have := mem_closure_iff_nhdsWithin_neBot.1 ht₀
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    set P : ℕ → ℝ → V := fun i t =>
      if i ≤ m then ((t - t₀) ^ (m - i) / (m - i).factorial) • e m else 0 with hP
    have hPd : ∀ i, ∀ t : ℝ, HasDerivAt (P i) (P (i + 1) t) t := fun i t => by
      rcases lt_trichotomy i m with h | h | h
      · obtain ⟨k, hk⟩ : ∃ k, m - i = k + 1 := ⟨m - i - 1, by omega⟩
        simp only [hP, h.le, if_true, Nat.succ_le_iff.2 h, hk,
          show m - (i + 1) = k by omega]
        exact (hasDerivAt_taylorMonomial t₀ k t).smul_const _
      · subst h
        simp only [hP, le_rfl, if_true, Nat.not_succ_le_self, if_false, Nat.sub_self, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
        exact hasDerivAt_const t _
      · simp only [hP, h.not_ge, if_false, (h.trans (Nat.lt_succ_self i)).not_ge]
        exact hasDerivAt_const t 0
    have hPl : ∀ i ≤ m, Tendsto (P i) (𝓝[S] t₀) (𝓝 (e i)) := fun i hi => by
      have hc : Continuous (P i) := continuous_iff_continuousAt.2 fun t => (hPd i t).continuousAt
      have h := (hc.tendsto t₀).mono_left (nhdsWithin_le_nhds (s := S))
      rcases hi.eq_or_lt with rfl | hlt
      · simp [hP]
      · rw [ih i hlt (hi.trans hm)]
        simpa [hP, hi, zero_pow (Nat.sub_ne_zero_of_lt hlt)] using h
    have hD := norm_le_pow_of_tendsto_zero hS ht₀ (B := B) m (D := fun i t => D i t - P i t)
      (fun i hi t ht => (hd i (hi.trans hm) t ht).sub (hPd i t))
      (fun i hi => by simpa using (hlim i (hi.trans hm)).sub (hPl i hi))
      (fun t ht => by simpa [hP] using hb (m + 1) (Nat.succ_le_succ hm) t ht)
    have hle : ∀ t ∈ S, ‖e m‖ / m.factorial ≤ B * |t - t₀| + K * |t - t₀| ^ (n + 1 - m) := by
      intro t ht
      have hpos : 0 < |t - t₀| ^ m :=
        pow_pos (abs_pos.2 (sub_ne_zero.2 fun h : t = t₀ => hne (h ▸ ht))) m
      refine le_of_mul_le_mul_left ?_ hpos
      have h1 := norm_le_norm_add_norm_sub' (P 0 t) (D 0 t)
      have h2 := hD t ht
      rw [norm_sub_rev] at h2
      have h3 : ‖P 0 t‖ = |t - t₀| ^ m * (‖e m‖ / m.factorial) := by
        simp only [hP, Nat.zero_le, if_true, Nat.sub_zero, norm_smul, norm_div, norm_pow,
          Real.norm_eq_abs, Nat.abs_cast]
        ring
      calc |t - t₀| ^ m * (‖e m‖ / m.factorial) = ‖P 0 t‖ := h3.symm
        _ ≤ K * |t - t₀| ^ (n + 1) + B * |t - t₀| ^ (m + 1) := h1.trans (add_le_add (hK t ht) h2)
        _ = _ := by
          conv_lhs => rw [← Nat.add_sub_cancel' (show m ≤ n + 1 by omega), pow_add]
          ring
    have h0 : Tendsto (fun t => B * |t - t₀| + K * |t - t₀| ^ (n + 1 - m)) (𝓝[S] t₀) (𝓝 0) := by
      have h : Tendsto (fun t => B * |t - t₀| + K * |t - t₀| ^ (n + 1 - m)) (𝓝 t₀)
          (𝓝 (B * |t₀ - t₀| + K * |t₀ - t₀| ^ (n + 1 - m))) :=
        (((continuous_id.sub continuous_const).abs.const_mul B).add
          (((continuous_id.sub continuous_const).abs.pow _).const_mul K)).tendsto t₀
      simpa [zero_pow (show n + 1 - m ≠ 0 by omega)] using h.mono_left nhdsWithin_le_nhds
    have := le_of_tendsto_of_tendsto tendsto_const_nhds h0 (eventually_nhdsWithin_of_forall hle)
    have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.2 m.factorial_pos
    rw [div_le_iff₀ hfac, zero_mul] at this
    exact norm_le_zero_iff.1 this

end OneSided

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth path of connections on an open set of times agrees near each of them with one on the
whole line. -/
theorem exists_smooth_model {S : Set ℝ} (hS : IsOpen S) {t : ℝ} (ht : t ∈ S) {A : ℝ → Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      (S ×ˢ univ))
    (hA' : ∀ s ∈ S, IsConnection (A s)) :
    ∃ Ã : ℝ → Form M, IsSmoothPath Ã ∧ (∀ s, IsConnection (Ã s)) ∧
      ∀ᶠ s in 𝓝 t, Ã s = A s := by
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hS t ht
  let χ : ContDiffBump t := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set σ : ℝ → ℝ := fun s => t + χ s * (s - t)
  have hσS : ∀ s, σ s ∈ S := fun s => hεS <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul]
    rcases lt_or_ge |s - t| (ε / 2) with h | h
    · exact ((mul_le_of_le_one_left (abs_nonneg _)
        (by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one)).trans_lt
        (h.trans (half_lt_self hε)))
    · rw [χ.zero_of_le_dist (by rwa [Real.dist_eq])]
      simpa using hε
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const))
  refine ⟨fun s => A (σ s), fun i => ?_, fun s => hA' _ (hσS s), ?_⟩
  · exact (hA i).comp_contMDiff ((hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
      fun p => ⟨hσS p.1, trivial⟩
  · filter_upwards [Metric.closedBall_mem_nhds t (show 0 < ε / 4 by positivity)] with s hs
    simp [σ, χ.one_of_mem_closedBall hs]

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Paths that agree near a time have the same velocities of all orders near it. -/
theorem eventually_formVelocity_iterate_eq {A B : ℝ → Form M} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, B s = A s) (k : ℕ) :
    ∀ᶠ s in 𝓝 t, formVelocity^[k] B s = formVelocity^[k] A s := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    filter_upwards [eventually_eventually_nhds.2 ih] with s hs
    exact funext fun i => funext fun x =>
      Filter.EventuallyEq.deriv_eq (hs.mono fun r hr => congrFun (congrFun hr i) x)

variable (e : OrientedFrame o)

/-- The derivatives in time and along the frame of a smooth path on an open set of times. -/
theorem hasDerivAt_iterate_on {S : Set ℝ} (hS : IsOpen S) {A : ℝ → Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      (S ×ˢ univ))
    (hA' : ∀ s ∈ S, IsConnection (A s)) (k : ℕ) {t : ℝ} (ht : t ∈ S) :
    IsConnection (formVelocity^[k] A t) ∧
      ∀ (w : List (Fin 3)) (i : Fin 3) (x : M),
        HasDerivAt (fun s => e.iteratedDeriv w (formVelocity^[k] A s i) x)
            (e.iteratedDeriv w (formVelocity^[k + 1] A t i) x) t ∧
          ContinuousAt (fun p : ℝ × M => e.iteratedDeriv w (formVelocity^[k] A p.1 i) p.2)
            (t, x) := by
  obtain ⟨Ã, hÃ, hÃ', heq⟩ := exists_smooth_model hS ht hA hA'
  have hk := eventually_formVelocity_iterate_eq heq k
  have hsm := isSmoothPath_formVelocity_iterate hÃ k
  refine ⟨?_, fun w i x => ⟨?_, ?_⟩⟩
  · rw [← hk.self_of_nhds]
    clear hk hsm
    induction k with
    | zero => exact hÃ' t
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact isConnection_formVelocity (isSmoothPath_formVelocity_iterate hÃ k)
        (fun s => by
          clear ih
          induction k generalizing s with
          | zero => exact hÃ' s
          | succ k ihk =>
            rw [Function.iterate_succ_apply']
            exact isConnection_formVelocity (isSmoothPath_formVelocity_iterate hÃ k) ihk s) t
  · rw [← (eventually_formVelocity_iterate_eq heq (k + 1)).self_of_nhds]
    have h := hasDerivAt_iteratedDeriv_family e (hsm i) w t x
    rw [Function.iterate_succ_apply']
    exact h.congr_of_eventuallyEq (hk.mono fun s hs => by simp only [hs])
  · refine ((contMDiff_iteratedDeriv_family e (hsm i) w).continuous.continuousAt).congr ?_
    exact (continuousAt_fst (p := (t, x))).eventually hk |>.mono fun p hp => by
      simp only [hp]

/-- A field of a flow equation in the frame `e`, possibly depending on the time: it is smooth
along paths that are polynomial in time, locally in time Lipschitz for the supremum with one
derivative at a point, and covariant under time independent gauge transformations. -/
structure IsFlowField (X : ℝ → Form M → Form M) : Prop where
  /-- The field is smooth along polynomial paths. -/
  smooth_taylor : ∀ (N : ℕ) (L : ℕ → Form M), (∀ k, IsConnection (L k)) → ∀ (t₀ : ℝ) i x,
    ContDiff ℝ ∞ fun s => X s (∑ k ∈ Finset.range N, ((s - t₀) ^ k / k.factorial) • L k) i x
  /-- It is Lipschitz near each time. -/
  lipschitz : ∀ (t₀ ρ : ℝ) (i : Fin 3) (x : M) (R : ℝ), ∃ K : ℝ, ∀ (t : ℝ) (A B : Form M) (ε : ℝ),
    |t - t₀| ≤ ρ → IsConnection A → IsConnection B → 0 < ε → (∀ a y, ‖A a y - B a y‖ ≤ ε) →
      (∀ b a, ‖e.deriv b (A a) x - e.deriv b (B a) x‖ ≤ ε) → (∀ a, ‖A a x‖ ≤ R) →
        (∀ a, ‖B a x‖ ≤ R) → ‖X t A i x - X t B i x‖ ≤ K * ε
  /-- It is gauge covariant. -/
  covariant : ∀ (t : ℝ) (A : Form M) (g : M → ℍ[ℝ]), IsConnection A → g ∈ gaugeGroup M →
    X t (gaugeTransform e g A) = fun a x => star (g x) * X t A a x * g x

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- Pointwise limits of all derivatives along the frame of a bounded sequence are the derivatives
of a smooth function. -/
theorem exists_contMDiff_of_limits {f : ℕ → M → ℍ[ℝ]}
    (hf : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f n))
    (hb : ∀ w : List (Fin 3), ∃ C, ∀ n x, ‖e.iteratedDeriv w (f n) x‖ ≤ C)
    {l : List (Fin 3) → M → ℍ[ℝ]}
    (hlim : ∀ w x, Tendsto (fun n => e.iteratedDeriv w (f n) x) atTop (𝓝 (l w x))) :
    ∃ F : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ F ∧ ∀ w x, e.iteratedDeriv w F x = l w x := by
  choose B hB using hb
  obtain ⟨φ, F, hφ, hF, htend⟩ := exists_subseq_tendsto_jetNorm e.isFrame hf fun k => by
    obtain ⟨K, -, hK⟩ := exists_jetNorm_iteratedDeriv_le e B k []
    exact ⟨K, fun n => hK _ (hf n) fun w x => hB w n x⟩
  obtain ⟨D, hD0, hD⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  refine ⟨F, hF, fun w x => tendsto_nhds_unique ?_ ((hlim w x).comp hφ.tendsto_atTop)⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hw : ∀ (v : List (Fin 3)) (m : ℕ) (g : M → ℍ[ℝ]),
      jetNorm e.toFun m (e.iteratedDeriv v g) ≤ jetNorm e.toFun (m + v.length) g := by
    intro v
    induction v with
    | nil => exact fun m g => le_rfl
    | cons a v ih =>
      refine fun m g => (jetNorm_frameDeriv_le m _ a).trans ((ih (m + 1) g).trans_eq ?_)
      rw [List.length_cons, add_right_comm, add_assoc]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa using (htend (2 + w.length)).const_mul D)
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f (φ n) - F) := (hf _).sub hF
  have h : e.iteratedDeriv w (f (φ n)) x =
      e.iteratedDeriv w (f (φ n) - F) x + e.iteratedDeriv w F x := by
    have h := congrFun (iteratedDeriv_add e w hs hF) x
    simp only [Pi.sub_apply, sub_add_cancel] at h
    exact h
  rw [Function.comp_apply, h, add_sub_cancel_right]
  exact (hD _ (e.contMDiff_iteratedDeriv w hs) x).trans (mul_le_mul_of_nonneg_left (hw w 2 _) hD0)

/-- **The limits from one side**: each is a connection, approached at most linearly. -/
theorem exists_side_limits {S : Set ℝ} (hS : IsOpen S) (hSc : Convex ℝ S) {t₀ : ℝ}
    (ht₀ : t₀ ∈ closure S) {A : ℝ → Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      (S ×ˢ univ))
    (hA' : ∀ t ∈ S, IsConnection (A t)) {C : ℕ → List (Fin 3) → ℝ}
    (hC : ∀ k w, ∀ t ∈ S, ∀ i x, ‖e.iteratedDeriv w (formVelocity^[k] A t i) x‖ ≤ C k w) :
    ∃ L : ℕ → Form M, ∀ k, IsConnection (L k) ∧ ∀ w i x,
      Tendsto (fun t => e.iteratedDeriv w (formVelocity^[k] A t i) x) (𝓝[S] t₀)
          (𝓝 (e.iteratedDeriv w (L k i) x)) ∧
        ∀ t ∈ S, ‖e.iteratedDeriv w (formVelocity^[k] A t i) x - e.iteratedDeriv w (L k i) x‖ ≤
          C (k + 1) w * |t - t₀| := by
  have := mem_closure_iff_nhdsWithin_neBot.1 ht₀
  have hj := fun k t (ht : t ∈ S) => hasDerivAt_iterate_on e hS hA hA' k ht
  choose l hl hlb using fun k w i x => exists_limit_of_bounded_deriv hSc ht₀
    (g := fun t => e.iteratedDeriv w (formVelocity^[k] A t i) x)
    (fun t ht => ((hj k t ht).2 w i x).1) (fun t ht => hC (k + 1) w t ht i x)
  obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.1 ht₀
  have hu' : Tendsto u atTop (𝓝[S] t₀) := tendsto_nhdsWithin_iff.2 ⟨hulim, .of_forall hu⟩
  choose F hF hFd using fun k i => exists_contMDiff_of_limits e
    (f := fun n => formVelocity^[k] A (u n) i) (fun n => ((hj k _ (hu n)).1 i).1)
    (fun w => ⟨C k w, fun n x => hC k w _ (hu n) i x⟩) (l := fun w x => l k w i x)
    fun w x => (hl k w i x).comp hu'
  refine ⟨F, fun k => ⟨fun i => ⟨hF k i, fun x => ?_⟩, fun w i x => ?_⟩⟩
  · have h : Tendsto (fun n => formVelocity^[k] A (u n) i x) atTop (𝓝 (F k i x)) := by
      rw [show F k i x = l k [] i x from hFd k i [] x]
      exact (hl k [] i x).comp hu'
    exact tendsto_nhds_unique ((Quaternion.continuous_re.tendsto _).comp h)
      (tendsto_const_nhds.congr fun n => (((hj k _ (hu n)).1 i).2 x).symm)
  · rw [hFd]
    exact ⟨hl k w i x, hlb k w i x⟩

variable {e} {P : PerturbationFamily e} {π : P.Element} {X : ℝ → Form M → Form M}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The vector field is Lipschitz for the supremum with one derivative, at each point. -/
theorem exists_norm_vectorField_sub_le (i : Fin 3) (x : M) (R : ℝ) :
    ∃ K : ℝ, ∀ (A B : Form M) (ε : ℝ), IsConnection A → IsConnection B → 0 < ε →
      (∀ a y, ‖A a y - B a y‖ ≤ ε) → (∀ b a, ‖e.deriv b (A a) x - e.deriv b (B a) x‖ ≤ ε) →
      (∀ a, ‖A a x‖ ≤ R) → (∀ a, ‖B a x‖ ≤ R) →
        ‖vectorField P π A i x - vectorField P π B i x‖ ≤ K * ε := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradient_sub_le_sup P
  set c := fun k => Manifold.structureFunction e.isFrame (i + 1) (i + 2) k x
  refine ⟨2 + (∑ k, |c k|) + 4 * R + K * P.norm π, fun A B ε hA hB hε h0 h1 hRA hRB => ?_⟩
  have hg := hK π B (A + (-1 : ℝ) • B) ε hB (hA.add (hB.smul _)) hε
    (fun a y => by simpa [← sub_eq_add_neg] using h0 a y) i x
  rw [show B + (A + (-1 : ℝ) • B) = A by module] at hg
  have hmul : ∀ a b, ‖A a x * A b x - B a x * B b x‖ ≤ 2 * R * ε := fun a b => by
    rw [show A a x * A b x - B a x * B b x =
      (A a x - B a x) * A b x + B a x * (A b x - B b x) by rw [sub_mul, mul_sub]; abel]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    have hR : 0 ≤ R := (norm_nonneg _).trans (hRA a)
    nlinarith [mul_le_mul (h0 a x) (hRA b) (norm_nonneg _) hε.le,
      mul_le_mul (hRB a) (h0 b x) (norm_nonneg _) hR]
  have hsum : ‖∑ k, c k • A k x - ∑ k, c k • B k x‖ ≤ (∑ k, |c k|) * ε := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h0 k x) (abs_nonneg _)
  simp only [vectorField, Pi.add_apply, starCurvature, Ring.lie_def]
  calc _ = ‖(e.deriv (i + 1) (A (i + 2)) x - e.deriv (i + 1) (B (i + 2)) x) -
        (e.deriv (i + 2) (A (i + 1)) x - e.deriv (i + 2) (B (i + 1)) x) -
        (∑ k, c k • A k x - ∑ k, c k • B k x) +
        ((A (i + 1) x * A (i + 2) x - B (i + 1) x * B (i + 2) x) -
          (A (i + 2) x * A (i + 1) x - B (i + 2) x * B (i + 1) x)) +
        (P.gradient π A i x - P.gradient π B i x)‖ := by congr 1; abel
    _ ≤ (ε + ε + (∑ k, |c k|) * ε) + (2 * R * ε + 2 * R * ε) + K * P.norm π * ε :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (h1 _ _) (h1 _ _))) hsum))
          ((norm_sub_le _ _).trans (add_le_add (hmul _ _) (hmul _ _))))) hg)
    _ = _ := by ring

omit [T2Space M] [ConnectedSpace M] in
/-- The vector field along a polynomial path is smooth in time at each point. -/
theorem contDiff_vectorField_taylor {N : ℕ} {L : ℕ → Form M} (hL : ∀ k, IsConnection (L k))
    (t₀ : ℝ) (i : Fin 3) (x : M) :
    ContDiff ℝ ∞ fun s => vectorField P π
      (∑ k ∈ Finset.range N, ((s - t₀) ^ k / k.factorial) • L k) i x := by
  set p : ℝ → Form M := fun s => ∑ k ∈ Finset.range N, ((s - t₀) ^ k / k.factorial) • L k
  have hc : ∀ k : ℕ, ContDiff ℝ ∞ fun s : ℝ => (s - t₀) ^ k / k.factorial := fun k =>
    ((contDiff_id.sub contDiff_const).pow k).div_const _
  have hp : IsSmoothPath p := fun a => by
    simp only [p, Finset.sum_apply, Pi.smul_apply]
    refine (ContMDiff.sum (t := Finset.range N) fun k _ =>
      ((hc k).contMDiff.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (N := M))).smul
        ((hL k a).1.comp contMDiff_snd)).congr fun q => ?_
    simp
  have hg := ((contDiff_gradient_family P π (A := 0) (b := fun k : Fin N => L k)
    (fun a => ⟨contMDiff_const, fun _ => Quaternion.re_zero⟩) (fun k => hL k) i x).comp
      (contDiff_pi.2 fun k : Fin N => hc k))
  have h := (contDiff_time (isSmoothPath_starCurvature e hp i) x).add hg
  convert h using 1
  funext s
  simp only [p, vectorField, Pi.add_apply, Function.comp_apply, zero_add,
    Fin.sum_univ_eq_sum_range (fun k => ((s - t₀) ^ k / k.factorial) • L k)]

omit [T2Space M] [ConnectedSpace M] in
variable (P π) in
/-- The vector field of a perturbation is a field of a flow equation. -/
theorem isFlowField_vectorField : IsFlowField e fun _ => vectorField P π where
  smooth_taylor _ _ hL t₀ i x := contDiff_vectorField_taylor hL t₀ i x
  lipschitz _ _ i x R :=
    let ⟨K, hK⟩ := exists_norm_vectorField_sub_le (P := P) (π := π) i x R
    ⟨K, fun _ A B ε _ => hK A B ε⟩
  covariant _ A g hA hg := funext fun a => funext fun x => by
    simp only [vectorField, Pi.add_apply]
    rw [starCurvature_gaugeTransform e hg hA, P.gradient_gaugeTransform π hg hA]
    simp [mul_add, add_mul]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- **The recursion for the limits from one side**: that of order `j + 1` is the derivative of
order `j` of the field along the polynomial path of the lower ones. -/
theorem side_limit_succ_eq (hX : IsFlowField e X) {S : Set ℝ} (hS : IsOpen S) (hSc : Convex ℝ S) {t₀ ρ : ℝ}
    (ht₀ : t₀ ∈ closure S) (hne : t₀ ∉ S) (hρ : ∀ t ∈ S, |t - t₀| ≤ ρ) {A : ℝ → Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      (S ×ˢ univ))
    (hA' : ∀ t ∈ S, IsConnection (A t))
    (hflow : ∀ t ∈ S, formVelocity A t = X t (A t)) {C : ℕ → List (Fin 3) → ℝ}
    (hC : ∀ k w, ∀ t ∈ S, ∀ i x, ‖e.iteratedDeriv w (formVelocity^[k] A t i) x‖ ≤ C k w)
    {L : ℕ → Form M} (hL : ∀ k, IsConnection (L k))
    (hlim : ∀ k w i x, Tendsto (fun t => e.iteratedDeriv w (formVelocity^[k] A t i) x)
      (𝓝[S] t₀) (𝓝 (e.iteratedDeriv w (L k i) x))) (j : ℕ) (i : Fin 3) (x : M) :
    L (j + 1) i x = _root_.iteratedDeriv j (fun s => X s
      (∑ k ∈ Finset.range (j + 1), ((s - t₀) ^ k / k.factorial) • L k) i x) t₀ := by
  set p : ℝ → Form M := fun s => ∑ k ∈ Finset.range (j + 1), ((s - t₀) ^ k / k.factorial) • L k
  set q : ℝ → ℍ[ℝ] := fun s => X s (p s) i x
  have hq : ContDiff ℝ ∞ q := hX.smooth_taylor _ L hL t₀ i x
  have hj := fun k t (ht : t ∈ S) => hasDerivAt_iterate_on e hS hA hA' k ht
  have hp : ∀ s, IsConnection (p s) := fun s =>
    Finset.sum_induction _ IsConnection (fun B B' h h' => h.add h')
      (fun a => ⟨contMDiff_const, fun _ => Quaternion.re_zero⟩) fun k _ => (hL k).smul _
  -- the path is close to the polynomial one
  have hpd : ∀ (w : List (Fin 3)) (s : ℝ) a y, e.iteratedDeriv w (p s a) y =
      ∑ k ∈ Finset.range (j + 1), ((s - t₀) ^ k / k.factorial) • e.iteratedDeriv w (L k a) y := by
    intro w s a y
    have key : ∀ N : ℕ, ∀ z, e.iteratedDeriv w
        ((∑ k ∈ Finset.range N, ((s - t₀) ^ k / k.factorial) • L k) a) z =
        ∑ k ∈ Finset.range N, ((s - t₀) ^ k / k.factorial) • e.iteratedDeriv w (L k a) z := by
      intro N z
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, Pi.zero_apply]
        have h := congrFun (e.iteratedDeriv_const_smul w (0 : ℝ) ((hL 0 a).1)) z
        rw [zero_smul] at h
        rwa [Pi.smul_apply, zero_smul] at h
      | succ N ihN =>
        have h1 : IsConnection (∑ k ∈ Finset.range N, ((s - t₀) ^ k / k.factorial) • L k) :=
          Finset.sum_induction _ IsConnection (fun B B' h h' => h.add h')
            (fun a => ⟨contMDiff_const, fun _ => Quaternion.re_zero⟩) fun k _ => (hL k).smul _
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Pi.add_apply, Pi.add_def,
          iteratedDeriv_add e w (h1 a).1 ((hL N).smul _ a).1]
        simp only [ihN]
        rw [Pi.smul_apply,
          e.iteratedDeriv_const_smul w _ (hL N a).1, Pi.smul_apply]
    exact key _ y
  have hclose : ∀ w a y, ∀ t ∈ S,
      ‖e.iteratedDeriv w (A t a) y - e.iteratedDeriv w (p t a) y‖ ≤
        C (j + 1) w * |t - t₀| ^ (j + 1) := by
    intro w a y t ht
    have h := norm_le_pow_of_tendsto_zero hSc ht₀ (B := C (j + 1) w) j
      (D := fun m s => e.iteratedDeriv w (formVelocity^[m] A s a) y -
        ∑ k ∈ Finset.range (j + 1 - m),
          ((s - t₀) ^ k / k.factorial) • e.iteratedDeriv w (L (m + k) a) y) ?_ ?_ ?_ t ht
    · simpa [hpd] using h
    · intro m hm s hs
      refine (((hj m s hs).2 w a y).1).sub ?_
      rw [show j + 1 - m = j - m + 1 by omega, show j + 1 - (m + 1) = j - m by omega]
      refine (hasDerivAt_taylorSum (fun k => e.iteratedDeriv w (L (m + k) a) y) t₀ (j - m) s
        ).congr_deriv (Finset.sum_congr rfl fun k _ => ?_)
      rw [show m + (k + 1) = m + 1 + k by omega]
    · intro m hm
      have hs : Tendsto (fun s => ∑ k ∈ Finset.range (j + 1 - m),
          ((s - t₀) ^ k / k.factorial) • e.iteratedDeriv w (L (m + k) a) y) (𝓝[S] t₀)
          (𝓝 (e.iteratedDeriv w (L m a) y)) := by
        rw [show j + 1 - m = j - m + 1 by omega]
        have hc := (hasDerivAt_taylorSum (fun k => e.iteratedDeriv w (L (m + k) a) y) t₀ (j - m)
          t₀).continuousAt.tendsto
        simp only [Finset.sum_range_succ', sub_self, zero_pow (Nat.succ_ne_zero _), zero_div,
          zero_smul, Finset.sum_const_zero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one,
          div_one, one_smul, add_zero] at hc ⊢
        exact hc.mono_left nhdsWithin_le_nhds
      simpa using (hlim m w a y).sub hs
    · intro s hs
      simpa using hC (j + 1) w s hs a y
  have hρ0 : ∀ t ∈ S, |t - t₀| ^ (j + 1) ≤ ρ ^ (j + 1) := fun t ht =>
    pow_le_pow_left₀ (abs_nonneg _) (hρ t ht) _
  set B₁ := |C (j + 1) []| + (∑ b, |C (j + 1) [b]|) + 1
  have hB₁ : ∀ w, (w = [] ∨ ∃ b, w = [b]) → C (j + 1) w ≤ B₁ := by
    have := fun b => Finset.single_le_sum (f := fun b => |C (j + 1) [b]|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
    have h0 : 0 ≤ ∑ b, |C (j + 1) [b]| := Finset.sum_nonneg fun b _ => abs_nonneg _
    rintro w (rfl | ⟨b, rfl⟩)
    · linarith [le_abs_self (C (j + 1) [])]
    · linarith [this b, le_abs_self (C (j + 1) [b]), abs_nonneg (C (j + 1) [])]
  have hB₁0 : 0 < B₁ := by positivity
  obtain ⟨K, hK⟩ := hX.lipschitz t₀ ρ i x (C 0 [] + B₁ * ρ ^ (j + 1))
  -- the velocities of the two vanish to the order `j + 1`
  obtain ⟨Q, hQ⟩ : ∃ Q, ∀ m ≤ j + 1, ∀ t ∈ S, ‖_root_.iteratedDeriv m q t‖ ≤ Q := by
    choose Q hQ using fun m : ℕ =>
      (isCompact_Icc (a := t₀ - ρ) (b := t₀ + ρ)).exists_bound_of_continuousOn
      (hq.continuous_iteratedDeriv m (by exact_mod_cast le_top)).continuousOn
    refine ⟨∑ m ∈ Finset.range (j + 2), |Q m|, fun m hm t ht => ((hQ m t ?_).trans
      (le_abs_self _)).trans (Finset.single_le_sum (f := fun m => |Q m|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))⟩
    obtain ⟨h1, h2⟩ := abs_le.1 (hρ t ht)
    exact ⟨by linarith, by linarith⟩
  have he := eq_zero_of_norm_le_pow hSc ht₀ hne (n := j)
    (D := fun m t => formVelocity^[m + 1] A t i x - _root_.iteratedDeriv m q t)
    (e := fun m => L (m + 1) i x - _root_.iteratedDeriv m q t₀)
    (B := (∑ m ∈ Finset.range (j + 3), |C m []|) + Q) (K := K * B₁) ?_ ?_ ?_ ?_ j le_rfl
  · exact sub_eq_zero.1 he
  · intro m _ t ht
    refine ((((hj (m + 1) t ht).2 [] i x).1)).sub ?_
    rw [show _root_.iteratedDeriv (m + 1) q = _root_.deriv (_root_.iteratedDeriv m q) from
      iteratedDeriv_succ]
    exact ((hq.differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_top m))
      t).hasDerivAt
  · intro m hm t ht
    refine (norm_sub_le _ _).trans (add_le_add (((hC (m + 1) [] t ht i x).trans
      (le_abs_self _)).trans ?_) (hQ m hm t ht))
    exact Finset.single_le_sum (f := fun m => |C m []|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  · exact fun m _ => (hlim (m + 1) [] i x).sub
      (((hq.continuous_iteratedDeriv m (by exact_mod_cast le_top)).tendsto t₀).mono_left
        nhdsWithin_le_nhds)
  · intro t ht
    have hε : 0 < B₁ * |t - t₀| ^ (j + 1) :=
      mul_pos hB₁0 (pow_pos (abs_pos.2 (sub_ne_zero.2 fun h : t = t₀ => hne (h ▸ ht))) _)
    have h0 : ∀ a y, ‖A t a y - p t a y‖ ≤ B₁ * |t - t₀| ^ (j + 1) := fun a y =>
      (hclose [] a y t ht).trans (mul_le_mul_of_nonneg_right (hB₁ _ (Or.inl rfl)) (by positivity))
    have hflow' : formVelocity^[1] A t i x = X t (A t) i x :=
      congrFun (congrFun (hflow t ht) i) x
    rw [zero_add, hflow', iteratedDeriv_zero]
    refine (hK t _ _ _ (hρ t ht) (hA' t ht) (hp t) hε h0 (fun b a => (hclose [b] a x t ht).trans
      (mul_le_mul_of_nonneg_right (hB₁ _ (Or.inr ⟨b, rfl⟩)) (by positivity)))
      (fun a => (hC 0 [] t ht a x).trans (le_add_of_nonneg_right ?_)) fun a => ?_).trans_eq
        (by ring)
    · exact mul_nonneg hB₁0.le ((abs_nonneg _).trans (hρ t ht) |> fun h => pow_nonneg h _)
    · refine (norm_le_norm_add_norm_sub' (p t a x) (A t a x)).trans
        (add_le_add (hC 0 [] t ht a x) ?_)
      rw [norm_sub_rev]
      exact (h0 a x).trans (mul_le_mul_of_nonneg_left (hρ0 t ht) hB₁0.le)

/-- **Continuation across a time.**  A solution on an interval without the time `t₀`, with bounded
derivatives of every order and the limit `β` at `t₀` from both sides, continues to a smooth
solution with the value `β` there. -/
theorem exists_smooth_continuation_field (hX : IsFlowField e X) {A : ℝ → Form M} {a t₀ b : ℝ} (ha : a < t₀) (hb : t₀ < b)
    {β : Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      ((Ioo a b \ {t₀}) ×ˢ univ))
    (hA' : ∀ t ∈ Ioo a b \ {t₀}, IsConnection (A t))
    (hflow : ∀ t ∈ Ioo a b \ {t₀}, formVelocity A t = X t (A t))
    (hjets : ∀ k w, ∃ C, ∀ t ∈ Ioo a b \ {t₀}, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[k] A t i) x‖ ≤ C)
    (hlim : ∀ i x, Tendsto (fun t => A t i x) (𝓝[≠] t₀) (𝓝 (β i x))) :
    IsConnection β ∧
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : ℝ × M => Function.update A t₀ β p.1 i p.2) (Ioo a b ×ˢ univ)) ∧
      ∀ t ∈ Ioo a b, formVelocity (Function.update A t₀ β) t =
        X t (Function.update A t₀ β t) := by
  choose C hC using hjets
  set U := Ioo a b \ {t₀} with hU
  have hUo : IsOpen U := isOpen_Ioo.sdiff isClosed_singleton
  have hl : Ioo a t₀ ⊆ U := fun t ht => ⟨⟨ht.1, ht.2.trans hb⟩, ht.2.ne⟩
  have hr : Ioo t₀ b ⊆ U := fun t ht => ⟨⟨ha.trans ht.1, ht.2⟩, ht.1.ne'⟩
  have hcl : t₀ ∈ closure (Ioo a t₀) := by rw [closure_Ioo ha.ne]; exact ⟨ha.le, le_rfl⟩
  have hcr : t₀ ∈ closure (Ioo t₀ b) := by rw [closure_Ioo hb.ne]; exact ⟨le_rfl, hb.le⟩
  have hρ : ∀ t ∈ U, |t - t₀| ≤ b - a := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1.1, hb], by linarith [ht.1.2, ha]⟩
  obtain ⟨L, hL⟩ := exists_side_limits e isOpen_Ioo (convex_Ioo a t₀) hcl
    (fun i => (hA i).mono (prod_mono_left hl))
    (fun t ht => hA' t (hl ht)) fun k w t ht => hC k w t (hl ht)
  obtain ⟨L', hL'⟩ := exists_side_limits e isOpen_Ioo (convex_Ioo t₀ b) hcr
    (fun i => (hA i).mono (prod_mono_left hr))
    (fun t ht => hA' t (hr ht)) fun k w t ht => hC k w t (hr ht)
  have hrec := side_limit_succ_eq hX isOpen_Ioo (convex_Ioo a t₀) hcl
    (fun h => lt_irrefl t₀ h.2) (fun t ht => hρ t (hl ht))
    (fun i => (hA i).mono (prod_mono_left hl)) (fun t ht => hA' t (hl ht))
    (fun t ht => hflow t (hl ht)) (fun k w t ht => hC k w t (hl ht)) (fun k => (hL k).1)
    fun k w i x => ((hL k).2 w i x).1
  have hrec' := side_limit_succ_eq hX isOpen_Ioo (convex_Ioo t₀ b) hcr
    (fun h => lt_irrefl t₀ h.1) (fun t ht => hρ t (hr ht))
    (fun i => (hA i).mono (prod_mono_left hr)) (fun t ht => hA' t (hr ht))
    (fun t ht => hflow t (hr ht)) (fun k w t ht => hC k w t (hr ht)) (fun k => (hL' k).1)
    fun k w i x => ((hL' k).2 w i x).1
  have hβ : ∀ {S : Set ℝ} {L : Form M}, t₀ ∉ S → t₀ ∈ closure S →
      (∀ i x, Tendsto (fun t => A t i x) (𝓝[S] t₀) (𝓝 (L i x))) → L = β := fun {S L} hS hS' h => by
    have := mem_closure_iff_nhdsWithin_neBot.1 hS'
    exact funext fun i => funext fun x => tendsto_nhds_unique (h i x)
      ((hlim i x).mono_left (nhdsWithin_mono _ fun t ht (h : t = t₀) => hS (h ▸ ht)))
  have h0 : L 0 = β := hβ (fun h => lt_irrefl t₀ h.2) hcl fun i x => ((hL 0).2 [] i x).1
  have h0' : L' 0 = β := hβ (fun h => lt_irrefl t₀ h.1) hcr fun i x => ((hL' 0).2 [] i x).1
  -- the two sides agree in every order
  have heq : ∀ k, L k = L' k := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | j
      · rw [h0, h0']
      · refine funext fun i => funext fun x => ?_
        rw [hrec j i x, hrec' j i x]
        congr 1
        funext s
        congr 1
        rw [Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.1 hk)]]
  have hside : ∀ k w i x, ∀ t ∈ U,
      ‖e.iteratedDeriv w (formVelocity^[k] A t i) x - e.iteratedDeriv w (L k i) x‖ ≤
        C (k + 1) w * |t - t₀| := fun k w i x t ht => by
    rcases lt_or_gt_of_ne ht.2 with h | h
    · exact ((hL k).2 w i x).2 t ⟨ht.1.1, h⟩
    · rw [heq k]
      exact ((hL' k).2 w i x).2 t ⟨h, ht.1.2⟩
  set G : ℕ → ℝ → Form M := fun k t => if t = t₀ then L k else formVelocity^[k] A t with hG
  have hGat : ∀ k, G k t₀ = L k := fun k => if_pos rfl
  have hGne : ∀ k t, t ≠ t₀ → G k t = formVelocity^[k] A t := fun k t h => if_neg h
  have hG0 : G 0 = Function.update A t₀ β := funext fun t => by
    rcases eq_or_ne t t₀ with rfl | h
    · rw [hGat, h0, Function.update_self]
    · rw [hGne 0 t h, Function.update_of_ne h]; rfl
  have hd : ∀ k w i x, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => e.iteratedDeriv w (G k s i) x)
        (e.iteratedDeriv w (G (k + 1) t i) x) t := by
    intro k w i x t ht
    rcases eq_or_ne t t₀ with rfl | hne
    · rw [hGat (k + 1)]
      -- the error of the linear approximation is quadratic
      have hquad : ∀ s ∈ U, ‖e.iteratedDeriv w (formVelocity^[k] A s i) x -
          e.iteratedDeriv w (L k i) x - (s - t) • e.iteratedDeriv w (L (k + 1) i) x‖ ≤
            C (k + 2) w * |s - t| ^ 2 := by
        have key : ∀ {S : Set ℝ}, IsOpen S → Convex ℝ S → S ⊆ U → t ∈ closure S →
            (∀ m w i x, Tendsto (fun s => e.iteratedDeriv w (formVelocity^[m] A s i) x) (𝓝[S] t)
              (𝓝 (e.iteratedDeriv w (L m i) x))) →
            ∀ s ∈ S, ‖e.iteratedDeriv w (formVelocity^[k] A s i) x -
              e.iteratedDeriv w (L k i) x - (s - t) • e.iteratedDeriv w (L (k + 1) i) x‖ ≤
                C (k + 2) w * |s - t| ^ 2 := by
          intro S hSo hSc hSU hS hlimS s hs
          set l := fun m => e.iteratedDeriv w (L (k + m) i) x
          refine norm_le_pow_of_tendsto_zero hSc hS (B := C (k + 2) w) 1
            (D := fun m r => e.iteratedDeriv w (formVelocity^[k + m] A r i) x -
              if m = 0 then l 0 + (r - t) • l 1 else if m = 1 then l 1 else 0)
            (fun m hm r hr => ?_) (fun m hm => ?_) (fun r hr => ?_) s hs |>.trans_eq' ?_
          · refine ((hasDerivAt_iterate_on e hUo hA hA' (k + m) (hSU hr)).2 w i x).1.sub ?_
            rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
            · simpa using (((hasDerivAt_id r).sub_const t).smul_const (l 1)).const_add (l 0)
            · simpa using hasDerivAt_const r (l 1)
          · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
            · have h1 : Tendsto (fun r => l 0 + (r - t) • l 1) (𝓝[S] t) (𝓝 (l 0)) := by
                have h := (((continuous_id.sub (continuous_const (y := t))).smul
                  (continuous_const (y := l 1))).const_add (l 0)).tendsto t
                simpa using h.mono_left nhdsWithin_le_nhds
              simpa [l] using (hlimS k w i x).sub h1
            · simpa [l] using (hlimS (k + 1) w i x).sub (tendsto_const_nhds (x := l 1))
          · simpa using hC (k + 2) w r (hSU hr) i x
          · simp [l, sub_sub]
        intro s hs
        rcases lt_or_gt_of_ne hs.2 with h | h
        · exact key isOpen_Ioo (convex_Ioo a t) hl hcl (fun m w i x => ((hL m).2 w i x).1) s
            ⟨hs.1.1, h⟩
        · refine key isOpen_Ioo (convex_Ioo t b) hr hcr (fun m w i x => ?_) s ⟨h, hs.1.2⟩
          rw [heq m]
          exact ((hL' m).2 w i x).1
      refine HasDerivAt.of_isLittleO ?_
      have hbig : (fun s => e.iteratedDeriv w (G k s i) x - e.iteratedDeriv w (G k t i) x -
          (s - t) • e.iteratedDeriv w (L (k + 1) i) x) =O[𝓝 t] fun s => ‖s - t‖ ^ 2 := by
        refine .of_bound |C (k + 2) w| ?_
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rcases eq_or_ne s t with rfl | hst
        · simp
        rw [hGne k s hst, hGat, norm_pow, norm_norm, Real.norm_eq_abs]
        exact (hquad s ⟨hs, hst⟩).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      exact hbig.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub t one_lt_two)
    · rw [hGne (k + 1) t hne]
      refine ((hasDerivAt_iterate_on e hUo hA hA' k ⟨ht, hne⟩).2 w i x).1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hne] with s hs
      rw [hGne k s hs]
  have hconn : ∀ k, ∀ t ∈ Ioo a b, IsConnection (G k t) := fun k t ht => by
    rcases eq_or_ne t t₀ with rfl | hne
    · rw [hGat]; exact (hL k).1
    · rw [hGne k t hne]; exact (hasDerivAt_iterate_on e hUo hA hA' k ⟨ht, hne⟩).1
  have hcont : ∀ k w i, ContinuousOn (fun p : ℝ × M => e.iteratedDeriv w (G k p.1 i) p.2)
      (Ioo a b ×ˢ univ) := by
    intro k w i p hp
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨t, x⟩ := p
    rcases eq_or_ne t t₀ with rfl | hne
    · rw [ContinuousAt, hGat, tendsto_iff_norm_sub_tendsto_zero]
      have hLc : Continuous (e.iteratedDeriv w (L k i)) :=
        (e.contMDiff_iteratedDeriv w ((hL k).1 i).1).continuous
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (g := fun q : ℝ × M =>
        |C (k + 1) w| * |q.1 - t| + ‖e.iteratedDeriv w (L k i) q.2 - e.iteratedDeriv w (L k i) x‖)
        ?_
      · filter_upwards [continuousAt_fst.eventually (Ioo_mem_nhds hp.1.1 hp.1.2)] with q hq
        refine (norm_sub_le_norm_sub_add_norm_sub _ (e.iteratedDeriv w (L k i) q.2) _).trans
          (add_le_add ?_ le_rfl)
        rcases eq_or_ne q.1 t with h | h
        · rw [h, hGat]; simp
        · rw [hGne k _ h]
          exact (hside k w i q.2 q.1 ⟨hq, h⟩).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
      · have h : Tendsto (fun q : ℝ × M => |C (k + 1) w| * |q.1 - t| +
            ‖e.iteratedDeriv w (L k i) q.2 - e.iteratedDeriv w (L k i) x‖) (𝓝 (t, x))
            (𝓝 (|C (k + 1) w| * |t - t| + ‖e.iteratedDeriv w (L k i) x -
              e.iteratedDeriv w (L k i) x‖)) :=
          ((((continuous_fst.sub continuous_const).abs).const_mul _).add
            ((hLc.comp continuous_snd).sub continuous_const).norm).tendsto (t, x)
        simpa using h
    · refine ((hasDerivAt_iterate_on e hUo hA hA' k ⟨hp.1, hne⟩).2 w i x).2.congr ?_
      filter_upwards [(continuousAt_fst (p := (t, x))).eventually (isOpen_ne.mem_nhds hne)]
        with q hq
      rw [hGne k q.1 hq]
  refine ⟨h0 ▸ (hL 0).1, fun i => ?_, fun t ht => ?_⟩
  · rw [← hG0]
    exact Cylinder.contMDiffOn_of_jets e (F := fun k t => G k t i) isOpen_Ioo
      (fun k t ht => (hconn k t ht i).1) (fun k w => hcont k w i)
      (fun k w t ht x => hd k w i x t ht) 0
  · rw [← hG0]
    refine funext fun i => funext fun x => ?_
    refine Eq.trans (hd 0 [] i x t ht).deriv ?_
    show G 1 t i x = _
    rcases eq_or_ne t t₀ with rfl | hne
    · rw [hGat, hGat, hrec 0 i x, iteratedDeriv_zero]
      simp
    · rw [hGne 1 t hne, hGne 0 t hne]
      exact congrFun (congrFun (hflow t ⟨ht, hne⟩) i) x

/-- **Continuation across a time for the flow equation of a perturbation.** -/
theorem exists_smooth_continuation {A : ℝ → Form M} {a t₀ b : ℝ} (ha : a < t₀) (hb : t₀ < b)
    {β : Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      ((Ioo a b \ {t₀}) ×ˢ univ))
    (hA' : ∀ t ∈ Ioo a b \ {t₀}, IsConnection (A t))
    (hflow : ∀ t ∈ Ioo a b \ {t₀}, formVelocity A t = vectorField P π (A t))
    (hjets : ∀ k w, ∃ C, ∀ t ∈ Ioo a b \ {t₀}, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[k] A t i) x‖ ≤ C)
    (hlim : ∀ i x, Tendsto (fun t => A t i x) (𝓝[≠] t₀) (𝓝 (β i x))) :
    IsConnection β ∧
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : ℝ × M => Function.update A t₀ β p.1 i p.2) (Ioo a b ×ˢ univ)) ∧
      ∀ t ∈ Ioo a b, formVelocity (Function.update A t₀ β) t =
        vectorField P π (Function.update A t₀ β t) :=
  exists_smooth_continuation_field (isFlowField_vectorField P π) ha hb hA hA' hflow hjets hlim

end FarTopology.InstantonClosed
