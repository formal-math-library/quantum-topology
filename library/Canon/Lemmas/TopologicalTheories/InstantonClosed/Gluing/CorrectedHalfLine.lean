/-
The conditions on a half-line of corrected spliced paths.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLinePoints
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ChainJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PhaseVelocity

/-!
# Half-lines of corrected paths

Let paths `A T`, bounded and of bounded speed in the length, be corrected by pairs `v T` whose
functions in the weighted supremum, forms in the supremum, their first derivatives and the speeds
of all these are at most `ρ T`, with `ρ` tending to zero, and let the points `E T` be their
transforms to the temporal gauge.  Then the points are near the paths, their differences from the
paths move slowly, and time components and corrected paths depend continuously on the length with
their derivatives, as `exists_halfLine_before`, `exists_ne_and_mem_image_of_neckPhase` and
`exists_phaseField` ask.

* `FarTopology.InstantonClosed.eventually_timeComponent_le`,
  `FarTopology.InstantonClosed.eventually_norm_corrected_sub_le`: the small data.
* `FarTopology.InstantonClosed.eventually_norm_point_sub_le`: the points are near the paths.
* `FarTopology.InstantonClosed.eventually_norm_point_correction_sub_le`: the differences move
  slowly.
* `FarTopology.InstantonClosed.eventually_timeComponent_sub_le`,
  `FarTopology.InstantonClosed.eventually_corrected_sub_le`: continuity in the length.
* `FarTopology.InstantonClosed.eventually_corrected_window_sub_le`: the paths on windows.
* `FarTopology.InstantonClosed.isSmoothPath_preglue_length`: spliced paths as the length varies.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e f : OrientedFrame o}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Spliced paths read at a time moving with the length are smooth in the length and the
point. -/
theorem isSmoothPath_preglue_length {β : Form M} (hβ : IsConnection β) {L L' : ℝ → Form M}
    (hL : IsSmoothPath L) (hL' : IsSmoothPath L') (t σ : ℝ) :
    IsSmoothPath fun T => preglue β L L' T (t + σ * T) := fun i => by
  have hb := (hβ i).1.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ) (n := ∞))
  have haff : ∀ k : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => t + σ * p.1 + k * p.1 := fun k =>
    (contDiff_const.add (contDiff_const.mul contDiff_id) |>.add
      (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst
  have hχ := contDiff_spliceCutOff.contMDiff.comp (haff 0)
  have hs : ∀ {F : ℝ → Form M}, IsSmoothPath F → ∀ k : ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : ℝ × M => F (t + σ * p.1 + k * p.1) i p.2 := fun hF k =>
    (hF i).comp ((haff k).prodMk contMDiff_snd)
  have h1 := hs hL 1
  have h2 := hs hL' (-1)
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at h1 h2
  simp only [zero_mul, add_zero, Function.comp_def] at hχ
  exact hb.add ((hχ.smul (h1.sub hb)).add ((contMDiff_const.sub hχ).smul (h2.sub hb)))

/-- The derivative of a difference of smooth functions along the frame. -/
theorem deriv_frame_sub {g g' : M → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hg' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g') (c : Fin 3) (x : M) :
    e.deriv c (g - g') x = e.deriv c g x - e.deriv c g' x :=
  congrFun (iteratedDeriv_frame_sub [c] hg hg') x

variable [CompactSpace M] {δ T₁ L₀ : ℝ} {ρ : ℝ → ℝ} {A : ℝ → ℝ → Form M} {v : ℝ → PairPath M}
  {u : ℝ → ℝ → M → ℍ[ℝ]} {F : ℝ → OrientedFrame o} {Λ : ℝ}
  {X : Set C(ℝ × M, Fin 3 → ℍ[ℝ])} {E : ℝ → X} {P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
  (hv : ∀ T, T₁ ≤ T → ∀ t x, ‖(v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
    ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧ ‖(v T t).2 i x‖ ≤ ρ T ∧
      ∀ a, ‖e.deriv a ((v T t).2 i) x‖ ≤ ρ T)
  (hd : ∀ T, T₁ ≤ T → ∀ T' ∈ Icc T (T + 1), ∀ t x,
    ‖(v T t).1 x - (v T' t).1 x‖ ≤ ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
    ∀ i, ‖e.deriv i (v T t).1 x - e.deriv i (v T' t).1 x‖ ≤
        ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
      ‖(v T t).2 i x - (v T' t).2 i x‖ ≤ ρ T * |T - T'| ∧
      ∀ a, ‖e.deriv a ((v T t).2 i) x - e.deriv a ((v T' t).2 i) x‖ ≤ ρ T * |T - T'|)
  (hρ : Tendsto ρ atTop (𝓝 0))
  (hA : ∀ T T', T₁ ≤ T → T₁ ≤ T' → ∀ t i x,
    ‖A T t i x‖ ≤ L₀ ∧ ‖A T t i x - A T' t i x‖ ≤ L₀ * |T - T'|)
  (hu : ∀ T, T₁ ≤ T → IsSmoothFamily (fun t => (v T t).1) ∧ (∀ t x, ((v T t).1 x).re = 0) ∧
    IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
    (∀ t x, HasDerivAt (fun s => u T s x) (-(v T t).1 x * u T t x) t) ∧
    (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
    ∀ i x, Tendsto (fun t => e.deriv i (u T t) x) atBot (𝓝 0))
  (hΛ : ∀ t a c x, |e.transition (F t) x a c| ≤ Λ)
  (hE : ∀ T, T₁ ≤ T → ∀ t x i,
    (E T).1 (t, x) i = gaugeTransform (F t) (u T t) (A T t + (v T t).2) i x)
  (hP : ∀ T, T₁ ≤ T → ∀ t x i, P₀ T (t, x) i = A T t i x)

include hv in
omit [CompactSpace M] in
/-- The time components are small in the weighted supremum. -/
theorem eventually_timeComponent_le : ∀ᶠ T in atTop, ∀ t x,
    ‖(v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) :=
  (eventually_ge_atTop T₁).mono fun T hT t x =>
    ⟨(hv T hT t x).1, fun i => ((hv T hT t x).2 i).1⟩

include hv hρ hP in
omit [CompactSpace M] in
/-- The corrected paths are uniformly near the paths. -/
theorem eventually_norm_corrected_sub_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop, ∀ t i x,
    ‖(A T t + (v T t).2) i x - P₀ T (t, x) i‖ ≤ ε := by
  filter_upwards [eventually_ge_atTop T₁, hρ.eventually (eventually_le_nhds hε)] with T hT hs t i x
  rw [hP T hT, Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
  exact ((hv T hT t x).2 i).2.1.trans hs

include hv hρ hA hu hΛ hE hP in
omit [CompactSpace M] in
/-- **The points are uniformly near the paths.** -/
theorem eventually_norm_point_sub_le (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z, ‖(E T).1 z - P₀ T z‖ ≤ ε := by
  obtain ⟨C, hC, hnear⟩ := exists_norm_temporal_sub_le (M := M) (o := o) (e := e) (Λ := Λ) hδ
  have h0 : Tendsto (fun T => (C * (2 + |L₀|) + 1) * ρ T) atTop (𝓝 0) := by
    simpa using hρ.const_mul (C * (2 + |L₀|) + 1)
  filter_upwards [eventually_ge_atTop T₁, hρ.eventually (eventually_le_nhds zero_lt_one),
    h0.eventually (eventually_le_nhds hε)] with T hT hρ1 hsmall
  rintro ⟨t, x⟩
  refine (pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_
  obtain ⟨hs, hre, hus, hg, hud, h1, h2⟩ := hu T hT
  rw [Pi.sub_apply, hE T hT, hP T hT]
  have e1 := hnear (fun t => (v T t).1) (u T) (ρ T) hs hus hre hg hud h1 h2
    (fun s y => (hv T hT s y).1) (fun c s y => ((hv T hT s y).2 c).1) (F t)
    (A T t + (v T t).2) t i x fun c => hΛ t i c x
  have e2 := ((hv T hT t x).2 i).2.1
  have hρ0 : 0 ≤ ρ T := (norm_nonneg _).trans e2
  have e3 : ‖(A T t + (v T t).2) i x‖ ≤ |L₀| + 1 := (norm_add_le _ _).trans
    (add_le_add ((hA T T hT hT t i x).1.trans (le_abs_self _)) (e2.trans hρ1))
  calc ‖gaugeTransform (F t) (u T t) (A T t + (v T t).2) i x - A T t i x‖
      ≤ ‖gaugeTransform (F t) (u T t) (A T t + (v T t).2) i x - (A T t + (v T t).2) i x‖ +
          ‖(A T t + (v T t).2) i x - A T t i x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * ρ T * (1 + (|L₀| + 1)) + ρ T := by
        refine add_le_add (e1.trans ?_) ?_
        · gcongr
        · rwa [Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
    _ = (C * (2 + |L₀|) + 1) * ρ T := by ring
    _ ≤ ε := hsmall

include hv hd hρ hA hu hΛ hE hP in
omit [CompactSpace M] in
/-- **The differences of the points from the paths move slowly.** -/
theorem eventually_norm_point_correction_sub_le (hδ : 0 < δ) {η : ℝ} (hη : η ≤ 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ T in atTop, ∀ Δ ∈ Icc 0 η, ∀ z,
      ‖((E (T + Δ)).1 z - P₀ (T + Δ) z) - ((E T).1 z - P₀ T z)‖ ≤ ε * Δ := by
  obtain ⟨C, hC, hcorr⟩ := exists_norm_temporal_correction_sub_le (M := M) (o := o) (e := e)
    (Λ := Λ) hδ (zero_le_two (α := ℝ))
  set K := C * (3 + |L₀| + 2 * (|L₀| + 1)) + 1
  have h0 : Tendsto (fun T => K * ρ T) atTop (𝓝 0) := by simpa using hρ.const_mul K
  filter_upwards [eventually_ge_atTop T₁, hρ.eventually (eventually_le_nhds zero_lt_one),
    h0.eventually (eventually_le_nhds hε)] with T hT hρ1 hsmall Δ hΔ
  rintro ⟨t, x⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hε.le hΔ.1)).2 fun i => ?_
  have hT' : T₁ ≤ T + Δ := by linarith [hΔ.1]
  have hmem : T + Δ ∈ Icc T (T + 1) := ⟨by linarith [hΔ.1], by linarith [hΔ.2]⟩
  obtain ⟨hs, hre, hus, hg, hud, h1, h2⟩ := hu T hT
  obtain ⟨hs', hre', hus', hg', hud', h1', h2'⟩ := hu (T + Δ) hT'
  have hΔa : |T - (T + Δ)| = Δ := by rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hΔ.1]
  have hρ0 : 0 ≤ ρ T := (norm_nonneg _).trans ((hv T hT t x).2 i).2.1
  have hρΔ : ρ T * Δ ≤ ρ T := mul_le_of_le_one_right hρ0 (hΔ.2.trans hη)
  have hd' := fun s y => hd T hT (T + Δ) hmem s y
  simp only [hΔa] at hd'
  set B := A T t + (v T t).2
  set B' := A (T + Δ) t + (v (T + Δ) t).2
  have e1 := hcorr (F t) (fun t => (v T t).1) (fun t => (v (T + Δ) t).1) (u T) (u (T + Δ))
    (2 * ρ T) (ρ T * Δ) B B' hs hs' hus hus' hre hre' hg hg' hud hud' h1 h1' h2 h2'
    (by linarith) (fun s y => by
      refine ⟨(hv T hT s y).1.trans (mul_le_mul_of_nonneg_right (by linarith)
        (Real.exp_pos _).le), fun a => ⟨((hv T hT s y).2 a).1.trans
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le), ?_⟩⟩
      have := norm_le_insert' (e.deriv a (v (T + Δ) s).1 y) (e.deriv a (v T s).1 y)
      rw [norm_sub_rev] at this
      nlinarith [((hd' s y).2 a).1, ((hv T hT s y).2 a).1, Real.exp_pos (-δ * |s|)])
    (fun s y => ⟨(hd' s y).1, fun a => ((hd' s y).2 a).1⟩) t i x fun c k => hΛ t c k x
  have e2 := ((hd' t x).2 i).2.1
  have e3 := (hA T (T + Δ) hT hT' t i x).2
  rw [hΔa] at e3
  have hBd : ‖B i x - B' i x‖ ≤ (|L₀| + 1) * Δ := by
    simp only [B, B', Pi.add_apply, add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add e3 e2).trans ?_)
    nlinarith [le_abs_self L₀, hΔ.1, mul_le_mul_of_nonneg_right hρ1 hΔ.1]
  have hB' : ‖B' i x‖ ≤ |L₀| + 2 := by
    have h' := norm_le_insert' ((v (T + Δ) t).2 i x) ((v T t).2 i x)
    rw [norm_sub_rev] at h'
    refine (norm_add_le _ _).trans ((add_le_add ((hA _ _ hT' hT' t i x).1.trans (le_abs_self _))
      h').trans ?_)
    linarith [((hv T hT t x).2 i).2.1]
  simp only [Pi.sub_apply, hE T hT, hE _ hT', hP T hT, hP _ hT']
  rw [norm_sub_rev, show gaugeTransform (F t) (u T t) B i x - A T t i x -
      (gaugeTransform (F t) (u (T + Δ) t) B' i x - A (T + Δ) t i x) =
      gaugeTransform (F t) (u T t) B i x - B i x -
        (gaugeTransform (F t) (u (T + Δ) t) B' i x - B' i x) +
        ((v T t).2 i x - (v (T + Δ) t).2 i x) by simp only [B, B', Pi.add_apply]; abel]
  refine (norm_add_le _ _).trans ((add_le_add e1 e2).trans ?_)
  calc C * (ρ T * Δ * (1 + ‖B' i x‖) + 2 * ρ T * ‖B i x - B' i x‖) + ρ T * Δ
      ≤ C * (ρ T * Δ * (1 + (|L₀| + 2)) + 2 * ρ T * ((|L₀| + 1) * Δ)) + ρ T * Δ := by
        gcongr
        exact mul_nonneg hρ0 hΔ.1
    _ = K * ρ T * Δ := by ring
    _ ≤ ε * Δ := mul_le_mul_of_nonneg_right hsmall hΔ.1

include hd in
omit [CompactSpace M] in
/-- The speeds bound the differences of two near lengths in either order. -/
theorem exists_sub_le_of_speed {T T' K : ℝ} (hT : T₁ ≤ T) (hT' : T₁ ≤ T') (h : |T' - T| ≤ 1)
    (hK : ∀ S, T₁ ≤ S → ρ S ≤ K) (t : ℝ) (x : M) :
    ‖(v T' t).1 x - (v T t).1 x‖ ≤ K * |T' - T| * Real.exp (-δ * |t|) ∧
    ∀ i, ‖e.deriv i (v T' t).1 x - e.deriv i (v T t).1 x‖ ≤
        K * |T' - T| * Real.exp (-δ * |t|) ∧
      ∀ a, ‖(v T' t).2 i x - (v T t).2 i x‖ ≤ K * |T' - T| ∧
        ‖e.deriv a ((v T' t).2 i) x - e.deriv a ((v T t).2 i) x‖ ≤ K * |T' - T| := by
  obtain ⟨S, hS, h1, h2⟩ : ∃ S, T₁ ≤ S ∧
      ‖(v T' t).1 x - (v T t).1 x‖ ≤ ρ S * |T' - T| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T' t).1 x - e.deriv i (v T t).1 x‖ ≤
          ρ S * |T' - T| * Real.exp (-δ * |t|) ∧
        ‖(v T' t).2 i x - (v T t).2 i x‖ ≤ ρ S * |T' - T| ∧
        ∀ a, ‖e.deriv a ((v T' t).2 i) x - e.deriv a ((v T t).2 i) x‖ ≤ ρ S * |T' - T| := by
    rcases le_total T' T with hle | hle
    · exact ⟨T', hT', hd T' hT' T ⟨hle, by linarith [(abs_le.1 h).1]⟩ t x⟩
    · obtain ⟨h1, h2⟩ := hd T hT T' ⟨hle, by linarith [(abs_le.1 h).2]⟩ t x
      refine ⟨T, hT, ?_, fun i => ⟨?_, ?_, fun a => ?_⟩⟩ <;> rw [norm_sub_rev, abs_sub_comm T' T]
      exacts [h1, (h2 i).1, (h2 i).2.1, (h2 i).2.2 a]
  have hm := mul_le_mul_of_nonneg_right (hK S hS) (abs_nonneg (T' - T))
  have hm' := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-δ * |t|)).le
  exact ⟨h1.trans hm', fun i => ⟨(h2 i).1.trans hm',
    fun a => ⟨(h2 i).2.1.trans hm, ((h2 i).2.2 a).trans hm⟩⟩⟩

include hd in
omit [CompactSpace M] in
/-- **The time components depend continuously on the length** in the weighted supremum. -/
theorem eventually_timeComponent_sub_le (hρK : ∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K) {T : ℝ}
    (hT : T ∈ Ici T₁) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T' in 𝓝[Ici T₁] T, ∀ t x,
      ‖(v T' t).1 x - (v T t).1 x‖ ≤ ε * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T' t).1 x - e.deriv i (v T t).1 x‖ ≤ ε * Real.exp (-δ * |t|) := by
  obtain ⟨K, hK⟩ := hρK
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds T (lt_min one_pos (div_pos hε
      (show (0 : ℝ) < |K| + 1 by positivity))))] with T' hT' hball t x
  rw [Metric.mem_closedBall, Real.dist_eq, le_min_iff, le_div_iff₀ (by positivity)] at hball
  obtain ⟨h1, h2⟩ := exists_sub_le_of_speed hd hT hT' hball.1 hK t x
  have hK' : K * |T' - T| ≤ ε := by nlinarith [le_abs_self K, abs_nonneg (T' - T), hball.2]
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hK' (Real.exp_pos _).le), fun i =>
    (h2 i).1.trans (mul_le_mul_of_nonneg_right hK' (Real.exp_pos _).le)⟩

include hd in
/-- **The corrected paths depend continuously on the length** with their first derivatives in
any frame. -/
theorem eventually_corrected_sub_le (hρK : ∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K)
    (hAs : ∀ t, IsSmoothPath fun T => A T t)
    (hvc : ∀ T, T₁ ≤ T → ∀ t, IsConnection (v T t).2) {T : ℝ} (hT : T ∈ Ici T₁) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ T' in 𝓝[Ici T₁] T, ∀ i x,
      ‖(A T' t + (v T' t).2) i x - (A T t + (v T t).2) i x‖ ≤ ε ∧
      ∀ c, ‖f.deriv c ((A T' t + (v T' t).2) i) x - f.deriv c ((A T t + (v T t).2) i) x‖ ≤ ε := by
  obtain ⟨K, hK⟩ := hρK
  obtain ⟨C, hC, hf⟩ := exists_norm_deriv_le e f
  set η := ε / (2 * (C + 1))
  have hη : 0 < η := by positivity
  have hηC : 2 * η * (C + 1) = ε := by simp only [η]; field_simp
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds T (lt_min one_pos (div_pos hη
      (show (0 : ℝ) < |K| + 1 by positivity)))),
    nhdsWithin_le_nhds (eventually_all.2 fun i => eventually_norm_slice_sub_le
      (g := fun p : ℝ × M => A p.1 t i p.2) (hAs t i).continuous T hη),
    nhdsWithin_le_nhds (eventually_all.2 fun i => eventually_all.2 fun a =>
      eventually_norm_slice_sub_le (g := fun p : ℝ × M => e.deriv a (A p.1 t i) p.2)
        (contMDiff_deriv_family e (hAs t i) a).continuous T hη)] with T' hT' hball hAv hAd i x
  rw [Metric.mem_closedBall, Real.dist_eq, le_min_iff, le_div_iff₀ (by positivity)] at hball
  have hK' : K * |T' - T| ≤ η := by nlinarith [le_abs_self K, abs_nonneg (T' - T), hball.2]
  obtain ⟨-, h2⟩ := exists_sub_le_of_speed hd hT hT' hball.1 hK t x
  have hsA : ∀ S, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A S t i) := fun S =>
    contMDiff_slice (hAs t i) S
  have hsv : ∀ S, T₁ ≤ S → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ((v S t).2 i) := fun S hS =>
    (hvc S hS t i).1
  refine ⟨?_, fun c => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    refine (norm_add_le _ _).trans
      ((add_le_add (hAv i x) (((h2 i).2 0).1.trans hK')).trans ?_)
    nlinarith
  · simp only [Pi.add_apply]
    rw [← deriv_frame_sub (e := f) ((hsA T').add (hsv T' hT')) ((hsA T).add (hsv T hT))]
    refine (hf _ (η + η) x (fun a => ?_) c).trans (by nlinarith)
    rw [deriv_frame_sub ((hsA T').add (hsv T' hT')) ((hsA T).add (hsv T hT))]
    simp only [Pi.add_def]
    rw [e.deriv_fun_add a ((hsA T').mdifferentiableAt (by simp))
        ((hsv T' hT').mdifferentiableAt (by simp)),
      e.deriv_fun_add a ((hsA T).mdifferentiableAt (by simp))
        ((hsv T hT).mdifferentiableAt (by simp)), add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (hAd i a x) (((h2 i).2 a).2.trans hK'))

include hv hρ in
/-- **The corrected paths on windows** are near the piece which the paths are there, with their
first derivatives in any frame. -/
theorem eventually_corrected_window_sub_le {L : ℝ → Form M} {κ R : ℝ}
    (hAL : ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, A T (κ * T + s) = L s)
    (hL : ∀ s, IsConnection (L s)) (hvc : ∀ T, T₁ ≤ T → ∀ t, IsConnection (v T t).2) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖(A T (κ * T + s) + (v T (κ * T + s)).2) i x - L s i x‖ ≤ ε ∧
      ∀ c, ‖f.deriv c ((A T (κ * T + s) + (v T (κ * T + s)).2) i) x - f.deriv c (L s i) x‖ ≤
        ε := by
  obtain ⟨C, hC, hf⟩ := exists_norm_deriv_le e f
  filter_upwards [eventually_ge_atTop T₁, hAL,
    hρ.eventually (eventually_le_nhds (show (0 : ℝ) < ε / (C + 1) by positivity))]
    with T hT hTL hs s hsR i x
  rw [le_div_iff₀ (by positivity)] at hs
  have h := fun y => (hv T hT (κ * T + s) y).2 i
  have hρ0 : 0 ≤ ρ T := (norm_nonneg _).trans (h x).2.1
  rw [hTL s hsR]
  refine ⟨?_, fun c => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
    exact (h x).2.1.trans (by nlinarith)
  · rw [show (L s + (v T (κ * T + s)).2) i = fun y => L s i y + (v T (κ * T + s)).2 i y from rfl,
      f.deriv_fun_add c ((hL s i).1.mdifferentiableAt (by simp))
        ((hvc T hT _ i).1.mdifferentiableAt (by simp)), add_sub_cancel_left]
    exact (hf _ (ρ T) x (h x).2.2 c).trans (by nlinarith)

end FarTopology.InstantonClosed

end
