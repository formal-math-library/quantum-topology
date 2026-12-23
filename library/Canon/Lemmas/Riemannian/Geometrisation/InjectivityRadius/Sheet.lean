/-
Lifts of rays through an isometric immersion of a ball.
-/
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts through an isometric immersion of a ball

A map `F` of the ball of radius `R` into a space `M` is a local homeomorphism whose changes of
branch are isometries of a metric `g` on the ball which is within the factor `2` of the inner
product; an exponential map within the conjugate radius is one.

* `Riemannian.IsBranched`: the setting.
* `Riemannian.IsBranched.eqOn`: two continuous lifts of the same map on a connected set agree if
  they agree at one point.
* `Riemannian.IsBranched.exists_sheet`: the map `F` near `a` lifts from any other preimage `z` of
  `F a` to the whole ball of radius `ρ` about `a`, provided `‖z‖ + 2 ρ < R`, and the lift moves
  points by at most twice their distance from `a`.
* `Riemannian.IsBranched.exists_eq_transition`: a lift is smooth and preserves the metric.
-/

open Set Filter Metric Topology
open scoped ContDiff

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {F : E → M} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {R : ℝ}

/-- On the ball of radius `R` the map `F` is a local homeomorphism, any two branches of it differ
by a smooth isometry of `g`, and `g` is within the factor `2` of the inner product. -/
structure IsBranched (F : E → M) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (R : ℝ) : Prop where
  /-- The coefficients are those of a metric. -/
  isMetricOn : IsMetricOn g (ball 0 R)
  /-- The map is a local homeomorphism on the ball. -/
  isLocalHomeomorph : IsLocalHomeomorph ((ball (0 : E) R).domRestrict F)
  /-- Two preimages of one point are exchanged by a local isometry over `F`. -/
  transition : ∀ a ∈ ball (0 : E) R, ∀ b ∈ ball (0 : E) R, F a = F b → ∃ G : E → E, G a = b ∧
    ∀ᶠ z in 𝓝 a, F (G z) = F z ∧ ContDiffAt ℝ ∞ G z ∧ PullsBackNear g g G z
  /-- The metric is at least half of the inner product. -/
  le_apply : ∀ y ∈ ball (0 : E) R, ∀ v, ‖v‖ ^ 2 ≤ 2 * g y v v
  /-- The metric is at most twice the inner product. -/
  apply_le : ∀ y ∈ ball (0 : E) R, ∀ v, g y v v ≤ 2 * ‖v‖ ^ 2

namespace IsBranched

variable (h : IsBranched F g R)
include h

omit [FiniteDimensional ℝ E] in
/-- The map is continuous on the ball. -/
theorem continuousOn : ContinuousOn F (ball 0 R) :=
  continuousOn_iff_continuous_domRestrict.2 h.isLocalHomeomorph.continuous

omit [FiniteDimensional ℝ E] in
/-- The map is injective near each point of the ball. -/
theorem exists_injOn {y : E} (hy : y ∈ ball (0 : E) R) :
    ∃ V ∈ 𝓝 y, V ⊆ ball 0 R ∧ InjOn F V := by
  obtain ⟨e, he, hFe⟩ := h.isLocalHomeomorph ⟨y, hy⟩
  refine ⟨Subtype.val '' e.source, (isOpen_ball.isOpenMap_subtype_val _ e.open_source).mem_nhds
    ⟨_, he, rfl⟩, fun _ ⟨w, _, hw⟩ => hw ▸ w.2, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  have h1 : (ball (0 : E) R).domRestrict F a = (ball (0 : E) R).domRestrict F b := hab
  rw [hFe] at h1
  rw [e.injOn ha hb h1]

omit [FiniteDimensional ℝ E] in
/-- **Uniqueness of lifts.** -/
theorem eqOn [T2Space M] {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {σ τ : X → E} (hσ : ContinuousOn σ s) (hτ : ContinuousOn τ s)
    (hσR : MapsTo σ s (ball 0 R)) (hτR : MapsTo τ s (ball 0 R))
    (hF : ∀ y ∈ s, F (σ y) = F (τ y)) {a : X} (ha : a ∈ s) (he : σ a = τ a) : EqOn σ τ s := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have hsep : IsSeparatedMap ((ball (0 : E) R).domRestrict F) :=
    fun x y _ hne => t2_separation hne
  have hc1 : Continuous fun y : s => (⟨σ y, hσR y.2⟩ : ball (0 : E) R) :=
    (continuousOn_iff_continuous_domRestrict.1 hσ).subtype_mk _
  have hc2 : Continuous fun y : s => (⟨τ y, hτR y.2⟩ : ball (0 : E) R) :=
    (continuousOn_iff_continuous_domRestrict.1 hτ).subtype_mk _
  have key := hsep.eq_of_comp_eq h.isLocalHomeomorph.isLocallyInjective hc1 hc2
    (funext fun y => hF y y.2) ⟨a, ha⟩ (Subtype.ext he)
  exact fun y hy => congrArg Subtype.val (congrFun key ⟨y, hy⟩)

omit [FiniteDimensional ℝ E] in
/-- The differential of a change of branch is within the factor `2` of an isometry. -/
theorem norm_le_norm_fderiv {G : E → E} {z : E} (hz : z ∈ ball (0 : E) R)
    (hGz : G z ∈ ball (0 : E) R) (hp : PullsBackNear g g G z) (v : E) :
    ‖v‖ ≤ 2 * ‖fderiv ℝ G z v‖ ∧ ‖fderiv ℝ G z v‖ ≤ 2 * ‖v‖ := by
  have e : g z v v = g (G z) (fderiv ℝ G z v) (fderiv ℝ G z v) := hp.self_of_nhds v v
  refine ⟨le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_,
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_⟩
  · rw [mul_pow]
    nlinarith [h.le_apply z hz v, h.apply_le _ hGz (fderiv ℝ G z v)]
  · rw [mul_pow]
    nlinarith [h.apply_le z hz v, h.le_apply _ hGz (fderiv ℝ G z v)]

omit [FiniteDimensional ℝ E] in
/-- A change of branch along a segment moves points by at most twice as much. -/
theorem norm_transition_sub_le {G : E → E} {a v : E} {I : Set ℝ} (hI : Convex ℝ I)
    (ha : ∀ t ∈ I, a + t • v ∈ ball (0 : E) R)
    (hG : ∀ t ∈ I, G (a + t • v) ∈ ball (0 : E) R ∧ ContDiffAt ℝ ∞ G (a + t • v) ∧
      PullsBackNear g g G (a + t • v))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ‖G (a + t • v) - G (a + s • v)‖ ≤ 2 * ‖v‖ * |t - s| := by
  have hd : ∀ u ∈ I, HasDerivWithinAt (fun u : ℝ => G (a + u • v))
      (fderiv ℝ G (a + u • v) v) I u := fun u hu => by
    have h1 : HasDerivAt (fun u : ℝ => a + u • v) v u := by
      simpa using ((hasDerivAt_id u).smul_const v).const_add a
    exact ((((hG u hu).2.1.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt u
      h1).hasDerivWithinAt
  simpa [Real.norm_eq_abs] using hI.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun u hu => (h.norm_le_norm_fderiv (ha u hu) (hG u hu).1 (hG u hu).2.2 v).2) hs ht

/-- **Lifts of segments.** -/
theorem exists_lift_segment [T2Space M] {a v z : E}
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a + t • v ∈ ball (0 : E) R) (hz : ‖z‖ + 2 * ‖v‖ < R)
    (hFz : F z = F a) :
    ∃ w : ℝ → E, w 0 = z ∧ ContinuousOn w (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, F (w t) = F (a + t • v) ∧ ‖w t - z‖ ≤ 2 * ‖v‖ := by
  -- partial lifts
  set S : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ w : ℝ → E, w 0 = z ∧
    (∀ s ∈ Icc 0 t, ∀ s' ∈ Icc 0 t, ‖w s' - w s‖ ≤ 2 * ‖v‖ * |s' - s|) ∧
    ∀ s ∈ Icc 0 t, F (w s) = F (a + s • v)}
  have hball : ∀ {w : ℝ → E} {t : ℝ}, t ≤ 1 → w 0 = z →
      (∀ s ∈ Icc 0 t, ∀ s' ∈ Icc 0 t, ‖w s' - w s‖ ≤ 2 * ‖v‖ * |s' - s|) →
      ∀ s ∈ Icc 0 t, ‖w s - z‖ ≤ 2 * ‖v‖ := by
    intro w t ht hw0 hw s hs
    have h1 := hw 0 ⟨le_rfl, hs.1.trans hs.2⟩ s hs
    rw [hw0, sub_zero, abs_of_nonneg hs.1] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity) (hs.2.trans ht))
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, fun _ => z, rfl, by
    intro s _ s' _
    rw [sub_self, norm_zero]
    positivity, fun s hs => by rw [le_antisymm hs.2 hs.1, zero_smul, add_zero, hFz]⟩
  have hSb : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  set T := sSup S
  have hT0 : 0 ≤ T := le_csSup hSb hS0
  have hT1 : T ≤ 1 := csSup_le ⟨0, hS0⟩ fun t ht => ht.1.2
  obtain ⟨tk, -, htk, htkS⟩ := exists_seq_tendsto_sSup ⟨0, hS0⟩ hSb
  choose hk01 wk hwk0 hwkL hwkF using htkS
  set y : ℕ → E := fun k => wk k (tk k)
  have hyK : ∀ k, y k ∈ closedBall (0 : E) (‖z‖ + 2 * ‖v‖) := fun k => by
    rw [mem_closedBall_zero_iff]
    have := hball (hk01 k).2 (hwk0 k) (hwkL k) _ ⟨(hk01 k).1, le_rfl⟩
    linarith [norm_le_norm_add_norm_sub' (y k) z, norm_sub_rev (y k) z]
  obtain ⟨y₀, hy₀, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hyK
  have hy₀R : y₀ ∈ ball (0 : E) R := closedBall_subset_ball hz hy₀
  have haT : a + T • v ∈ ball (0 : E) R := ha T ⟨hT0, hT1⟩
  have hcT : Tendsto (fun k => a + tk (φ k) • v) atTop (𝓝 (a + T • v)) :=
    tendsto_const_nhds.add ((htk.comp hφ.tendsto_atTop).smul_const v)
  have hF0 : F (a + T • v) = F y₀ := by
    refine tendsto_nhds_unique ((h.continuousOn.continuousAt
      (isOpen_ball.mem_nhds haT)).tendsto.comp hcT) ?_
    exact ((h.continuousOn.continuousAt (isOpen_ball.mem_nhds hy₀R)).tendsto.comp hlim).congr
      fun k => hwkF (φ k) _ ⟨(hk01 (φ k)).1, le_rfl⟩
  obtain ⟨G, hG0, hG⟩ := h.transition _ haT y₀ hy₀R hF0
  obtain ⟨V, hV, hVR, hVinj⟩ := h.exists_injOn hy₀R
  have hGc : ContinuousAt G (a + T • v) := hG.self_of_nhds.2.1.continuousAt
  have hline : ContinuousAt (fun s : ℝ => a + s • v) T := by fun_prop
  obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff.1
    (hline.eventually (hG.and (hGc.eventually_mem (by rw [hG0]; exact hV))))
  obtain ⟨k, hk1, hk2⟩ : ∃ k, |tk (φ k) - T| < η ∧ y (φ k) ∈ V := by
    have e1 : ∀ᶠ k in atTop, dist (tk (φ k)) T < η :=
      (htk.comp hφ.tendsto_atTop).eventually (ball_mem_nhds T hη)
    exact (e1.and (hlim.eventually hV)).exists
  set t := tk (φ k)
  set w := wk (φ k)
  have htT : t ≤ T := le_csSup hSb ⟨hk01 (φ k), w, hwk0 _, hwkL _, hwkF _⟩
  set t' := min 1 (T + η / 2)
  have htt' : t ≤ t' := le_min (hk01 (φ k)).2 (by linarith)
  have hin : ∀ s ∈ Icc t t', (F (G (a + s • v)) = F (a + s • v) ∧
      ContDiffAt ℝ ∞ G (a + s • v) ∧ PullsBackNear g g G (a + s • v)) ∧
      G (a + s • v) ∈ V := fun s hs => hnear (by
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [hs.1, (abs_lt.1 hk1).1]
    · linarith [hs.2, min_le_right 1 (T + η / 2)])
  have ht_eq : w t = G (a + t • v) := hVinj hk2 (hin t ⟨le_rfl, htt'⟩).2
    ((hwkF (φ k) t ⟨(hk01 _).1, le_rfl⟩).trans (hin t ⟨le_rfl, htt'⟩).1.1.symm)
  have hGle : ∀ s ∈ Icc t t', ∀ s' ∈ Icc t t',
      ‖G (a + s' • v) - G (a + s • v)‖ ≤ 2 * ‖v‖ * |s' - s| := fun s hs s' hs' =>
    h.norm_transition_sub_le (convex_Icc t t')
      (fun u hu => ha u ⟨(hk01 _).1.trans hu.1, hu.2.trans (min_le_left _ _)⟩)
      (fun u hu => ⟨hVR (hin u hu).2, (hin u hu).1.2⟩) hs hs'
  set w' : ℝ → E := fun s => if s ≤ t then w s else G (a + s • v)
  have hw'1 : ∀ s, s ≤ t → w' s = w s := fun s hs => if_pos hs
  have hw'2 : ∀ s, t ≤ s → w' s = G (a + s • v) := fun s hs => by
    rcases eq_or_lt_of_le hs with rfl | hlt
    · rw [hw'1 t le_rfl, ht_eq]
    · exact if_neg hlt.not_ge
  have ht'S : t' ∈ S := by
    refine ⟨⟨(hk01 (φ k)).1.trans htt', min_le_left _ _⟩, w', ?_, ?_, fun s hs => ?_⟩
    · rw [hw'1 0 (hk01 _).1]
      exact hwk0 _
    · suffices key : ∀ s ∈ Icc 0 t', ∀ s' ∈ Icc 0 t', s ≤ s' →
          ‖w' s' - w' s‖ ≤ 2 * ‖v‖ * |s' - s| by
        intro s hs s' hs'
        rcases le_total s s' with hle | hle
        · exact key s hs s' hs' hle
        · rw [norm_sub_rev, abs_sub_comm]
          exact key s' hs' s hs hle
      intro s hs s' hs' hle
      rcases le_total s' t with h2 | h2
      · rw [hw'1 s (hle.trans h2), hw'1 s' h2]
        exact hwkL _ s ⟨hs.1, hle.trans h2⟩ s' ⟨hs'.1, h2⟩
      rcases le_total t s with h1 | h1
      · rw [hw'2 s h1, hw'2 s' h2]
        exact hGle s ⟨h1, hs.2⟩ s' ⟨h2, hs'.2⟩
      · rw [hw'1 s h1, hw'2 s' h2]
        have e1 := hwkL _ s ⟨hs.1, h1⟩ t ⟨(hk01 _).1, le_rfl⟩
        have e2 := hGle t ⟨le_rfl, htt'⟩ s' ⟨h2, hs'.2⟩
        rw [abs_of_nonneg (sub_nonneg.2 h1)] at e1
        rw [abs_of_nonneg (sub_nonneg.2 h2), ← ht_eq] at e2
        rw [abs_of_nonneg (sub_nonneg.2 hle)]
        have e3 := norm_sub_le_norm_sub_add_norm_sub (G (a + s' • v)) (w t) (w s)
        linarith
    · rcases le_total s t with hst | hst
      · rw [hw'1 s hst]
        exact hwkF _ s ⟨hs.1, hst⟩
      · rw [hw'2 s hst]
        exact (hin s ⟨hst, hs.2⟩).1.1
  have hTeq : t' = 1 := min_eq_left (by
    by_contra hlt
    push Not at hlt
    linarith [le_csSup hSb ht'S, show t' = T + η / 2 from min_eq_right hlt.le])
  obtain ⟨-, w₁, hw₁0, hw₁L, hw₁F⟩ := hTeq ▸ ht'S
  refine ⟨w₁, hw₁0, ?_, fun s hs => ⟨hw₁F s hs, hball le_rfl hw₁0 hw₁L s hs⟩⟩
  exact (LipschitzOnWith.of_dist_le_mul (K := (2 * ‖v‖).toNNReal) fun s hs s' hs' => by
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact hw₁L s' hs' s hs).continuousOn

/-- **Sheets.** The map `F` near `a` lifts from every preimage `z` of `F a`. -/
theorem exists_sheet [T2Space M] {a z : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ball a ρ ⊆ ball 0 R) (hz : ‖z‖ + 2 * ρ < R) (hFz : F z = F a) :
    ∃ τ : E → E, τ a = z ∧ ContinuousOn τ (ball a ρ) ∧ MapsTo τ (ball a ρ) (ball 0 R) ∧
      (∀ y ∈ ball a ρ, F (τ y) = F y) ∧ ∀ y ∈ ball a ρ, ‖τ y - z‖ ≤ 2 * ‖y - a‖ := by
  have hseg : ∀ y ∈ ball a ρ, ∀ t ∈ Icc (0 : ℝ) 1, a + t • (y - a) ∈ ball (0 : E) R :=
    fun y hy t ht => hb ((convex_ball a ρ).add_smul_sub_mem (mem_ball_self hρ) hy ht)
  have hv : ∀ y ∈ ball a ρ, ‖z‖ + 2 * ‖y - a‖ < R := fun y hy => by
    linarith [mem_ball_iff_norm.1 hy]
  choose w hw0 hwc hw using fun y : ball a ρ =>
    h.exists_lift_segment (hseg y y.2) (hv y y.2) hFz
  have hwR : ∀ (y : ball a ρ), ∀ t ∈ Icc (0 : ℝ) 1, w y t ∈ ball (0 : E) R := fun y t ht => by
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' (w y t) z, norm_sub_rev (w y t) z, (hw y t ht).2,
      hv y y.2]
  let f : C(unitInterval × ball a ρ, M) :=
    ⟨fun p => F (a + (p.1 : ℝ) • ((p.2 : E) - a)), h.continuousOn.comp_continuous
      (by fun_prop) fun p => hseg _ p.2.2 _ p.1.2⟩
  let L : unitInterval × ball a ρ → ball (0 : E) R := fun p => ⟨w p.2 p.1, hwR p.2 p.1 p.1.2⟩
  have hL : Continuous L := h.isLocalHomeomorph.continuous_lift
    (fun _ _ _ hne => t2_separation hne) f (funext fun p => (hw p.2 p.1 p.1.2).1)
    ((continuous_const (y := (⟨z, by rw [mem_ball_zero_iff]; linarith⟩ : ball (0 : E) R))).congr
      fun y => Subtype.ext (hw0 y).symm)
    (fun y => ((hwc y).comp_continuous continuous_subtype_val fun t => t.2).subtype_mk _)
  classical
  refine ⟨fun y => if hy : y ∈ ball a ρ then w ⟨y, hy⟩ 1 else z, ?_, ?_, fun y hy => ?_,
    fun y hy => ?_, fun y hy => ?_⟩
  · simp only [mem_ball_self hρ, dite_true]
    have h1 := (hw ⟨a, mem_ball_self hρ⟩ 1 ⟨zero_le_one, le_rfl⟩).2
    simpa [sub_eq_zero] using h1
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (hL.comp (continuous_const.prodMk continuous_id :
      Continuous fun y : ball a ρ => ((1 : unitInterval), y)))).congr fun y => ?_
    simp [L, Set.domRestrict, y.2]
  · simp only [hy, dite_true]
    exact hwR _ 1 ⟨zero_le_one, le_rfl⟩
  · simp only [hy, dite_true]
    simpa using (hw ⟨y, hy⟩ 1 ⟨zero_le_one, le_rfl⟩).1
  · simp only [hy, dite_true]
    exact (hw ⟨y, hy⟩ 1 ⟨zero_le_one, le_rfl⟩).2

omit [FiniteDimensional ℝ E] in
/-- A continuous lift of `F` is near each point a change of branch. -/
theorem exists_eq_transition {τ : E → E} {U : Set E} (hU : IsOpen U) (hUR : U ⊆ ball 0 R)
    (hτc : ContinuousOn τ U) (hτR : MapsTo τ U (ball 0 R)) (hτF : ∀ y ∈ U, F (τ y) = F y)
    {y : E} (hy : y ∈ U) : ContDiffAt ℝ ∞ τ y ∧ PullsBackNear g g τ y := by
  obtain ⟨G, hG0, hG⟩ := h.transition y (hUR hy) (τ y) (hτR hy) (hτF y hy).symm
  obtain ⟨V, hV, -, hVinj⟩ := h.exists_injOn (hτR hy)
  have he : τ =ᶠ[𝓝 y] G := by
    filter_upwards [hG, hU.mem_nhds hy,
      (hτc.continuousAt (hU.mem_nhds hy)).eventually_mem hV,
      hG.self_of_nhds.2.1.continuousAt.eventually_mem (by rw [hG0]; exact hV)]
      with z h1 h2 h3 h4 using hVinj h3 h4 ((hτF z h2).trans h1.1.symm)
  exact ⟨hG.self_of_nhds.2.1.congr_of_eventuallyEq he, hG.self_of_nhds.2.2.congr he⟩

end IsBranched

end Riemannian
