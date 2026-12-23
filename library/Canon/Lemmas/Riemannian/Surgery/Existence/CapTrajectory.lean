/-
Bounds along the trajectories of a cap from bounds near one of them.
-/
import Canon.Lemmas.Riemannian.Geometrisation.ChartDistance
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CapBounds
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.EarlierHistory
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BlowUpFlow
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.CapRescaling

/-!
# Trajectories in a cap

While `R` is bounded on the scale of a cap, the points of a fixed ball of its coordinates stay at a
distance of the order of the radius of the cap from each other. So a bound of the rate near the
trajectory of one of them continues bounds of `R` on such a ball forwards in time.

* `Riemannian.Surgery.History.mem_ballBack_of_segment`: a segment of a parametrisation and the
  balls followed backwards.
* `Riemannian.StandardCap.exists_capCoord_le`: the cap is bounded by a multiple of the flat metric.
* `Riemannian.Surgery.History.exists_family_bounds`, `exists_family_le`: the metrics against the
  cap and the flat one.
* `Riemannian.Surgery.History.exists_scalBack_le_two_mul_of_rate_near`: the continuation.

Route: at a first time at which `R` doubles, the rate holds before, so it did not double.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space Form)

/-- The standard cap is bounded by a multiple of the flat metric. -/
theorem StandardCap.exists_capCoord_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y v : Space 3, StandardCap.capCoord y v v ≤ M * ‖v‖ ^ 2 := by
  obtain ⟨c, hc, hb⟩ := Coord.exists_bounds_of_isMetricOn StandardCap.isMetricOn_capCoord
    (isCompact_closedBall (0 : Space 3) 1) (subset_univ _)
  refine ⟨max c⁻¹ 2, le_max_of_le_right two_pos.le, fun y v => ?_⟩
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · exact ((hb y (mem_closedBall_zero_iff.2 hy) v).2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · rw [StandardCap.capCoord_of_one_le hy.le, real_inner_self_eq_norm_sq]
    refine mul_le_mul_of_nonneg_right ((le_max_right _ _).trans' ?_) (sq_nonneg _)
    rw [div_le_iff₀ (by positivity)]
    nlinarith

namespace Surgery.History

universe u

/-- If the metric at the time `t`, seen through a parametrisation by unscathed points, moves the
segment from `z` to `y` less than `d`, the image of `y` is in the ball of radius `d` about that of
`z` followed back to `t`. -/
theorem mem_ballBack_of_segment {P : SurgeryParams} {s t : ℝ} :
    ∀ {S : Stage.{u}} {H : History S} {φ : Space 3 → S.space.carrier} {V : Set (Space 3)},
      H.IsBubblingOff P → IsOpen V → ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V →
      (∀ p ∈ V, H.IsUnscathed s (φ p)) → t ∈ Icc s S.finish →
      ∀ {y z : Space 3} {b d : ℝ}, segment ℝ z y ⊆ V → 0 ≤ b → b < d →
      (∀ p ∈ segment ℝ z y, H.family φ t p (y - z) (y - z) ≤ b ^ 2) →
        φ y ∈ H.ballBack t (φ z) d := by
  have hstage : ∀ {B : Stage.{u}} {φ : Space 3 → B.space.carrier} {V : Set (Space 3)}, IsOpen V →
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V → ∀ {y z : Space 3} {b d : ℝ}, segment ℝ z y ⊆ V → 0 ≤ b →
      b < d → (∀ p ∈ segment ℝ z y, pullback (B.metric t) φ p (y - z) (y - z) ≤ b ^ 2) →
        φ y ∈ Riemannian.ball (B.metric t) (φ z) d := by
    intro B φ V hV hφ y z b d hseg hb hbd hle
    let _ : RiemannianBundle (fun x : B.space.carrier => TangentSpace (𝓡 3) x) :=
      ⟨(B.metric t).toRiemannianMetric⟩
    refine lt_of_le_of_lt (Manifold.riemannianEDist_le_of_segment (a := ENNReal.ofReal b)
      (fun p hp => (hφ.contMDiffAt (hV.mem_nhds (hseg hp))).of_le (by simp)) fun p hp => ?_)
      ((ENNReal.ofReal_lt_ofReal_iff (hb.trans_lt hbd)).2 hbd)
    rw [enorm_tangentSpace_eq (B.metric t)]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨hb, hle p hp⟩)
  intro S H
  induction H with
  | start S =>
    intro φ V _ hV hφ _ _ y z b d hseg hb hbd hle
    exact hstage hV hφ hseg hb hbd hle
  | @surgery A H B old ih =>
    intro φ V hH hV hφ hu ht y z b d hseg hb hbd hle
    rcases le_or_gt B.start t with hBt | hBt
    · rw [ballBack, if_pos hBt]
      exact hstage hV hφ hseg hb hbd fun p hp => by
        simpa only [family_eq_of_start_le hBt] using hle p hp
    have hsB : s < B.start := ht.1.trans_lt hBt
    have hold : ∀ p ∈ V, φ p ∈ old.source ∧ H.IsUnscathed s (old (φ p)) := fun p hp =>
      (hu p hp).resolve_left hsB.not_ge
    rw [ballBack, if_neg hBt.not_ge]
    refine ⟨(hold y (hseg (right_mem_segment ℝ z y))).1, ih (φ := old ∘ φ) hH.1 hV
      (hH.2.1.contMDiffOn_old.comp hφ fun p hp => (hold p hp).1) (fun p hp => (hold p hp).2)
      ⟨ht.1, hBt.le.trans hH.2.1.time_eq.le⟩ hseg hb hbd fun p hp => ?_⟩
    have h := hle p hp
    rwa [show (History.surgery H B old).family φ t = H.family (old ∘ φ) t from if_neg hBt.not_ge]
      at h

/-- **Comparison with the cap.** While `R ≤ B W` at a point of the coordinates of a cap, for the
time `θ / W` at most and `W (1 + s) ≥ 1`, the metric there at the scale of the cap is within a
factor of the standard cap. -/
theorem exists_family_bounds (B θ : ℝ) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ 1 → ∀ {S : Stage.{u}} {H : History S}
      {s Q r : ℝ} {ι : Space 3 → S.space.carrier}, H.IsBubblingOff P →
      H.IsCapChart s P.δ Q r ι → 0 < Q → 0 ≤ s → ∀ {W : ℝ}, 0 < W → 1 ≤ W * (1 + s) →
      ∀ t ∈ Icc s S.finish, (t - s) * W ≤ θ → ∀ y ∈ Metric.ball (0 : Space 3) r,
      (∀ u ∈ Icc s t, Coord.scal (H.family ι u) y ≤ B * W) →
        ∀ v, StandardCap.capCoord y v v ≤ N * (Q * H.family ι t y v v) ∧
          Q * H.family ι t y v v ≤ N * StandardCap.capCoord y v v := by
  obtain ⟨D, hD⟩ := HamiltonIvey.IsPinchedIn.exists_derivSq_zero_smul_le B
  set E : ℝ := Real.exp (2 * √(9 * |D|) * |θ|)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  refine ⟨2 * E, by linarith,
    fun {P} hδ hδ1 {S H s Q r ι} hH hι hQ hs {W} hW hWs t ht hθ y hy hb v => ?_⟩
  have hflow := hι.isFlowOn_capFlow hH hW
  have hτ : (t - s) * W ∈ Icc 0 ((S.finish - s) * W) :=
    ⟨mul_nonneg (sub_nonneg.2 ht.1) hW.le, mul_le_mul_of_nonneg_right (by linarith [ht.2]) hW.le⟩
  have hRic : ∀ u ∈ Icc 0 ((t - s) * W), Coord.compSq (H.capFlow s W ι u)
      (Coord.ricComp (H.capFlow s W ι u)) y ≤ 9 * |D| := fun u hu => by
    refine (Coord.compSq_covIter_ricComp_le (hflow.isMetricOn u) hy 0).trans ?_
    obtain ⟨g, V, w, hg, hyV, hw, hp, hR, he⟩ := hι.exists_pinched_capFlow hH hW hs
      ⟨hu.1, hu.2.trans hτ.2⟩ hy (B := B) (hb _ ⟨le_add_of_nonneg_left
        (mul_nonneg (inv_pos.2 hW).le hu.1), by
          rw [← le_sub_iff_add_le, inv_mul_eq_div, div_le_iff₀ hW]
          exact hu.2⟩)
    rw [he]
    push_cast
    linarith [(hD g V y w _ hp hg hyV hw hWs hR).trans (le_abs_self D)]
  have hclose := hι.close 0 (by exact_mod_cast (inv_pos.2 hδ).le) y hy
  rw [norm_iteratedFDeriv_zero, add_zero] at hclose
  have h0 := StandardCap.half_le_and_le_two_mul_of_close
    (G := fun z => Q • H.family ι s z) hδ1 hclose v
  simp only [_root_.smul_apply, smul_eq_mul] at h0
  have hflow' := hflow.mono (Icc_subset_Icc_right hτ.2)
  have hI0 := left_mem_Icc.2 hτ.1
  have hI1 := right_mem_Icc.2 hτ.1
  have h1 := hflow'.apply_le_exp_mul subset_rfl hy hRic hI0 hI1 v
  have h2 := hflow'.apply_le_exp_mul subset_rfl hy hRic hI1 hI0 v
  have hend : H.capFlow s W ι ((t - s) * W) y v v = W * H.family ι t y v v := by
    have e : W⁻¹ * ((t - s) * W) + s = t := by field_simp; ring
    rw [capFlow, e, max_eq_right ht.1]
    rfl
  simp only [hend, capFlow_zero, sub_zero, zero_sub, abs_neg, abs_of_nonneg hτ.1,
    _root_.smul_apply, smul_eq_mul, ← mul_assoc _ W, mul_comm (Real.exp _) W, mul_assoc W,
    mul_le_mul_iff_right₀ hW] at h1 h2
  have hexp : Real.exp (2 * √(9 * |D|) * ((t - s) * W)) ≤ E :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hθ.trans (le_abs_self θ)) (by positivity))
  have hcap0 : 0 ≤ StandardCap.capCoord y v v :=
    (mul_nonneg (div_nonneg zero_le_two (by positivity)) (sq_nonneg _)).trans
      (StandardCap.two_div_mul_le_capCoord y v)
  have hp0 : 0 ≤ H.family ι s y v v :=
    nonneg_of_mul_nonneg_right (by linarith [h0.1] : 0 ≤ Q * H.family ι s y v v) hQ
  have hp1 : 0 ≤ H.family ι t y v v :=
    nonneg_of_mul_nonneg_right (hp0.trans h2) (Real.exp_pos _)
  constructor
  · have := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right hexp hp1)) hQ.le
    linarith [h0.1]
  · have := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hexp hp0)) hQ.le
    have := mul_le_mul_of_nonneg_left h0.2 (zero_le_one.trans hE)
    linarith

/-- **The cap against the flat metric.** While `R ≤ B Q` at a point of the coordinates of a cap of
scale `Q`, up to the age `θ`, the metric there is at most a multiple of `Q⁻¹` times the flat
one. -/
theorem exists_family_le (B θ : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ 1 → ∀ {S : Stage.{u}} {H : History S}
      {s Q r : ℝ} {ι : Space 3 → S.space.carrier}, H.IsBubblingOff P →
      H.IsCapChart s P.δ Q r ι → 0 < Q → 0 ≤ s → 1 ≤ Q * (1 + s) →
      ∀ t ∈ Icc s S.finish, (t - s) * Q ≤ θ → ∀ y ∈ Metric.ball (0 : Space 3) r,
      (∀ u ∈ Icc s t, H.scalBack u (ι y) ≤ B * Q) →
        ∀ v, Q * H.family ι t y v v ≤ Λ ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨N, hN, hbd⟩ := exists_family_bounds.{u} B θ
  obtain ⟨M, hM, hcap⟩ := StandardCap.exists_capCoord_le
  refine ⟨√(N * M), Real.sqrt_nonneg _,
    fun {P} hδ hδ1 {S H s Q r ι} hH hι hQ hs hW t ht hθ y hy hb v => ?_⟩
  rw [Real.sq_sqrt (by positivity), mul_assoc]
  refine (hbd hδ hδ1 hH hι hQ hs hQ hW t ht hθ y hy (fun u hu => ?_) v).2.trans
    (mul_le_mul_of_nonneg_left (hcap y v) (zero_le_one.trans hN))
  rw [(hH.curvature_family Metric.isOpen_ball hι.contMDiffOn hι.injective_mfderiv hι.unscathed
    ⟨hu.1, hu.2.trans ht.2⟩ hy).1]
  exact hb u hu

/-- **A first doubling time.** Let `R ≤ Q` at the time `a` on a compact set of unscathed points,
and let `|ΔR + 2|Ric|²| ≤ C R²` hold along their trajectories where `R ≥ Q`, as long as
`R ≤ 2 Q` has held since `a`. Then `R ≤ 2 Q` for the time `1 / (4 C Q)`. -/
theorem scalBack_le_two_mul_of_guarded_rate {P : SurgeryParams} {S : Stage.{u}} {H : History S}
    (hH : H.IsBubblingOff P) {φ : Space 3 → S.space.carrier} {V K : Set (Space 3)} (hV : IsOpen V)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V)
    (hinj : ∀ p ∈ V, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ p)) {a C Q : ℝ}
    (hu : ∀ p ∈ V, H.IsUnscathed a (φ p)) (hK : IsCompact K) (hKV : K ⊆ V) (hC : 0 ≤ C)
    (hQ : 0 < Q) (hsmall : C * Q * (S.finish - a) ≤ 1 / 4)
    (hinit : ∀ p ∈ K, H.scalBack a (φ p) ≤ Q)
    (hrate : ∀ t ∈ Ioo a S.finish, (∀ u ∈ Icc a t, ∀ p ∈ K, H.scalBack u (φ p) ≤ 2 * Q) →
      ∀ p ∈ K, H.valueBack (fun S' t x => S'.start < t → Q ≤ Global.scal (S'.metric t) x →
        |Global.lap (S'.metric t) (Global.scal (S'.metric t)) x +
          2 * Global.ricNormSq (S'.metric t) x| ≤ C * Global.scal (S'.metric t) x ^ 2) t (φ p)) :
    ∀ t ∈ Icc a S.finish, ∀ p ∈ K, H.scalBack t (φ p) ≤ 2 * Q := by
  intro t ht p hp
  rcases ht.1.eq_or_lt with rfl | hat
  · linarith [hinit p hp]
  set f : ℝ × Space 3 → ℝ := fun x => Coord.scal (H.family φ (max a x.1)) x.2
  have hfe : ∀ u ∈ Icc a S.finish, ∀ p ∈ K, f (u, p) = H.scalBack u (φ p) := fun u hu' p hp => by
    simp only [f, max_eq_right hu'.1]
    exact (hH.curvature_family hV hφ hinj hu hu' (hKV hp)).1
  have hfc : ContinuousOn f (Icc a S.finish ×ˢ K) :=
    ((hH.isFlowOn_family hV hφ hinj hu).isMetricFamilyOn ordConnected_Icc
      ⟨a, left_mem_Icc.2 (ht.1.trans ht.2), t, ht, hat.ne⟩).contDiffOn_scal.continuousOn.mono
        (prod_mono_right hKV)
  have hZ : IsCompact ((Icc a S.finish ×ˢ K) ∩ f ⁻¹' Ici (2 * Q)) :=
    (isCompact_Icc.prod hK).of_isClosed_subset
      (hfc.preimage_isClosed_of_isClosed (isClosed_Icc.prod hK.isClosed) isClosed_Ici)
      inter_subset_left
  rcases eq_empty_or_nonempty ((Icc a S.finish ×ˢ K) ∩ f ⁻¹' Ici (2 * Q)) with hemp | hne
  · rw [← hfe t ht p hp]
    by_contra hlt
    exact (hemp.le (show (t, p) ∈ _ from ⟨⟨ht, hp⟩, (not_le.1 hlt).le⟩)).elim
  obtain ⟨⟨c, p₀⟩, ⟨⟨hc, hp₀⟩, hf₀⟩, hmin⟩ := hZ.exists_isMinOn hne continuous_fst.continuousOn
  exfalso
  have hc₀ : 2 * Q ≤ H.scalBack c (φ p₀) := (hfe c hc p₀ hp₀) ▸ hf₀
  have hca : a < c := hc.1.lt_of_ne fun h => by
    subst h
    linarith [hinit p₀ hp₀]
  have hbefore : ∀ u ∈ Ioo a c, ∀ v ∈ Icc a u, ∀ q ∈ K, H.scalBack v (φ q) ≤ 2 * Q :=
    fun u hu' v hv q hq => by
      by_contra hlt
      have hv' : v ∈ Icc a S.finish := ⟨hv.1, hv.2.trans (hu'.2.le.trans hc.2)⟩
      have : c ≤ v := hmin (show (v, q) ∈ _ from
        ⟨⟨hv', hq⟩, (not_le.1 hlt).le.trans_eq (hfe v hv' q hq).symm⟩)
      linarith [hv.2, hu'.2]
  have hsm : C * Q * (c - a) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith [hc.2]) (mul_nonneg hC hQ.le)).trans hsmall
  have h := scalBack_le_div_of_valueBack_rate hC hH
    (fun u hu' => hrate u ⟨hu'.1, hu'.2.trans_le hc.2⟩ (hbefore u hu') p₀ hp₀)
    hQ le_rfl (hu p₀ (hKV hp₀)) hca.le hc.2 (hsm.trans_lt (by norm_num)) (hinit p₀ hp₀)
  rw [le_div_iff₀ (by linarith)] at h
  nlinarith

/-- **Continuation in a cap.** Where the rate is bounded near the trajectory of a point of the unit
ball of the coordinates of a cap, at a distance depending on `L`, a bound `q Q` of `R` on a ball
of radius at most `L` at a time `a`, with `2 q Q` before, gives `2 q Q` for the time `1 / (4 C q Q)`
afterwards, for ages at most `θ`. -/
theorem exists_scalBack_le_two_mul_of_rate_near (q θ L : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ 1 → ∀ {S : Stage.{u}} {H : History S}
      {s Q r C a : ℝ} {ι : Space 3 → S.space.carrier} {z : Space 3}, H.IsBubblingOff P →
      H.IsCapChart s P.δ Q r ι → r ≤ L → ‖z‖ < r → 0 < Q → 0 < q → 0 ≤ C → 0 ≤ s →
      1 ≤ Q * (1 + s) → a ∈ Icc s S.finish → (S.finish - s) * Q ≤ θ →
      C * q * ((S.finish - a) * Q) ≤ 1 / 4 →
      (∀ t ∈ Ioo a S.finish, H.valueBack (fun S' t x => S'.start < t →
        ∀ x₁ ∈ Riemannian.ball (S'.metric t) x (A / √Q), q * Q ≤ Global.scal (S'.metric t) x₁ →
          |Global.lap (S'.metric t) (Global.scal (S'.metric t)) x₁ +
            2 * Global.ricNormSq (S'.metric t) x₁| ≤ C * Global.scal (S'.metric t) x₁ ^ 2)
        t (ι z)) →
      (∀ u ∈ Icc s a, ∀ y ∈ Metric.ball (0 : Space 3) r, H.scalBack u (ι y) ≤ 2 * q * Q) →
      (∀ y ∈ Metric.ball (0 : Space 3) r, H.scalBack a (ι y) ≤ q * Q) →
      ∀ u ∈ Icc s S.finish, ∀ y ∈ Metric.ball (0 : Space 3) r,
        H.scalBack u (ι y) ≤ 2 * q * Q := by
  obtain ⟨Λ, hΛ, hle⟩ := exists_family_le.{u} (2 * q) θ
  refine ⟨2 * Λ * |L| + 1, by positivity, fun {P} hδ hδ1 {S H s Q r C a ι z} hH hι hLr hz hQ hq
    hC hs hW ha hθ hsmall hrate hlow hat u hu y hy => ?_⟩
  rcases le_or_gt u a with hua | hua
  · exact hlow u ⟨hu.1, hua⟩ y hy
  set ρ : ℝ := max ‖y‖ ‖z‖
  have hρr : ρ < r := max_lt (mem_ball_zero_iff.1 hy) hz
  have hsub : Metric.closedBall (0 : Space 3) ρ ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball hρr
  have hzρ : z ∈ Metric.closedBall (0 : Space 3) ρ := mem_closedBall_zero_iff.2 (le_max_right _ _)
  rw [mul_assoc]
  refine scalBack_le_two_mul_of_guarded_rate hH (Q := q * Q) Metric.isOpen_ball hι.contMDiffOn
    hι.injective_mfderiv (fun p hp => (hι.unscathed p hp).mono ha.1) (isCompact_closedBall 0 ρ)
    hsub hC (mul_pos hq hQ) (by linarith) (fun p hp => hat p (hsub hp)) (fun t ht hg p hp => ?_)
    u ⟨hua.le, hu.2⟩ y (mem_closedBall_zero_iff.2 (le_max_left _ _))
  have hseg : segment ℝ z p ⊆ Metric.closedBall (0 : Space 3) ρ :=
    (convex_closedBall 0 ρ).segment_subset hzρ hp
  have hb : ∀ w ∈ segment ℝ z p,
      H.family ι t w (p - z) (p - z) ≤ (2 * Λ * |L| / √Q) ^ 2 := fun w hw => by
    have h := hle hδ hδ1 hH hι hQ hs hW t ⟨ha.1.trans ht.1.le, ht.2.le⟩
      ((mul_le_mul_of_nonneg_right (by linarith [ht.2]) hQ.le).trans hθ) w (hsub (hseg hw))
      (fun v hv => (le_or_gt v a).elim (fun hva => hlow v ⟨hv.1, hva⟩ w (hsub (hseg hw)))
        fun hva => (hg v ⟨hva.le, hv.2⟩ w (hseg hw)).trans_eq (mul_assoc 2 q Q).symm) (p - z)
    rw [div_pow, Real.sq_sqrt hQ.le, le_div_iff₀ hQ]
    have hpz : ‖p - z‖ ≤ 2 * |L| := by
      have := norm_sub_le p z
      have := mem_closedBall_zero_iff.1 hp
      linarith [le_abs_self L, hρr.le.trans hLr]
    calc H.family ι t w (p - z) (p - z) * Q ≤ Λ ^ 2 * ‖p - z‖ ^ 2 := by linarith
      _ ≤ Λ ^ 2 * (2 * |L|) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hpz 2) (sq_nonneg Λ)
      _ = (2 * Λ * |L|) ^ 2 := by ring
  have hmem := mem_ballBack_of_segment hH Metric.isOpen_ball hι.contMDiffOn hι.unscathed
    ⟨ha.1.trans ht.1.le, ht.2.le⟩ (d := (2 * Λ * |L| + 1) / √Q)
    (hseg.trans hsub) (by positivity)
    (div_lt_div_of_pos_right (lt_add_one _) (Real.sqrt_pos.2 hQ)) hb
  exact valueBack_of_mem_ballBack
    (valueBack_mono_at (fun S' x h x₁ hx₁ hst => h hst x₁ hx₁) (hrate t ht)) hmem

end Surgery.History

end Riemannian

end
