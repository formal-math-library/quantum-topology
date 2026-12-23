/-
Volumes of balls backwards along a history.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostGeometric
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BallBack
import Canon.Lemmas.Riemannian.HamiltonIvey.Comparison
import Canon.Lemmas.Riemannian.HamiltonIvey.Relative

/-!
# Volume backwards in time

Where `Ric ≥ -k g` lengths grow at most like `exp (k t)` along the flow.  So a set of volume `V` at
a time that stays in controlled balls back to an earlier time had volume at least
`exp (-3 k (t - u)) V` at the time `u`, also across surgeries, which are isometries there.

* `Riemannian.Surgery.neg_mul_le_ricciTensor_of_sectionalCurvature`: `sec ≥ -k` gives
  `Ric ≥ -2 k g`.
* `Riemannian.IsRicciFlowOn.inner_le_exp_mul_of_neg_le`: lengths along the flow.
* `Riemannian.IsRicciFlowOn.volumeMeasure_le_exp_mul`: volumes along the flow.
* `Riemannian.Surgery.History.le_volume_valueBack`: volumes along a history.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set MeasureTheory
open Geometrisation (CurvatureMemOn)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace IsRicciFlowOn

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {s t C : ℝ}

/-- Where `Ric ≥ -C g` the squared length of a vector grows at most like `exp (2 C t)`. -/
theorem inner_le_exp_mul_of_neg_le (hg : IsRicciFlowOn g (Icc s t)) (hst : s ≤ t) {x : M}
    {v : TangentSpace (𝓡 n) x}
    (hR : ∀ u ∈ Icc s t, -C * (g u).inner x v v ≤ ricciTensor (g u) x v v) :
    (g t).inner x v v ≤ Real.exp (2 * C * (t - s)) * (g s).inner x v v := by
  have he : ∀ u ∈ Icc s t, HasDerivWithinAt
      (fun u => Real.exp (-(2 * C) * u) * (g u).inner x v v)
      (Real.exp (-(2 * C) * u) * (-(2 * C) * (g u).inner x v v +
        -2 * ricciTensor (g u) x v v)) (Icc s t) u := fun u hu => by
    refine ((((hasDerivAt_id u).const_mul (-(2 * C))).exp.hasDerivWithinAt).mul
      (hg.hasDerivWithinAt_inner u hu x v v)).congr_deriv ?_
    simp only [id, mul_one]
    ring
  have hint : ∀ u ∈ interior (Icc s t), u ∈ Icc s t := fun u hu => interior_subset hu
  have h := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
    (fun u hu => (he u hu).continuousWithinAt)
    (fun u hu => (he u (hint u hu)).mono interior_subset) (fun u hu =>
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hR u (hint u hu)]))
    (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (Real.exp_pos (-(2 * C) * t))
  rw [← mul_assoc, ← Real.exp_add]
  exact congrArg (fun z => Real.exp z * (g s).inner x v v) (by ring)

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Where `Ric ≥ -C g` on an open set the volumes of its compact subsets grow at most like
`exp (n C t)`. -/
theorem volumeMeasure_le_exp_mul (hg : IsRicciFlowOn g (Icc s t)) (hst : s ≤ t) {O : Set M}
    (hO : IsOpen O)
    (hR : ∀ u ∈ Icc s t, ∀ x ∈ O, ∀ v, -C * (g u).inner x v v ≤ ricciTensor (g u) x v v)
    {K : Set M} (hK : IsCompact K) (hKO : K ⊆ O) :
    Riemannian.volumeMeasure (g t) K ≤
      ENNReal.ofReal (Real.exp (C * (t - s))) ^ n * Riemannian.volumeMeasure (g s) K := by
  set Φ := OpenPartialHomeomorph.ofSet O hO
  have hid : ∀ x v, Global.comapForm (g t) Φ x v v = (g t).inner x v v := fun x v => by
    rw [Global.comapForm_apply]
    show (g t).inner x (mfderiv (𝓡 n) (𝓡 n) id x v) (mfderiv (𝓡 n) (𝓡 n) id x v) = _
    rw [mfderiv_id]
    rfl
  have h := volumeMeasure_image_le (g := g s) (h := g t) (Φ := Φ) contMDiffOn_id
    (Real.exp_pos (C * (t - s))).le (fun x hx v => ?_) hK hKO
  · simpa [Φ] using h
  · rw [hid, ← Real.exp_nat_mul]
    refine (hg.inner_le_exp_mul_of_neg_le hst fun u hu => hR u hu x hx v).trans_eq ?_
    push_cast
    ring_nf

end IsRicciFlowOn

namespace Surgery

open Coord (Space)

universe u

/-- Where `sec ≥ -k`, `Ric ≥ -2 k g`. -/
theorem neg_mul_le_ricciTensor_of_sectionalCurvature {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {z : M} {k : ℝ}
    (hK : ∀ a b : Space 3, LinearIndependent ℝ ![a, b] →
      -k ≤ sectionalCurvature (Global.chartG g z) (Global.chartPt z) a b)
    (v : TangentSpace (𝓡 3) z) : -(2 * k) * g.inner z v v ≤ ricciTensor g z v v := by
  have he := chart_mem_atlas (Space 3) z
  have hz := mem_chart_source (Space 3) z
  rw [ricciTensor_eq_ricci g he hz, ← chartMetric_apply_mfderiv g he hz v v]
  exact HamiltonIvey.neg_mul_le_ricci_of_defect_le (Global.isMetricOn_chartG g z)
    (Global.chartPt_mem (n := 3) z)
    (fun w hw => ((HamiltonIvey.forall_le_sectionalCurvature_iff (Global.isMetricOn_chartG g z)
      (Global.chartPt_mem (n := 3) z)).1 hK w hw).trans_eq (by ring)) _

/-- `sec ≥ -k` at a point gives `Ric ≥ -2 k g` there. -/
theorem neg_mul_le_ricciTensor_of_curvatureMemOn {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {z : M} {k : ℝ} (h : CurvatureMemOn g {z} (Ici (-k))) (v : TangentSpace (𝓡 3) z) :
    -(2 * k) * g.inner z v v ≤ ricciTensor g z v v :=
  neg_mul_le_ricciTensor_of_sectionalCurvature
    (fun a b hab => h z rfl _ (chart_mem_atlas _ z) (mem_chart_source _ z) a b hab) v

namespace History

variable {P : SurgeryParams} {S : Stage.{u}} {H : History S} {a r : ℝ}
  {good : ∀ B : Stage.{u}, B.space.carrier → Prop} {p : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop}

/-- **Volume along a history.** The property `p` gives `Ric ≥ -k g`.  A compact set of the last
stage inside an open set that stays in the balls of radius `r` about an unscathed point back to
the time `u`, and lies in the ball of radius `c` there, gives that ball volume at least
`exp (-3 k (t - u))` times its own at the time `t`. -/
theorem le_volume_valueBack (hH : H.IsBubblingOff P)
    (hsrc : ∀ {A B : Stage.{u}} {old : OpenPartialHomeomorph B.space.carrier A.space.carrier},
      IsSurgery P A B old → ∀ z, good B z → Riemannian.ball (B.metric B.start) z r ⊆ old.source)
    {k : ℝ}
    (hp : ∀ (A : Stage.{u}) (t : ℝ) (z : A.space.carrier), p A t z → ∀ v,
      -k * (A.metric t).inner z v v ≤ ricciTensor (A.metric t) z v v)
    {x : S.space.carrier} (hu : H.IsUnscathed a x) (h : H.ForallBack (BallCond a r good p) a x)
    {u t c : ℝ} (hau : a ≤ u) (hut : u ≤ t) (hSt : S.start ≤ t) (htS : t ≤ S.finish)
    {O : Set S.space.carrier} (hO : IsOpen O)
    (hOr : ∀ v ∈ Icc u t, O ⊆ H.ballBack v x r)
    {K : Set S.space.carrier} (hK : IsCompact K) (hKO : K ⊆ O) (hKc : K ⊆ H.ballBack u x c) :
    ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier] {m : ℝ≥0∞},
      m ≤ ENNReal.ofReal (Real.exp (-(3 * k * (t - u)))) *
        Riemannian.volumeMeasure (S.metric t) K →
    H.valueBack (fun B u z => ∀ [MeasurableSpace B.space.carrier] [BorelSpace B.space.carrier],
      m ≤ Riemannian.volumeMeasure (B.metric u) (Riemannian.ball (B.metric u) z c)) u x := by
  -- one stage
  have hstage : ∀ (A : Stage.{u}) [MeasurableSpace A.space.carrier] [BorelSpace A.space.carrier]
      {s t : ℝ} {O K : Set A.space.carrier}, A.start ≤ s → s ≤ t → t ≤ A.finish → IsOpen O →
      (∀ v ∈ Icc s t, ∀ z ∈ O, p A v z) → IsCompact K → K ⊆ O →
      Riemannian.volumeMeasure (A.metric t) K ≤
        ENNReal.ofReal (Real.exp (3 * k * (t - s))) * Riemannian.volumeMeasure (A.metric s) K := by
    intro A _ _ s t O K hAs hst htA hO hp' hK hKO
    rcases hst.eq_or_lt with rfl | hlt
    · simp
    have hflow := A.flow.mono (Icc_subset_Icc hAs htA) ordConnected_Icc
      (nontrivial_of_lt (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hlt)
    refine (hflow.volumeMeasure_le_exp_mul hst hO (fun v hv z hz => hp A v z (hp' v hv z hz))
      hK hKO).trans_eq ?_
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  induction H generalizing t with
  | start S =>
    intro hmS hbS m hm hM hB
    obtain rfl : hM = hmS := hB.measurable_eq.trans hbS.measurable_eq.symm
    have hSa : S.start ≤ a := hu
    have hSu : S.start ≤ u := hSa.trans hau
    refine hm.trans ((mul_le_mul' le_rfl (hstage S hSu hut htS hO (fun v hv z hz =>
      (h v ⟨max_le (hau.trans hv.1) (hSu.trans hv.1), hv.2.trans htS⟩).1 z (hOr v hv hz))
        hK hKO)).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul]
    exact measure_mono hKc
  | @surgery A H B old ih =>
    intro hmB hbB m hm
    obtain ⟨hHA, hsurg, -⟩ := hH
    have hlast : ∀ v, B.start ≤ v → a ≤ v → v ≤ B.finish → u ≤ v → v ≤ t → ∀ z ∈ O, p B v z := by
      intro v h1 h2 h3 h4 h5 z hz
      have := hOr v ⟨h4, h5⟩ hz
      rw [ballBack_of_start_le h1] at this
      exact (h.1 v ⟨max_le h2 h1, h3⟩).1 z this
    rcases le_or_gt B.start u with hBu | hBu
    · rw [valueBack_of_start_le _ hBu]
      intro hM hB
      obtain rfl : hM = hmB := hB.measurable_eq.trans hbB.measurable_eq.symm
      rw [ballBack_of_start_le hBu] at hKc
      refine hm.trans ((mul_le_mul' le_rfl (hstage B hBu hut htS hO (fun v hv z hz =>
        hlast v (hBu.trans hv.1) (hau.trans hv.1) (hv.2.trans htS) hv.1 hv.2 z hz) hK hKO)).trans
          ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, ENNReal.ofReal_one, one_mul]
      exact measure_mono hKc
    have haB : a < B.start := hau.trans_lt hBu
    obtain ⟨hx, hu'⟩ := hu.resolve_left haB.not_ge
    have hTA : B.start = A.finish := hsurg.time_eq
    have hneg : ¬ B.start ≤ u := hBu.not_ge
    have hOs : O ⊆ old.source := fun z hz => by
      have := hOr u ⟨le_rfl, hut⟩ hz
      rw [ballBack, if_neg hneg] at this
      exact this.1
    have hsubr : Riemannian.ball (B.metric B.start) x r ⊆ old.source := hsrc hsurg x
      ((h.1 B.start ⟨(max_eq_right haB.le).le, B.start_lt_finish.le⟩).2 haB rfl)
    rw [valueBack, if_neg hneg]
    let _ : MeasurableSpace A.space.carrier := borel _
    have : BorelSpace A.space.carrier := ⟨rfl⟩
    -- back to the surgery
    have h1 : m ≤ ENNReal.ofReal (Real.exp (-(3 * k * (A.finish - u)))) *
        Riemannian.volumeMeasure (B.metric B.start) K := by
      refine hm.trans ((mul_le_mul' le_rfl (hstage B le_rfl hSt htS hO (fun v hv z hz =>
        hlast v hv.1 (hau.trans (hBu.le.trans hv.1)) (hv.2.trans htS) (hBu.le.trans hv.1) hv.2 z
          hz) hK hKO)).trans_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hTA]
      ring_nf
    -- across it
    have h2 : Riemannian.volumeMeasure (B.metric B.start) K ≤
        Riemannian.volumeMeasure (A.metric A.finish) (old '' K) := by
      have := mul_volumeMeasure_le_image (g := B.metric B.start) (h := A.metric A.finish)
        (Φ := old) hsurg.contMDiffOn_old zero_le_one (fun y hy v => by
          rw [one_pow, one_mul, Global.comapForm_apply]
          exact (hsurg.isometry y hy v v).ge) hK (hKO.trans hOs)
      simpa using this
    refine ih hHA hu' (h.2 haB hx) (hBu.le.trans_eq hTA) A.start_lt_finish.le le_rfl
      (old.isOpen_image_of_subset_source hO hOs) ?_
      (hK.image_of_continuousOn (old.continuousOn.mono (hKO.trans hOs))) (image_mono hKO) ?_
      (h1.trans (mul_le_mul' le_rfl h2))
    · rintro v hv _ ⟨z, hz, rfl⟩
      have hvB : v ≤ B.start := hv.2.trans_eq hTA.symm
      have hz' := hOr v ⟨hv.1, hvB.trans hSt⟩ hz
      rcases hvB.lt_or_eq with hlt | heq
      · rw [ballBack, if_neg hlt.not_ge] at hz'
        exact hz'.2
      · rw [ballBack_of_start_le heq.ge, heq] at hz'
        rw [show v = A.finish from heq.trans hTA, ballBack_of_start_le A.start_lt_finish.le]
        exact hsurg.map_mem_ball hsubr hz'
    · rintro _ ⟨z, hz, rfl⟩
      have := hKc hz
      rw [ballBack, if_neg hneg] at this
      exact this.2

end History

end Surgery

end Riemannian
