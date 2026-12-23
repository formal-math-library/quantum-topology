/-
Young caps: survival and universal bounds.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Transition
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.EarlierHistory
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Slice
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.YoungCapFlow
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BlowUpFlow
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.Surgery.Existence.CapFrontier

/-!
# Young caps

For a universal time after their making, at their scale, the caps of surgeries of small quality
survive every surgery and have universal bounds on all derivatives of the curvature.

* `Riemannian.Surgery.ricci_pullback_of_contMDiffOn`: the Ricci tensor in an immersed chart.
* `Riemannian.Surgery.History.IsCapChart.exists_rescaled_flow`: the flow in a cap chart at the
  scale of the cap.
* `Riemannian.Surgery.History.exists_young_cap_chart`: the survival and the bounds.

Route: the time is cut into steps so short that the canonical neighbourhoods keep `R` below twice
the bound of the short-time flows; the bound at the beginning of a step holds on a smaller ball,
and a surgery in the step cannot remove a point of the chart as the tip has positive Ricci
curvature.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space)

namespace Surgery

/-- The Ricci tensor of the pullback by an immersion is that of the metric on the images. -/
theorem ricci_pullback_of_contMDiffOn {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    {U : Set (Space n)} (hU : IsOpen U) {φ : Space n → M}
    (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ y)) {y : Space n} (hy : y ∈ U)
    (v w : Space n) :
    ricci (pullback g φ) y v w =
      ricciTensor g (φ y) (mfderiv (𝓡 n) (𝓡 n) φ y v) (mfderiv (𝓡 n) (𝓡 n) φ y w) := by
  have he := chart_mem_atlas (Space n) (φ y)
  have hs := mem_chart_source (Space n) (φ y)
  obtain ⟨hτ, hp⟩ := pullsBackNear_pullback_of_contMDiffOn g hU hφ hy he hs
  have h := ricci_pullback (isMetricOn_pullback_of_injective_mfderiv g hU hφ hinj)
    (isMetricOn_chartMetric g he) hy
    (show (chartAt (Space n) (φ y) ∘ φ) y ∈ _ from (chartAt (Space n) (φ y)).map_source hs)
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp v w
  have hd : ∀ u, fderiv ℝ (chartAt (Space n) (φ y) ∘ φ) y u =
      mfderiv (𝓡 n) (𝓡 n) (chartAt (Space n) (φ y)) (φ y) (mfderiv (𝓡 n) (𝓡 n) φ y u) := fun u => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp y (mdifferentiableAt_atlas he hs)
      ((hφ.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))]
    rfl
  rw [hd, hd] at h
  rw [ricciTensor_eq_ricci g he hs]
  exact h.symm

namespace History

universe u

/-- The conclusions about flows from caps of quality `δ` on the ball of radius `R`: at the time `0`
`R ≤ q` on the ball of radius `r`, and until the time `θ` the bounds of
`StandardCap.exists_young_flow_bounds`. -/
def IsYoungLevel (q θ c : ℝ) (K : ℕ → ℝ) (m : ℕ) (δ r R : ℝ) : Prop :=
  0 < r ∧ r ≤ R ∧
  (∀ g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ, IsMetricOn g (Metric.ball 0 R) →
    (∀ j : ℕ, (j : ℝ) ≤ δ⁻¹ → ∀ x ∈ Metric.ball (0 : Space 3) R, (1 + ‖x‖) ^ (2 + j) *
      ‖iteratedFDeriv ℝ j (fun z => g z - StandardCap.capCoord z) x‖ ≤ δ) →
    ∀ y ∈ Metric.ball (0 : Space 3) r, Coord.scal g y ≤ q) ∧
  ∀ τ, 0 < τ → τ ≤ θ → ∀ G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ,
    Coord.IsFlowOn G (Icc 0 τ) (Metric.ball 0 R) →
    (∀ j : ℕ, (j : ℝ) ≤ δ⁻¹ → ∀ x ∈ Metric.ball (0 : Space 3) R, (1 + ‖x‖) ^ (2 + j) *
      ‖iteratedFDeriv ℝ j (fun z => G 0 z - StandardCap.capCoord z) x‖ ≤ δ) →
    (∀ t ∈ Icc 0 τ, ∀ y ∈ Metric.ball (0 : Space 3) R,
      Coord.derivSq (G t) 0 y ≤ ((36 + 6 * Real.exp 4) * q) ^ 2) →
    ∀ t ∈ Icc 0 τ,
      (∀ y ∈ Metric.ball (0 : Space 3) r, Coord.scal (G t) y ≤ 3 * q / 2 ∧ c ≤ Coord.scal (G t) y ∧
        ∀ j ≤ m, Coord.derivSq (G t) j y ≤ K j) ∧
      (∀ y ∈ Metric.ball (0 : Space 3) R, ∀ v,
        G t y v v ≤ 4 * StandardCap.capCoord y v v ∧
          StandardCap.capCoord y v v ≤ 4 * G t y v v) ∧
      ∀ v, c * G t 0 v v ≤ ∑ i, ∑ j, v i * v j * Coord.ric (G t) i j 0

variable {P : SurgeryParams} {S : Stage.{u}} {H : History S} {s δ Q R : ℝ}
  {ι : Space 3 → S.space.carrier}

/-- **The flow in a cap chart at the scale of the cap.** -/
theorem IsCapChart.exists_rescaled_flow (hι : H.IsCapChart s δ Q R ι) (hH : H.IsBubblingOff P)
    (hQ : 0 < Q) (hs : s < S.finish) :
    ∃ G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ,
      Coord.IsFlowOn G (Icc 0 ((S.finish - s) * Q)) (Metric.ball 0 R) ∧
      (∀ j : ℕ, (j : ℝ) ≤ δ⁻¹ → ∀ x ∈ Metric.ball (0 : Space 3) R, (1 + ‖x‖) ^ (2 + j) *
        ‖iteratedFDeriv ℝ j (fun z => G 0 z - StandardCap.capCoord z) x‖ ≤ δ) ∧
      (∀ y ∈ Metric.ball (0 : Space 3) R, ∀ u ∈ Icc s S.finish,
        Coord.scal (G ((u - s) * Q)) y = H.scalBack u (ι y) / Q) ∧
      (G ((S.finish - s) * Q) = fun z => Q • pullback (S.metric S.finish) ι z) ∧
      ∀ q : ℝ, 0 ≤ s → 1 ≤ q * Q * (1 + s) →
        (∀ y ∈ Metric.ball (0 : Space 3) R, ∀ u ∈ Icc s S.finish,
          H.scalBack u (ι y) ≤ 2 * (q * Q)) →
        ∀ t ∈ Icc 0 ((S.finish - s) * Q), ∀ y ∈ Metric.ball (0 : Space 3) R,
          Coord.derivSq (G t) 0 y ≤ ((36 + 6 * Real.exp 4) * q) ^ 2 := by
  have hfam := hH.isFlowOn_family Metric.isOpen_ball hι.contMDiffOn hι.injective_mfderiv
    hι.unscathed
  set G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ := fun t z =>
    Q • H.family ι (max s (Q⁻¹ * t + s)) z with hG
  have hflow : Coord.IsFlowOn G (Icc 0 ((S.finish - s) * Q)) (Metric.ball 0 R) := by
    have h := (hfam.comp_add (d := s) (J := Icc 0 (S.finish - s))
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).scale
      (c := Q⁻¹) (J := Icc 0 ((S.finish - s) * Q)) (inv_pos.2 hQ) fun t ht =>
        ⟨mul_nonneg (inv_pos.2 hQ).le ht.1, by
          rw [inv_mul_eq_div, div_le_iff₀ hQ]
          exact ht.2⟩
    simpa only [hG, inv_inv] using h
  have hval : ∀ u, s ≤ u → G ((u - s) * Q) = fun z => Q • H.family ι u z := fun u hu => by
    simp only [hG]
    rw [show max s (Q⁻¹ * ((u - s) * Q) + s) = u by
      rw [mul_comm, mul_assoc, mul_inv_cancel₀ hQ.ne', mul_one, sub_add_cancel, max_eq_right hu]]
  have hmet : ∀ u ∈ Icc s S.finish, IsMetricOn (H.family ι u) (Metric.ball 0 R) := fun u hu => by
    simpa [max_eq_right hu.1] using hfam.isMetricOn u
  refine ⟨G, hflow, fun j hj x hx => ?_, fun y hy u hu => ?_, ?_, fun q hs0 hq hb t ht y hy => ?_⟩
  · have h := hι.close j hj x hx
    simpa [hG] using h
  · rw [hval u hu.1, (hmet u hu).scal_const_smul hy hQ,
      (hH.curvature_family Metric.isOpen_ball hι.contMDiffOn hι.injective_mfderiv hι.unscathed hu
        hy).1, inv_mul_eq_div]
  · rw [hval _ hs.le, family_eq_of_start_le S.start_lt_finish.le]
  · set u := Q⁻¹ * t + s with hu
    have hu' : u ∈ Icc s S.finish := by
      refine ⟨le_add_of_nonneg_left (mul_nonneg (inv_pos.2 hQ).le ht.1), ?_⟩
      rw [hu, ← le_sub_iff_add_le, inv_mul_eq_div, div_le_iff₀ hQ]
      exact ht.2
    show Coord.derivSq (fun z => Q • H.family ι (max s u) z) 0 y ≤ _
    rw [max_eq_right hu'.1, Coord.derivSq_smul hQ (hmet u hu') hy]
    have h := hH.derivSq_family_le (U := ι '' Metric.ball 0 R) (Q := q * Q) hs0 hs.le hq
      (fun x hx => by
        obtain ⟨w, hw, rfl⟩ := hx
        exact scalLEBack_of_forall_scalBack_le hH (hι.unscathed w hw) fun r hr => hb w hw r hr)
      Metric.isOpen_ball hι.contMDiffOn hι.injective_mfderiv (mapsTo_image _ _) hu' hy
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h.trans_eq (by ring)

/-- The scalar curvature along the trajectories of two charts with the same metrics near a point
at a time is the same there. -/
theorem IsCapChart.scalBack_eq_of_family_eq {A : Stage.{u}} {HA : History A}
    {ιA : Space 3 → A.space.carrier} (hH : H.IsBubblingOff P) (hA : HA.IsBubblingOff P)
    (hι : H.IsCapChart s δ Q R ι) (hιA : HA.IsCapChart s δ Q R ιA) {t : ℝ}
    (ht : t ∈ Icc s S.finish) (htA : t ∈ Icc s A.finish)
    (h : ∀ y ∈ Metric.ball (0 : Space 3) R, H.family ι t y = HA.family ιA t y) {y : Space 3}
    (hy : y ∈ Metric.ball (0 : Space 3) R) : H.scalBack t (ι y) = HA.scalBack t (ιA y) := by
  rw [← (hH.curvature_family Metric.isOpen_ball hι.contMDiffOn hι.injective_mfderiv hι.unscathed ht
      hy).1,
    ← (hA.curvature_family Metric.isOpen_ball hιA.contMDiffOn hιA.injective_mfderiv hιA.unscathed
      htA hy).1]
  refine Coord.scal_eq_of_eventuallyEq (U := Metric.ball 0 R) (U' := Metric.ball 0 R) ?_ hy ?_ hy
    (eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) h)
  · simpa [max_eq_right ht.1] using (hH.isFlowOn_family Metric.isOpen_ball hι.contMDiffOn
      hι.injective_mfderiv hι.unscathed).isMetricOn t
  · simpa [max_eq_right ht.1] using (hA.isFlowOn_family Metric.isOpen_ball hιA.contMDiffOn
      hιA.injective_mfderiv hιA.unscathed).isMetricOn t

/-- **The bounds in a cap chart** on which the scalar curvature is at most `2 q Q`. -/
theorem IsCapChart.bounds_of_isYoungLevel {q θ c r : ℝ} {K : ℕ → ℝ} {m : ℕ}
    (hι : H.IsCapChart s δ Q R ι) (hlev : IsYoungLevel q θ c K m δ r R) (hH : H.IsBubblingOff P)
    (hsS : s < S.finish) (hs0 : 0 ≤ s) (hQ : 1 ≤ Q) (hq : 1 ≤ q) (hθ : (S.finish - s) * Q ≤ θ)
    (hb : ∀ y ∈ Metric.ball (0 : Space 3) R, ∀ u ∈ Icc s S.finish,
      H.scalBack u (ι y) ≤ 2 * (q * Q)) :
    (∀ y ∈ Metric.ball (0 : Space 3) r,
      H.scalBack S.finish (ι y) ≤ 3 / 2 * q * Q ∧ c * Q ≤ H.scalBack S.finish (ι y) ∧
        ∀ j ≤ m, Global.derivSq (S.metric S.finish) j (ι y) ≤ K j * Q ^ (2 + j)) ∧
    (∀ y ∈ Metric.ball (0 : Space 3) R, ∀ v,
      Q * pullback (S.metric S.finish) ι y v v ≤ 4 * StandardCap.capCoord y v v ∧
        StandardCap.capCoord y v v ≤ 4 * (Q * pullback (S.metric S.finish) ι y v v)) ∧
    ∀ v : TangentSpace (𝓡 3) (ι 0), c * Q * (S.metric S.finish).inner (ι 0) v v ≤
      ricciTensor (S.metric S.finish) (ι 0) v v := by
  obtain ⟨hr, hrR, -, hflow⟩ := hlev
  have hQ0 : 0 < Q := one_pos.trans_le hQ
  obtain ⟨G, hG, hclose, hscal, hlast, hder⟩ := hι.exists_rescaled_flow hH hQ0 hsS
  have hτ : 0 < (S.finish - s) * Q := mul_pos (sub_pos.2 hsS) hQ0
  have hqQ : 1 ≤ q * Q * (1 + s) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq hQ) (by linarith)
  obtain ⟨hbd, hmet, hric⟩ := hflow _ hτ hθ G hG hclose (hder q hs0 hqQ hb) _
    (right_mem_Icc.2 hτ.le)
  rw [hlast] at hmet hric
  have hsub : Metric.ball (0 : Space 3) r ⊆ Metric.ball 0 R := Metric.ball_subset_ball hrR
  have hpb := isMetricOn_pullback_of_injective_mfderiv (S.metric S.finish) Metric.isOpen_ball
    hι.contMDiffOn hι.injective_mfderiv
  refine ⟨fun y hy => ⟨?_, ?_, fun j hj => ?_⟩, fun y hy v => hmet y hy v, fun v => ?_⟩
  · have h := (hbd y hy).1
    rw [hscal y (hsub hy) _ (right_mem_Icc.2 hsS.le), div_le_iff₀ hQ0] at h
    linarith
  · have h := (hbd y hy).2.1
    rw [hscal y (hsub hy) _ (right_mem_Icc.2 hsS.le), le_div_iff₀ hQ0] at h
    linarith
  · have h := (hbd y hy).2.2 j hj
    rw [hlast, Coord.derivSq_smul hQ0 hpb (hsub hy),
      derivSq_pullback_of_contMDiffOn _ Metric.isOpen_ball hι.contMDiffOn hι.injective_mfderiv
        (hsub hy), inv_mul_le_iff₀ (by positivity)] at h
    linarith
  · have h0 : (0 : Space 3) ∈ Metric.ball (0 : Space 3) R := hsub (Metric.mem_ball_self hr)
    let L : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) ι 0
    obtain ⟨w, hw⟩ : ∃ w : Space 3, L w = v :=
      LinearMap.surjective_of_injective (f := L.toLinearMap) (hι.injective_mfderiv 0 h0) v
    have h := hric w
    rw [← Coord.ricci_eq_sum_ric (g := fun z => Q • pullback (S.metric S.finish) ι z)
        (U := Metric.ball 0 R) ?_ h0,
      Neck.ricci_smul hpb hQ0 h0, ricci_pullback_of_contMDiffOn _ Metric.isOpen_ball hι.contMDiffOn
        hι.injective_mfderiv h0] at h
    · rw [← hw, mul_assoc]
      exact h
    · exact ⟨hpb.isOpen, hpb.contDiffOn.const_smul Q,
        fun z a b => congrArg (Q • ·) (hpb.symm z a b),
        fun z hz a ha => mul_pos hQ0 (hpb.pos z hz a ha)⟩

/-- **One step.** A bound `3 q Q / 2` at a time `a` in a cap chart of an earlier history gives the
chart and the bound `2 q Q` for the time `η / Q` afterwards. -/
theorem IsEarlier.exists_isCapChart_of_step {B : Stage.{u}} {HB : History B}
    {Φ : OpenPartialHomeomorph S.space.carrier B.space.carrier} {ιB : Space 3 → B.space.carrier}
    {q θ c r a C Λ : ℝ} {K : ℕ → ℝ} {m : ℕ} {U : Set (Space 3)} (hE : IsEarlier HB H Φ)
    (hlev : IsYoungLevel q θ c K m P.δ r R)
    (hfrontier : ∀ {A' B' : Stage.{u}}
      {old : OpenPartialHomeomorph B'.space.carrier A'.space.carrier}, IsSurgery P A' B' old →
      ∀ {Q r Λ : ℝ} {ι : Space 3 → A'.space.carrier}, 0 < Q → (P.h ^ 2)⁻¹ ≤ 2 * Q → 0 ≤ Λ →
        (2 * Λ * r + 1) * P.δ < 1 → ContMDiffOn (𝓡 3) (𝓡 3) ∞ ι (Metric.ball 0 r) →
        (∀ y ∈ Metric.ball (0 : Space 3) r, ∀ v,
          Q * pullback (A'.metric A'.finish) ι y v v ≤ Λ ^ 2 * ‖v‖ ^ 2) →
        (∀ v : TangentSpace (𝓡 3) (ι 0), c * Q * (A'.metric A'.finish).inner (ι 0) v v ≤
          ricciTensor (A'.metric A'.finish) (ι 0) v v) →
        (∃ y ∈ Metric.ball (0 : Space 3) r, ι y ∈ old.target) →
        MapsTo ι (Metric.ball 0 r) old.target)
    (hΛ : 0 ≤ Λ) (hsmall : (2 * Λ * R + 1) * P.δ < 1)
    (hcap : ∀ y ∈ Metric.ball (0 : Space 3) R, ∀ v,
      4 * StandardCap.capCoord y v v ≤ Λ ^ 2 * ‖v‖ ^ 2)
    (hH : H.IsBubblingOff P) (hcn : H.CanonicalBefore P S.finish) (hC0 : 0 ≤ P.C) (hPC : P.C ≤ C)
    (hq : 1 ≤ q) (hQ : 1 ≤ Q) (hQh : (P.h ^ 2)⁻¹ ≤ 2 * Q) (hrQ : (P.r ^ 2)⁻¹ ≤ 3 / 2 * q * Q)
    (hsB : s < B.finish) (hs0 : 0 ≤ s) (ha : a ∈ Icc s B.finish)
    (hη : (S.finish - a) * Q * (6 * C * q) ≤ 1) (hθ : (S.finish - s) * Q ≤ θ)
    (hιB : HB.IsCapChart s P.δ Q R ιB) {x : S.space.carrier} (hxΦ : x ∈ Φ.source)
    (hU : U ⊆ Metric.ball 0 R) (hxB : Φ x ∈ ιB '' U)
    (hb : ∀ y ∈ Metric.ball (0 : Space 3) R, HB.scalBack a (ιB y) ≤ 3 / 2 * q * Q ∧
      ∀ u ∈ Icc s a, HB.scalBack u (ιB y) ≤ 2 * (q * Q)) :
    ∃ ι : Space 3 → S.space.carrier, H.IsCapChart s P.δ Q R ι ∧ x ∈ ι '' U ∧
      ∀ y ∈ Metric.ball (0 : Space 3) R, ∀ u ∈ Icc s S.finish,
        H.scalBack u (ι y) ≤ 2 * (q * Q) := by
  have hB := (hE.isBubblingOff hH).1
  have hQ0 : 0 < Q := one_pos.trans_le hQ
  -- the bound along a continuation of the chart
  have hcont : ∀ {S' : Stage.{u}} {H' : History S'} {ι : Space 3 → S'.space.carrier},
      H'.IsBubblingOff P → H'.CanonicalBefore P S'.finish → B.finish ≤ S'.finish →
      S'.finish ≤ S.finish → H'.IsCapChart s P.δ Q R ι →
      (∀ y ∈ Metric.ball (0 : Space 3) R, ∀ t ≤ B.finish,
        H'.family ι t y = HB.family ιB t y) →
      ∀ y ∈ Metric.ball (0 : Space 3) R, ∀ u ∈ Icc s S'.finish,
        H'.scalBack u (ι y) ≤ 2 * (q * Q) := by
    intro S' H' ι hH' hcn' hle hle' hι hfam y hy u hu
    have heq : ∀ t ∈ Icc s B.finish, H'.scalBack t (ι y) = HB.scalBack t (ιB y) :=
      fun t ht => hι.scalBack_eq_of_family_eq hH' hB hιB ⟨ht.1, ht.2.trans hle⟩ ht
        (fun z hz => hfam z hz t ht.2) hy
    rcases le_or_gt u a with h | h
    · rw [heq u ⟨hu.1, h.trans ha.2⟩]
      exact (hb y hy).2 u ⟨hu.1, h⟩
    have hCQ : P.C * (3 / 2 * q * Q) * (u - a) ≤ 1 / 4 := by
      have h1 : (u - a) * Q ≤ (S.finish - a) * Q :=
        mul_le_mul_of_nonneg_right (by linarith [hu.2]) hQ0.le
      have h2 : 0 ≤ (u - a) * Q := mul_nonneg (by linarith) hQ0.le
      nlinarith [mul_le_mul_of_nonneg_right hPC (mul_nonneg h2 (show 0 ≤ q by linarith)),
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (hC0.trans hPC) (show 0 ≤ q by linarith))]
    refine (scalBack_le_div hC0 hH' hcn' (by positivity) hrQ
      ((hι.unscathed y hy).mono ha.1) h.le hu.2 (hCQ.trans_lt (by norm_num))
      ((heq a ha).trans_le (hb y hy).1)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hCQ (show 0 ≤ q * Q by positivity)]
  obtain ⟨y₀, hy₀, he₀⟩ := hxB
  have hy₀R : y₀ ∈ Metric.ball (0 : Space 3) R := hU hy₀
  rcases hE.exists_isCapChart hH hsB hιB with ⟨ι, hι, hrel⟩ |
    ⟨A', H', B', old', Φ', ι, hE', hsurg, hA', hlt, hι, htar, ⟨z, hz, hzt⟩, hfam⟩
  · exact ⟨ι, hι, ⟨y₀, hy₀, Φ.injOn (hrel y₀ hy₀R).1 hxΦ ((hrel y₀ hy₀R).2.1.trans he₀)⟩,
      hcont hH hcn (hE.isBubblingOff hH).2 le_rfl hι fun y hy => (hrel y hy).2.2⟩
  -- a surgery cannot remove a point of the chart
  have hH' := (hE'.isBubblingOff hH).1
  have hcn' : H'.CanonicalBefore P A'.finish := CanonicalBefore.mono hlt.le
    (hE'.forallTimes hcn fun _ _ _ _ h => h)
  obtain ⟨-, hmet, hric⟩ := hι.bounds_of_isYoungLevel hlev hH' (hsB.trans_le hA') hs0 hQ hq
    (le_trans (mul_le_mul_of_nonneg_right (by linarith) hQ0.le) hθ)
    (hcont hH' hcn' hA' hlt.le hι hfam)
  exact absurd (hfrontier hsurg (r := R) (Λ := Λ) hQ0 hQh hΛ hsmall hι.contMDiffOn
    (fun y hy v => (hmet y hy v).1.trans (hcap y hy v)) hric
    ⟨y₀, hy₀R, (htar x hxΦ y₀ hy₀R he₀.symm).2.2⟩ hz) hzt

/-- **The induction on the number of steps.** Along radii `σ` that are young levels of one
another, the chart on the ball of radius `σ (N - j + 1)` exists `j` steps after the making of the
cap, with the bound `2 q Q`. -/
theorem exists_isCapChart_of_isYoungLevel {q θ c C Λ : ℝ} {K : ℕ → ℝ} {m : ℕ} {σ : ℕ → ℝ}
    {U : Set (Space 3)} {N : ℕ} (hlev : ∀ i < N + 2, IsYoungLevel q θ c K m P.δ (σ i) (σ (i + 1)))
    (hσU : U ⊆ Metric.ball 0 (σ 0)) (hσmono : Monotone σ) (hσexp : σ (N + 2) ≤ Real.exp P.δ⁻¹)
    (hfrontier : ∀ {A' B' : Stage.{u}}
      {old : OpenPartialHomeomorph B'.space.carrier A'.space.carrier}, IsSurgery P A' B' old →
      ∀ {Q r Λ : ℝ} {ι : Space 3 → A'.space.carrier}, 0 < Q → (P.h ^ 2)⁻¹ ≤ 2 * Q → 0 ≤ Λ →
        (2 * Λ * r + 1) * P.δ < 1 → ContMDiffOn (𝓡 3) (𝓡 3) ∞ ι (Metric.ball 0 r) →
        (∀ y ∈ Metric.ball (0 : Space 3) r, ∀ v,
          Q * pullback (A'.metric A'.finish) ι y v v ≤ Λ ^ 2 * ‖v‖ ^ 2) →
        (∀ v : TangentSpace (𝓡 3) (ι 0), c * Q * (A'.metric A'.finish).inner (ι 0) v v ≤
          ricciTensor (A'.metric A'.finish) (ι 0) v v) →
        (∃ y ∈ Metric.ball (0 : Space 3) r, ι y ∈ old.target) →
        MapsTo ι (Metric.ball 0 r) old.target)
    (hΛ : 0 ≤ Λ) (hsmall : (2 * Λ * σ (N + 2) + 1) * P.δ < 1) (hδ : 0 < P.δ) (hδ1 : P.δ < 1)
    (hcap : ∀ y ∈ Metric.ball (0 : Space 3) (σ (N + 2)), ∀ v,
      4 * StandardCap.capCoord y v v ≤ Λ ^ 2 * ‖v‖ ^ 2)
    (hC0 : 0 ≤ P.C) (hPC : P.C ≤ C) (hC : 0 < C) (hq : 1 ≤ q) (hQ : 1 ≤ Q)
    (hQh : (P.h ^ 2)⁻¹ ≤ 2 * Q) (hrQ : (P.r ^ 2)⁻¹ ≤ 3 / 2 * q * Q) :
    ∀ j ≤ N, ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
      H.IsBubblingOff P → H.CanonicalBefore P S.finish → s < S.finish →
      (S.finish - s) * Q ≤ θ → (S.finish - s) * Q * (6 * C * q) ≤ j → H.IsUnscathed s x →
      H.valueBack (fun B u z => u = B.start ∧ ∃ ψ : Space 3 → B.space.carrier,
        IsSurgeryCap (B.metric B.start) P.δ Q ψ ∧ z ∈ ψ '' U) s x →
      0 ≤ s ∧ ∃ ι : Space 3 → S.space.carrier, H.IsCapChart s P.δ Q (σ (N - j + 1)) ι ∧
        x ∈ ι '' U ∧
        ∀ y ∈ Metric.ball (0 : Space 3) (σ (N - j + 1)), ∀ u ∈ Icc s S.finish,
          H.scalBack u (ι y) ≤ 2 * (q * Q) := by
  have hQ0 : 0 < Q := one_pos.trans_le hQ
  have hK : 0 < 6 * C * q := by positivity
  set N₀ : ∀ B : Stage.{u}, ℝ → B.space.carrier → Prop := fun B u z => u = B.start ∧
    ∃ ψ : Space 3 → B.space.carrier, IsSurgeryCap (B.metric B.start) P.δ Q ψ ∧
      z ∈ ψ '' U with hN₀
  intro j
  induction j with
  | zero =>
    intro _ S H x _ _ hsS _ hle
    rw [Nat.cast_zero] at hle
    exact absurd hle (mul_pos (mul_pos (sub_pos.2 hsS) hQ0) hK).not_ge
  | succ j ih =>
    intro hj S H x hH hcn hsS hθ hle hx hv
    obtain ⟨B, HB, Φ, hE, hxΦ, hBs, -, ψ, hψ, hxψ⟩ :=
      exists_isEarlier_start (N := N₀) (fun _ _ _ h => h.1) hx hv
    have hB := (hE.isBubblingOff hH).1
    have hs0 : 0 ≤ s := hBs ▸ hB.isValid.start_nonneg
    refine ⟨hs0, ?_⟩
    set i := N - (j + 1)
    have hstep : ∀ {B' : Stage.{u}} {HB' : History B'}
        {Φ' : OpenPartialHomeomorph S.space.carrier B'.space.carrier}
        {ιB : Space 3 → B'.space.carrier} {a : ℝ}, IsEarlier HB' H Φ' → s < B'.finish →
        a ∈ Icc s B'.finish → (S.finish - a) * Q * (6 * C * q) ≤ 1 →
        HB'.IsCapChart s P.δ Q (σ (i + 1)) ιB → x ∈ Φ'.source →
        Φ' x ∈ ιB '' U →
        (∀ y ∈ Metric.ball (0 : Space 3) (σ (i + 1)), HB'.scalBack a (ιB y) ≤ 3 / 2 * q * Q ∧
          ∀ u ∈ Icc s a, HB'.scalBack u (ιB y) ≤ 2 * (q * Q)) →
        ∃ ι : Space 3 → S.space.carrier, H.IsCapChart s P.δ Q (σ (i + 1)) ι ∧
          x ∈ ι '' U ∧ ∀ y ∈ Metric.ball (0 : Space 3) (σ (i + 1)),
            ∀ u ∈ Icc s S.finish, H.scalBack u (ι y) ≤ 2 * (q * Q) := by
      intro B' HB' Φ' ιB a hE' hsB' ha hη hιB hxΦ' hxB hb
      refine hE'.exists_isCapChart_of_step (Λ := Λ) (hlev i (by omega)) hfrontier hΛ
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
          (hσmono (by omega)) (by positivity)) le_rfl) hδ.le) hsmall)
        (fun y hy v => hcap y (Metric.ball_subset_ball (hσmono (by omega)) hy) v)
        hH hcn hC0 hPC hq hQ hQh hrQ hsB' hs0 ha hη hθ hιB hxΦ'
        (hσU.trans (Metric.ball_subset_ball (hσmono (Nat.zero_le _)))) hxB hb
    rcases le_or_gt ((S.finish - s) * Q * (6 * C * q)) 1 with hfirst | hlong
    · -- from the making of the cap
      have hi : σ (i + 2) ≤ Real.exp P.δ⁻¹ := (hσmono (by omega)).trans hσexp
      have hsB : s < B.finish := hBs ▸ B.start_lt_finish
      have hψ' : HB.IsCapChart s P.δ Q (σ (i + 2)) ψ := by
        refine ⟨hψ.contMDiffOn.mono (Metric.ball_subset_ball hi),
          hψ.injOn.mono (Metric.ball_subset_ball hi),
          fun y hy => hψ.injective_mfderiv hδ hδ1 (Metric.ball_subset_ball hi hy),
          fun y hy => ?_, fun k hk z hz => ?_⟩
        · cases HB with
          | start B => exact hBs.le
          | surgery H' B old => exact Or.inl hBs.le
        · rw [family_eq_of_start_le hBs.le ψ, ← hBs]
          exact hψ.close k hk z (Metric.ball_subset_ball hi hz)
      have hzero : ∀ y ∈ Metric.ball (0 : Space 3) (σ (i + 1)),
          HB.scalBack s (ψ y) ≤ q * Q := by
        intro y hy
        obtain ⟨G, hG, hclose, hscal, -, -⟩ := hψ'.exists_rescaled_flow hB hQ0 hsB
        have h := (hlev (i + 1) (by omega)).2.2.1 _ (hG.isMetricOn 0) hclose y hy
        have h2 := hscal y (Metric.ball_subset_ball (hσmono (by omega)) hy) s
          (left_mem_Icc.2 hsB.le)
        rw [sub_self, zero_mul] at h2
        rwa [h2, div_le_iff₀ hQ0] at h
      exact hstep hE hsB (left_mem_Icc.2 hsB.le) hfirst
        (hψ'.mono (hσmono (Nat.le_succ _))) hxΦ hxψ
        fun y hy => ⟨(hzero y hy).trans (by nlinarith), fun u hu => by
          rw [le_antisymm hu.2 hu.1]
          exact (hzero y hy).trans (by nlinarith)⟩
    -- from the end of the step before
    set a := S.finish - 1 / (Q * (6 * C * q)) with hadef
    have haS : a < S.finish := by
      rw [hadef]
      linarith [one_div_pos.2 (mul_pos hQ0 hK)]
    have hsa : s < a := by
      rw [hadef, lt_sub_comm, div_lt_iff₀ (mul_pos hQ0 hK), ← mul_assoc]
      exact hlong
    obtain ⟨B', HB', Φ', hE', hB'a, hxΦ'⟩ :=
      IsUnscathed.exists_isEarlier hsa hH haS.le hx
    have hB' := (hE'.isBubblingOff hH).1
    rw [← hB'a] at hadef haS hsa
    have hcn' : HB'.CanonicalBefore P B'.finish := CanonicalBefore.mono haS.le
      (hE'.forallTimes hcn fun _ _ _ _ h => h)
    have hv' : HB'.valueBack N₀ s (Φ' x) :=
      (hE'.valueBack_eq (f := N₀) (fun _ _ _ _ _ => rfl) hH hsa).mp hv
    have hdiff : (S.finish - B'.finish) * Q * (6 * C * q) = 1 := by
      rw [hadef, sub_sub_cancel, mul_assoc, one_div_mul_cancel (mul_pos hQ0 hK).ne']
    obtain ⟨-, ιB, hιB, hxB, hbB⟩ := ih (by omega) hB' hcn' hsa
      (le_trans (mul_le_mul_of_nonneg_right (by linarith) hQ0.le) hθ)
      (by push_cast at hle; linarith) (hE'.isUnscathed hH hsa hx) hv'
    rw [show N - j + 1 = i + 1 + 1 by omega] at hιB hbB
    obtain ⟨hscal, -, -⟩ := hιB.bounds_of_isYoungLevel (hlev (i + 1) (by omega)) hB' hsa hs0 hQ hq
      (le_trans (mul_le_mul_of_nonneg_right (by linarith) hQ0.le) hθ) hbB
    exact hstep hE' hsa (right_mem_Icc.2 hsa.le) hdiff.le
      (hιB.mono (hσmono (Nat.le_succ _))) hxΦ' hxB
      fun y hy => ⟨(hscal y hy).1, fun u hu => hbB y
        (Metric.ball_subset_ball (hσmono (Nat.le_succ _)) hy) u hu⟩

/-- **Young caps survive.** There are a time `θ₁`, `c > 0` and bounds `B`, `K j` such that, for
surgeries of small quality and scale with canonical neighbourhoods, the ball of radius `A` in the
coordinates of a cap of scale `Q`, a point of a set `U` of whose ball of radius `A` exists at present and
was made at most `θ₁ / Q` before, exists at present as well; `R ≤ B Q` there since, the metric is within the factor `4` of the cap at
that scale, `c Q ≤ R ≤ B Q` and `|∇ʲRm|² ≤ K j Q^(2+j)` for `j ≤ m`, and `Ric ≥ c Q g` at the
tip. -/
theorem exists_young_cap_chart :
    ∃ θ₁ ∈ Ioc (0 : ℝ) 1, ∃ c > 0, ∃ (B : ℝ) (K : ℕ → ℝ), ∀ A : ℝ, 0 < A → ∀ C : ℝ, 0 < C →
      ∀ r₀ : ℝ, 0 < r₀ → ∀ m : ℕ, ∃ δ₀ > 0, ∃ h₀ > 0, ∀ {P : SurgeryParams}, 0 < P.δ →
        P.δ ≤ δ₀ → 0 < P.h → P.h ≤ h₀ → 0 ≤ P.C → P.C ≤ C → r₀ ≤ P.r →
        ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.CanonicalBefore P S.finish →
        ∀ {s Q : ℝ} {x : S.space.carrier}, s < S.finish → (S.finish - s) * Q ≤ θ₁ →
          (P.h ^ 2)⁻¹ / 2 ≤ Q → H.IsUnscathed s x →
          ∀ {U : Set (Space 3)}, U ⊆ Metric.ball 0 A → H.valueBack (fun B u z => u = B.start ∧
            ∃ ψ : Space 3 → B.space.carrier,
              IsSurgeryCap (B.metric B.start) P.δ Q ψ ∧ z ∈ ψ '' U) s x →
          ∃ ι : Space 3 → S.space.carrier, H.IsCapChart s P.δ Q A ι ∧
            x ∈ ι '' U ∧
            (∀ y ∈ Metric.ball (0 : Space 3) A, ∀ t ∈ Icc s S.finish,
              H.scalBack t (ι y) ≤ B * Q) ∧
            (∀ y ∈ Metric.ball (0 : Space 3) A,
              (c * Q ≤ Global.scal (S.metric S.finish) (ι y) ∧
                Global.scal (S.metric S.finish) (ι y) ≤ B * Q) ∧
              (∀ j ≤ m, Global.derivSq (S.metric S.finish) j (ι y) ≤ K j * Q ^ (2 + j)) ∧
              ∀ v, Q * pullback (S.metric S.finish) ι y v v ≤ 4 * StandardCap.capCoord y v v ∧
                StandardCap.capCoord y v v ≤
                  4 * (Q * pullback (S.metric S.finish) ι y v v)) ∧
            ∀ v : TangentSpace (𝓡 3) (ι 0), c * Q * (S.metric S.finish).inner (ι 0) v v ≤
              ricciTensor (S.metric S.finish) (ι 0) v v := by
  obtain ⟨q, hq, θ₁, hθ₁, c, hc, K, hK⟩ := StandardCap.exists_young_flow_bounds
  obtain ⟨δF, hδF, hfrontier⟩ := exists_mapsTo_target_of_ricci_le.{u} hc
  choose! Rf hRf δf hδf hflow using hK
  refine ⟨θ₁, hθ₁, c, hc, 2 * q, K, fun A hA C hC r₀ hr₀ m => ?_⟩
  -- the radii and the number of steps
  set σ : ℕ → ℝ := fun i => (fun r => Rf r m)^[i] A with hσdef
  have hσsucc : ∀ i, σ (i + 1) = Rf (σ i) m := fun i => by
    simp only [hσdef, Function.iterate_succ_apply']
  have hσpos : ∀ i, 0 < σ i := fun i => by
    induction i with
    | zero => exact hA
    | succ i ih => rw [hσsucc]; exact ih.trans_le (hRf _ ih m)
  have hσmono : Monotone σ := monotone_nat_of_le_succ fun i => by
    rw [hσsucc]; exact hRf _ (hσpos i) m
  obtain ⟨N, hN⟩ := exists_nat_ge (θ₁ * (6 * C * q))
  set Rmax := σ (N + 2)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space 3) Rmax).exists_bound_of_continuousOn
    (f := StandardCap.capCoord (E := Space 3))
    (StandardCap.isMetricOn_capCoord.contDiffOn.continuousOn.mono (subset_univ _))
  set Λ := √(4 * |M|) with hΛ
  set δ₁ := (Finset.range (N + 2)).inf' Finset.nonempty_range_add_one fun i => δf (σ i) m
  have hRmax : 0 < Rmax := hσpos _
  refine ⟨min (min δ₁ δF) (min (1 / 2) (min (1 / (Rmax + 1)) (1 / (2 * Λ * Rmax + 2)))),
    lt_min (lt_min ((Finset.lt_inf'_iff _).2 fun i _ => hδf _ (hσpos i) m) hδF)
      (lt_min one_half_pos (lt_min (by positivity) (by positivity))),
    min (r₀ / 2) (1 / 2), lt_min (half_pos hr₀) one_half_pos,
    fun {P} hδ hδle hh hhle hC0 hPC hPr {S H} hH hcn {s Q x} hs hsQ hQh hx {U} hU hv => ?_⟩
  simp only [le_min_iff] at hδle hhle
  obtain ⟨⟨hδ₁, hδF'⟩, hδhalf, hδR, hδΛ⟩ := hδle
  have hQ1 : 1 ≤ Q := by
    refine le_trans ?_ hQh
    rw [le_div_iff₀ two_pos, le_inv_comm₀ (by norm_num) (by positivity)]
    nlinarith
  have hrQ : (P.r ^ 2)⁻¹ ≤ 3 / 2 * q * Q := by
    have h1 : (P.r ^ 2)⁻¹ ≤ (P.h ^ 2)⁻¹ / 4 := by
      rw [le_div_iff₀ four_pos, ← div_eq_inv_mul, div_le_iff₀ (pow_pos (hr₀.trans_le hPr) 2),
        inv_mul_eq_div, le_div_iff₀ (pow_pos hh 2)]
      nlinarith
    nlinarith [inv_pos.2 (pow_pos hh 2)]
  have hlev : ∀ i < N + 2, IsYoungLevel q θ₁ c K m P.δ (σ i) (σ (i + 1)) := fun i hi => by
    obtain ⟨h1, h2⟩ := hflow (σ i) (hσpos i) m P.δ hδ
      (hδ₁.trans (Finset.inf'_le _ (Finset.mem_range.2 hi)))
    rw [hσsucc]
    exact ⟨hσpos i, hRf _ (hσpos i) m, h1, h2⟩
  have hexp : Rmax ≤ Real.exp P.δ⁻¹ := by
    rw [one_div, le_inv_comm₀ hδ (by positivity)] at hδR
    linarith [Real.add_one_le_exp P.δ⁻¹]
  have hsmall : (2 * Λ * Rmax + 1) * P.δ < 1 := by
    rw [le_div_iff₀ (by positivity)] at hδΛ
    nlinarith
  obtain ⟨hs0, ι, hι, hxι, hb⟩ := exists_isCapChart_of_isYoungLevel (U := U) (Λ := Λ) hlev hU
    hσmono hexp (hfrontier hδ hδF') (Real.sqrt_nonneg _) hsmall hδ
    (hδhalf.trans_lt (by norm_num))
    (fun y hy v => by
      rw [hΛ, Real.sq_sqrt (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ four_pos.le
      calc StandardCap.capCoord y v v ≤ ‖StandardCap.capCoord y‖ * ‖v‖ * ‖v‖ :=
            (le_abs_self _).trans ((StandardCap.capCoord y).le_opNorm₂ v v)
        _ ≤ |M| * ‖v‖ ^ 2 := by
            rw [mul_assoc, ← sq]
            exact mul_le_mul_of_nonneg_right
              ((hM y (Metric.ball_subset_closedBall hy)).trans (le_abs_self M)) (sq_nonneg _))
    hC0 hPC hC hq hQ1 (by linarith) hrQ N le_rfl hH hcn hs hsQ
    ((mul_le_mul_of_nonneg_right hsQ (by positivity)).trans hN) hx hv
  rw [Nat.sub_self, zero_add] at hι hb
  obtain ⟨hbd, hmet, hric⟩ := hι.bounds_of_isYoungLevel (hlev 0 (by omega)) hH hs hs0 hQ1 hq hsQ hb
  refine ⟨ι, hι.mono (hσmono (Nat.zero_le 1)), hxι, fun y hy t ht => ?_, fun y hy => ?_, hric⟩
  · rw [mul_assoc]
    exact hb y (Metric.ball_subset_ball (hσmono (Nat.zero_le 1)) hy) t ht
  obtain ⟨h1, h2, h3⟩ := hbd y hy
  rw [scalBack_of_start_le S.start_lt_finish.le] at h1 h2
  exact ⟨⟨h2, h1.trans (by nlinarith)⟩, h3, hmet y (Metric.ball_subset_ball (hσmono (Nat.zero_le 1)) hy)⟩

end History

end Surgery

end Riemannian
