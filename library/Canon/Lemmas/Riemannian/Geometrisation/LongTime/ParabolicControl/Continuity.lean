/-
Continuity backwards in time of a bound on the curvature of balls about a trajectory.
-/
import Canon.Lemmas.Riemannian.CompactComplete
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Surgery.Existence.PathControl
import Canon.Lemmas.Riemannian.Surgery.Existence.Stability
import Canon.Lemmas.Riemannian.Surgery.Existence.UnscathedFlow

/-!
# The continuity argument backwards in time

Along the trajectory of a point, a bound `2 Q` on the scalar curvature of the balls of radius `ρ`
that improves to `Q` on the balls of a larger radius, at the times to which it has been carried,
holds back to any given time, or to a surgery whose new points come near the point: it is kept at
the limit of times by continuity, it is carried a little further in a stage by continuity again,
and across a surgery as long as the nearby points are old ones.

* `Riemannian.Surgery.ScalLEOnBall`: the bound on one ball.
* `Riemannian.Surgery.History.exists_forallBack_scalLEOnBall`: the argument.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

universe u

/-- At the time `t` the scalar curvature of the stage is at most `Q` on the ball of radius `ρ`
about `z`. -/
def ScalLEOnBall (ρ Q : ℝ) (S : Stage.{u}) (t : ℝ) (z : S.space.carrier) : Prop :=
  ∀ y ∈ Riemannian.ball (S.metric t) z ρ, Global.scal (S.metric t) y ≤ Q

variable {P : SurgeryParams} {S : Stage.{u}}

/-- In a stage the metric changes continuously with the time, uniformly on the manifold. -/
theorem Stage.IsValid.exists_inner_le (hS : S.IsValid P) :
    ∃ B : ℝ, ∀ t ∈ Icc S.start S.finish, ∀ u ∈ Icc S.start S.finish,
      ∀ (y : S.space.carrier) (v : TangentSpace (𝓡 3) y),
        (S.metric t).inner y v v ≤ Real.exp (B * |t - u|) ^ 2 * (S.metric u).inner y v v := by
  set K := 12 * (|P.Θ| + 3) + 6 * Real.exp 4 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨3 * K, fun t ht u hu y v => ?_⟩
  have h : ∀ r ∈ Icc S.start S.finish, Global.derivSq (S.metric r) 0 y ≤ K ^ 2 := fun r hr => by
    have h1 := (hS.pinched r hr).curvatureNorm_le_of_scal_le (hS.start_nonneg.trans hr.1)
      (hS.scal_le r hr) y
    rw [Global.curvatureNorm_eq_sqrt_derivSq_zero] at h1
    exact (Real.sqrt_le_left hK0).1 h1
  refine (Shi.inner_le_exp_mul S.flow h hu ht v).trans_eq ?_
  rw [Real.sqrt_sq hK0, ← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- In a stage the balls change continuously with the time. -/
theorem Stage.IsValid.exists_ball_subset_ball (hS : S.IsValid P) :
    ∃ B : ℝ, ∀ t ∈ Icc S.start S.finish, ∀ u ∈ Icc S.start S.finish,
      ∀ (x : S.space.carrier) (c : ℝ), Riemannian.ball (S.metric u) x c ⊆
        Riemannian.ball (S.metric t) x (Real.exp (B * |t - u|) * c) :=
  let ⟨B, hB⟩ := hS.exists_inner_le
  ⟨B, fun t ht u hu x c =>
    Riemannian.ball_subset_ball_of_inner_le _ _ (Real.exp_pos _) (hB t ht u hu) x c⟩

/-- A bound at the times just after `t₀` holds at `t₀`. -/
theorem Stage.IsValid.scalLEOnBall_of_forall_gt (hS : S.IsValid P) {ρ Q t₀ T : ℝ}
    {x : S.space.carrier} (ht₀ : t₀ ∈ Icc S.start S.finish) (hT : t₀ < T) (hTS : T ≤ S.finish)
    (h : ∀ t ∈ Ioo t₀ T, ScalLEOnBall ρ Q S t x) : ScalLEOnBall ρ Q S t₀ x := by
  obtain ⟨B, hB⟩ := hS.exists_ball_subset_ball
  intro y hy
  obtain ⟨c, hc, hyc, hcρ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hy
  have hcρ' : c < ρ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc).1 hcρ
  have hlim : Tendsto (fun t => Real.exp (B * |t - t₀|) * c) (𝓝[Ioo t₀ T] t₀) (𝓝 c) := by
    have : Continuous fun t : ℝ => Real.exp (B * |t - t₀|) * c := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (this.tendsto t₀)
  have hsub : Ioo t₀ T ⊆ Icc S.start S.finish := fun t ht =>
    ⟨ht₀.1.trans ht.1.le, ht.2.le.trans hTS⟩
  have hne : (𝓝[Ioo t₀ T] t₀).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT hT]
    infer_instance
  refine le_of_tendsto ((((S.flow.hasDerivWithinAt_scal ht₀ y).continuousWithinAt).mono hsub))
    ?_
  filter_upwards [hlim.eventually_lt_const hcρ', self_mem_nhdsWithin] with t htc ht
  refine h t ht y ?_
  exact ball_subset_ball htc.le (hB t (hsub ht) t₀ ht₀ x c hyc)

/-- A bound at the time `t₀` gives twice the bound on a smaller ball at the times just before. -/
theorem Stage.IsValid.exists_lt_scalLEOnBall (hS : S.IsValid P) {ρ ρ' Q t₀ l : ℝ}
    {x : S.space.carrier} (hQ : 0 < Q) (hρ : ρ < ρ') (ht₀ : t₀ ∈ Ioc S.start S.finish)
    (hl : l < t₀) (h : ScalLEOnBall ρ' Q S t₀ x) :
    ∃ t₁, l < t₁ ∧ S.start < t₁ ∧ t₁ < t₀ ∧
      ∀ t ∈ Icc t₁ t₀, ScalLEOnBall ρ (2 * Q) S t x := by
  obtain ⟨B, hB⟩ := hS.exists_ball_subset_ball
  have hI : t₀ ∈ Icc S.start S.finish := Ioc_subset_Icc_self ht₀
  have hR : ∀ᶠ t in 𝓝[Icc S.start S.finish] t₀, ∀ z ∈ (univ : Set S.space.carrier),
      Global.scal (S.metric t) z < Global.scal (S.metric t₀) z + Q := by
    refine eventually_forall_mem_of_isCompact
      (P := fun t z => Global.scal (S.metric t) z < Global.scal (S.metric t₀) z + Q)
      isCompact_univ fun z _ => ?_
    have h2 : Tendsto (fun p : ℝ × S.space.carrier => Global.scal (S.metric t₀) p.2)
        (𝓝[Icc S.start S.finish] t₀ ×ˢ 𝓝 z) (𝓝 (Global.scal (S.metric t₀) z)) :=
      ((Global.contMDiff_scal (S.metric t₀)).continuous.tendsto z).comp tendsto_snd
    exact (((tendsto_of_continuousOn_prod S.flow.continuousOn_scal hI z).sub h2).eventually_lt_const
      (by simpa using hQ)).mono fun p hp => sub_lt_iff_lt_add'.1 hp
  have hlim : Tendsto (fun t => Real.exp (B * |t₀ - t|) * ρ) (𝓝[Icc S.start S.finish] t₀) (𝓝 ρ) := by
    have : Continuous fun t : ℝ => Real.exp (B * |t₀ - t|) * ρ := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (this.tendsto t₀)
  have hev : ∀ᶠ t in 𝓝[Icc S.start S.finish] t₀, ScalLEOnBall ρ (2 * Q) S t x := by
    filter_upwards [hR, hlim.eventually_lt_const hρ, self_mem_nhdsWithin] with t ht htρ hts y hy
    linarith [h y (ball_subset_ball htρ.le (hB t₀ hI t hts x ρ hy)), ht y (mem_univ y)]
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨t₁, h1, h2⟩ := exists_between
    (max_lt (max_lt hl ht₀.1) (by linarith : t₀ - ε < t₀))
  simp only [max_lt_iff] at h1
  refine ⟨t₁, h1.1.1, h1.1.2, h2, fun t ht => hεsub ⟨?_, ?_⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, h1.2]
  · exact ⟨by linarith [ht.1, h1.1.2], ht.2.trans ht₀.2⟩

/-- A bound on a ball of old points holds on the smaller balls before the surgery. -/
theorem IsSurgery.scalLEOnBall_finish {A B : Stage.{u}}
    {old : OpenPartialHomeomorph B.space.carrier A.space.carrier} (h : IsSurgery P A B old)
    {x : B.space.carrier} {ρ ρ' Q : ℝ} (hρ : 0 < ρ) (hρ' : ρ < ρ')
    (hsub : Riemannian.ball (B.metric B.start) x ρ' ⊆ old.source)
    (hQ : ScalLEOnBall ρ' Q B B.start x) : ScalLEOnBall ρ Q A A.finish (old x) := by
  intro z hz
  let _ : RiemannianBundle (fun x : B.space.carrier => TangentSpace (𝓡 3) x) :=
    ⟨(B.metric B.start).toRiemannianMetric⟩
  obtain ⟨q, hq, rfl⟩ := exists_preimage_of_riemannianEDist_lt (R := ENNReal.ofReal ρ) (p := x)
    (g := B.metric B.start) (h := A.metric A.finish) h.contMDiffOn_old one_pos
    (fun y hy v => by rw [one_pow, one_mul, Global.comapForm_apply]; exact (h.isometry y hy v v).ge)
    (isCompact_setOf_riemannianEDist_le (B.metric B.start) (IsComplete.of_compactSpace _) x ρ)
    (fun y hy => hsub (show _ < ENNReal.ofReal ρ' from
      lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (hρ.trans hρ')).2 hρ')))
    (fun y hy => le_of_lt hy) (z := z) (by rw [ENNReal.ofReal_one, one_mul]; exact hz)
  rw [← History.scal_start_eq h (hsub (ball_subset_ball hρ'.le hq))]
  exact hQ q (ball_subset_ball hρ'.le hq)

namespace History

variable {H : History S} {x : S.space.carrier} {a ρ ρ₁ ρ' Q : ℝ}

/-- A point unscathed back to all times after `a` is so back to `a`. -/
theorem isUnscathed_of_forall_gt (h : ∀ s, a < s → H.IsUnscathed s x) : H.IsUnscathed a x := by
  induction H with
  | start S => exact le_of_forall_gt_imp_ge_of_dense h
  | @surgery A H B old ih =>
    by_contra hn
    obtain ⟨hlt, hn⟩ := not_or.1 hn
    obtain ⟨s, h1, h2⟩ := exists_between (not_le.1 hlt)
    exact hn ⟨((h s h1).resolve_left h2.not_ge).1, ih fun t ht => by
      rcases lt_or_ge t B.start with h3 | h3
      · exact ((h t ht).resolve_left h3.not_ge).2
      · exact ((h s h1).resolve_left h2.not_ge).2.mono (h2.le.trans h3)⟩

/-- A condition along a trajectory holds from every later time on. -/
theorem ForallBack.mono_time {p : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop} {s s' : ℝ}
    (hs : s ≤ s') : ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
      H.ForallBack p s x → H.ForallBack p s' x
  | _, .start _, _, h => fun t ht => h t ⟨(max_le_max hs le_rfl).trans ht.1, ht.2⟩
  | _, .surgery _ _ _, _, h =>
      ⟨fun t ht => h.1 t ⟨(max_le_max hs le_rfl).trans ht.1, ht.2⟩,
        fun hlt hx => (h.2 (hs.trans_lt hlt) hx).mono_time hs⟩

/-- A condition at the times after `s` gives that at the times after a later one. -/
theorem ForallBack.guard_mono {p : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop} {s s' : ℝ}
    (hs : s ≤ s') : ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
      H.ForallBack (fun B u z => s < u → p B u z) s x →
        H.ForallBack (fun B u z => s' < u → p B u z) s' x
  | _, .start _, _, h => fun t ht hlt =>
      h t ⟨(max_le_max hs le_rfl).trans ht.1, ht.2⟩ (hs.trans_lt hlt)
  | _, .surgery _ _ _, _, h =>
      ⟨fun t ht hlt => h.1 t ⟨(max_le_max hs le_rfl).trans ht.1, ht.2⟩ (hs.trans_lt hlt),
        fun hlt hx => (h.2 (hs.trans_lt hlt) hx).guard_mono hs⟩

/-- A condition at the times after `a` that holds along the trajectory back to every later time
holds back to `a`. -/
theorem forallBack_of_forall_gt {p : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop}
    (hH : H.IsBubblingOff P) (haS : a < S.finish)
    (h : ∀ s ∈ Ioc a S.finish, H.ForallBack (fun B u z => s < u → p B u z) s x) :
    H.ForallBack (fun B u z => a < u → p B u z) a x := by
  induction H with
  | start S =>
    intro t ht hat
    obtain ⟨s, h1, h2⟩ := exists_between hat
    exact h s ⟨h1, h2.le.trans ht.2⟩ t
      ⟨max_le h2.le ((le_max_right _ _).trans ht.1), ht.2⟩ h2
  | @surgery A H B old ih =>
    obtain ⟨hA, hsurg, -⟩ := hH
    refine ⟨fun t ht hat => ?_, fun hlt hx => ih hA (hsurg.time_eq ▸ hlt) fun s hs => ?_⟩
    · obtain ⟨s, h1, h2⟩ := exists_between hat
      exact (h s ⟨h1, h2.le.trans ht.2⟩).1 t
        ⟨max_le h2.le ((le_max_right _ _).trans ht.1), ht.2⟩ h2
    · obtain ⟨s', h1, h2⟩ := exists_between (lt_min hs.1 hlt)
      rw [lt_min_iff] at h2
      exact ((h s' ⟨h1, h2.2.le.trans B.start_lt_finish.le⟩).2 h2.2 hx).guard_mono h2.1.le

/-- A time inside the last stage needs only the condition there. -/
theorem forallBack_of_start_lt {p : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop} {s : ℝ}
    (hs : S.start < s) (h : ∀ t ∈ Icc s S.finish, p S t x) : H.ForallBack p s x := by
  cases H with
  | start S => exact fun t ht => h t ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  | surgery H B old =>
    exact ⟨fun t ht => h t ⟨(le_max_left _ _).trans ht.1, ht.2⟩, fun h' => absurd hs h'.not_gt⟩

/-- A bound at all later times holds at the first one. -/
theorem forallBack_scalLEOnBall_of_forall_gt (hH : H.IsBubblingOff P) (ha : a < S.finish)
    (h : ∀ s ∈ Ioc a S.finish, H.ForallBack (ScalLEOnBall ρ Q) s x) :
    H.ForallBack (ScalLEOnBall ρ Q) a x := by
  induction H with
  | start S =>
    intro t ht
    have key : ∀ u ∈ Icc (max a S.start) S.finish, a < u → ScalLEOnBall ρ Q S u x :=
      fun u hu hau => h u ⟨hau, hu.2⟩ u ⟨max_le le_rfl ((le_max_right _ _).trans hu.1), hu.2⟩
    rcases ((le_max_left _ _).trans ht.1).lt_or_eq with hat | hat
    · exact key t ht hat
    · subst hat
      exact hH.2.1.scalLEOnBall_of_forall_gt ⟨(le_max_right _ _).trans ht.1, ht.2⟩ ha le_rfl
        fun u hu => key u ⟨ht.1.trans hu.1.le, hu.2.le⟩ hu.1
  | @surgery A H B old ih =>
    obtain ⟨hA, hsurg, hB⟩ := hH
    refine ⟨fun t ht => ?_, fun hlt hx => ih hA (hsurg.time_eq ▸ hlt) fun s hs => ?_⟩
    · have key : ∀ u ∈ Icc (max a B.start) B.finish, a < u → ScalLEOnBall ρ Q B u x :=
        fun u hu hau =>
          (h u ⟨hau, hu.2⟩).1 u ⟨max_le le_rfl ((le_max_right _ _).trans hu.1), hu.2⟩
      rcases ((le_max_left _ _).trans ht.1).lt_or_eq with hat | hat
      · exact key t ht hat
      · subst hat
        exact hB.scalLEOnBall_of_forall_gt ⟨(le_max_right _ _).trans ht.1, ht.2⟩ ha le_rfl
          fun u hu => key u ⟨ht.1.trans hu.1.le, hu.2.le⟩ hu.1
    · obtain ⟨s', h1, h2⟩ := exists_between (lt_min hs.1 hlt)
      rw [lt_min_iff] at h2
      exact ((h s' ⟨h1, h2.2.le.trans B.start_lt_finish.le⟩).2 h2.2 hx).mono_time h2.1.le

/-- **The bound is carried to an earlier time.** If it holds back to `t₀` and is improved at the
times just after `t₀`, or at `t₀` if that is the present, then `t₀` is a time of surgery with new
points near the point, as `N` says, or the bound holds back to some earlier time. -/
theorem exists_lt_forallBack_scalLEOnBall (hH : H.IsBubblingOff P) (hQ : 0 < Q) (hρ : 0 < ρ)
    (hρ₁ : ρ < ρ₁) (hρ' : ρ₁ ≤ ρ') (ha : 0 ≤ a)
    {N : ∀ B : Stage.{u}, B.space.carrier → Prop}
    (hsource : ∀ {A B : Stage.{u}} {old : OpenPartialHomeomorph B.space.carrier A.space.carrier},
      IsSurgery P A B old → ∀ z, ¬ N B z →
        Riemannian.ball (B.metric B.start) z ρ₁ ⊆ old.source)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc a S.finish) (hu : H.IsUnscathed t₀ x)
    (h : H.ForallBack (ScalLEOnBall ρ (2 * Q)) t₀ x)
    (hnew : H.ForallBack (fun B u z => t₀ < u → u = B.start → ¬ N B z) t₀ x)
    (hkey : H.ForallBack (fun B u z => t₀ < u → u ∈ Ioo B.start B.finish →
      ScalLEOnBall ρ' Q B u z) t₀ x)
    (hfin : t₀ = S.finish → ScalLEOnBall ρ' Q S S.finish x) :
    H.valueBack (fun B u z => u = B.start ∧ N B z) t₀ x ∨
      ∃ t₁ ∈ Ico a t₀, H.IsUnscathed t₁ x ∧ H.ForallBack (ScalLEOnBall ρ (2 * Q)) t₁ x ∧
        H.ForallBack (fun B u z => t₁ < u → u = B.start → ¬ N B z) t₁ x := by
  have hρρ' : ρ < ρ' := hρ₁.trans_le hρ'
  induction H with
  | start S =>
    obtain ⟨h0, hval, -⟩ := hH
    have hlt : S.start < t₀ := h0.trans_lt (ha.trans_lt ht₀.1)
    have hnow : ScalLEOnBall ρ' Q S t₀ x := by
      rcases ht₀.2.eq_or_lt with heq | hlt'
      · exact heq ▸ hfin heq
      · exact hval.scalLEOnBall_of_forall_gt ⟨hlt.le, ht₀.2⟩ hlt' le_rfl fun u hu' =>
          hkey u ⟨max_le hu'.1.le (hlt.le.trans hu'.1.le), hu'.2.le⟩ hu'.1
            ⟨hlt.trans hu'.1, hu'.2⟩
    obtain ⟨t₁, h1, h2, h3, h4⟩ := hval.exists_lt_scalLEOnBall hQ hρρ' ⟨hlt, ht₀.2⟩ ht₀.1 hnow
    refine Or.inr ⟨t₁, ⟨h1.le, h3⟩, h2.le, fun t ht => ?_, fun t ht h' he => ?_⟩
    · rcases le_or_gt t t₀ with ht' | ht'
      · exact h4 t ⟨(le_max_left _ _).trans ht.1, ht'⟩
      · exact h t ⟨max_le ht'.le (hlt.le.trans ht'.le), ht.2⟩
    · exact absurd (he ▸ h') h2.not_gt
  | @surgery A H B old ih =>
    obtain ⟨hA, hsurg, hB⟩ := hH
    rcases lt_or_ge t₀ B.start with hlt | hge
    · obtain ⟨hx, huA⟩ := hu.resolve_left hlt.not_ge
      rcases ih hA ⟨ht₀.1, hsurg.time_eq ▸ hlt.le⟩ huA (h.2 hlt hx) (hnew.2 hlt hx)
        (hkey.2 hlt hx) fun he => absurd (he.trans hsurg.time_eq.symm) hlt.ne with
        hN | ⟨t₁, h1, h2, h3, h4⟩
      · left
        rw [valueBack, if_neg hlt.not_ge]
        exact hN
      · have hup : ∀ {t : ℝ}, t ∈ Icc (max t₁ B.start) B.finish →
            t ∈ Icc (max t₀ B.start) B.finish ∧ t₀ < t := fun ht =>
          ⟨⟨max_le (hlt.le.trans ((le_max_right _ _).trans ht.1)) ((le_max_right _ _).trans ht.1),
            ht.2⟩, hlt.trans_le ((le_max_right _ _).trans ht.1)⟩
        exact Or.inr ⟨t₁, h1, Or.inr ⟨hx, h2⟩, ⟨fun t ht => h.1 t (hup ht).1, fun _ _ => h3⟩,
          fun t ht _ he => hnew.1 t (hup ht).1 (hup ht).2 he, fun _ _ => h4⟩
    have hnow : ScalLEOnBall ρ' Q B t₀ x := by
      rcases ht₀.2.eq_or_lt with heq | hlt'
      · exact heq ▸ hfin heq
      · exact hB.scalLEOnBall_of_forall_gt ⟨hge, ht₀.2⟩ hlt' le_rfl fun u hu' =>
          hkey.1 u ⟨max_le hu'.1.le (hge.trans hu'.1.le), hu'.2.le⟩ hu'.1
            ⟨hge.trans_lt hu'.1, hu'.2⟩
    rcases hge.lt_or_eq with hlt | heq
    · obtain ⟨t₁, h1, h2, h3, h4⟩ := hB.exists_lt_scalLEOnBall hQ hρρ' ⟨hlt, ht₀.2⟩ ht₀.1 hnow
      refine Or.inr ⟨t₁, ⟨h1.le, h3⟩, Or.inl h2.le, forallBack_of_start_lt h2 fun t ht => ?_,
        forallBack_of_start_lt h2 fun t _ h' he => absurd (he ▸ h') h2.not_gt⟩
      rcases le_or_gt t t₀ with ht' | ht'
      · exact h4 t ⟨ht.1, ht'⟩
      · exact h.1 t ⟨max_le ht'.le (hge.trans ht'.le), ht.2⟩
    · subst heq
      by_cases hN : N B x
      · left
        rw [valueBack, if_pos le_rfl]
        exact ⟨rfl, hN⟩
      have hsub := hsource hsurg x hN
      have hx : x ∈ old.source := hsub (mem_ball_self _ x (hρ.trans hρ₁))
      obtain ⟨ρ'', h5, h6⟩ := exists_between hρ₁
      have hAfin := hsurg.scalLEOnBall_finish (hρ.trans h5) h6 hsub fun y hy =>
        hnow y (ball_subset_ball hρ' hy)
      obtain ⟨t₁, h1, h2, h3, h4⟩ := hA.isValid.exists_lt_scalLEOnBall hQ h5
        (right_mem_Ioc.2 A.start_lt_finish) (hsurg.time_eq ▸ ht₀.1) hAfin
      have hup : ∀ {t : ℝ}, t ∈ Icc (max t₁ B.start) B.finish →
          t ∈ Icc (max B.start B.start) B.finish := fun ht =>
        ⟨max_le ((le_max_right _ _).trans ht.1) ((le_max_right _ _).trans ht.1), ht.2⟩
      refine Or.inr ⟨t₁, ⟨h1.le, hsurg.time_eq ▸ h3⟩, Or.inr ⟨hx, ?_⟩,
        ⟨fun t ht => h.1 t (hup ht), fun _ _ => forallBack_of_start_lt h2 h4⟩,
        fun t ht _ _ => hN,
        fun _ _ => forallBack_of_start_lt h2 fun t _ h' he => absurd (he ▸ h') h2.not_gt⟩
      cases H with
      | start S => exact h2.le
      | surgery => exact Or.inl h2.le

/-- **The continuity argument.** A bound `2 Q` on the balls of radius `ρ` along the trajectory of
a point that improves to `Q` on the balls of radius `ρ'` inside the stages, wherever it has been
carried, holds back to a time `s` at which `N` holds of a surgery, or back to `a`, and the point
exists back to then.  Where `N` fails at a surgery the balls of radius `ρ₁` consist of old
points. -/
theorem exists_forallBack_scalLEOnBall (hH : H.IsBubblingOff P) (hQ : 0 < Q) (hρ : 0 < ρ)
    (hρ₁ : ρ < ρ₁) (hρ' : ρ₁ ≤ ρ') (ha : 0 ≤ a) (haS : a ≤ S.finish)
    {N : ∀ B : Stage.{u}, B.space.carrier → Prop}
    (hsource : ∀ {A B : Stage.{u}} {old : OpenPartialHomeomorph B.space.carrier A.space.carrier},
      IsSurgery P A B old → ∀ z, ¬ N B z →
        Riemannian.ball (B.metric B.start) z ρ₁ ⊆ old.source)
    (hfin : ScalLEOnBall ρ' Q S S.finish x)
    (hstep : ∀ s ∈ Ico a S.finish, H.IsUnscathed s x →
      H.ForallBack (ScalLEOnBall ρ (2 * Q)) s x →
      H.ForallBack (fun B u z => s < u → u = B.start → ¬ N B z) s x →
      H.ForallBack (fun B u z => s < u → u ∈ Ioo B.start B.finish → ScalLEOnBall ρ' Q B u z) s x) :
    ∃ s ∈ Icc a S.finish,
      (s = a ∨ a < s ∧ H.valueBack (fun B u z => u = B.start ∧ N B z) s x) ∧
      H.IsUnscathed s x ∧ H.ForallBack (ScalLEOnBall ρ (2 * Q)) s x ∧
      H.ForallBack (fun B u z => s < u → u = B.start → ¬ N B z) s x := by
  set G := {s | a ≤ s ∧ s ≤ S.finish ∧ H.IsUnscathed s x ∧
    H.ForallBack (ScalLEOnBall ρ (2 * Q)) s x ∧
    H.ForallBack (fun B u z => s < u → u = B.start → ¬ N B z) s x}
  have hnow : ScalLEOnBall ρ (2 * Q) S S.finish x := fun y hy =>
    (hfin y (ball_subset_ball (hρ₁.le.trans hρ') hy)).trans (by linarith)
  have hG : S.finish ∈ G := by
    refine ⟨haS, le_rfl, ?_, forallBack_of_start_lt S.start_lt_finish fun t ht => ?_,
      forallBack_of_start_lt S.start_lt_finish fun t ht h' => absurd h' ht.2.not_gt⟩
    · cases H with
      | start S => exact S.start_lt_finish.le
      | surgery => exact Or.inl S.start_lt_finish.le
    · rwa [le_antisymm ht.2 ht.1]
  have hbdd : BddBelow G := ⟨a, fun s hs => hs.1⟩
  set t₀ := sInf G
  have h₀S : t₀ ≤ S.finish := csInf_le hbdd hG
  have hgt : ∀ s, t₀ < s → H.IsUnscathed s x ∧ H.ForallBack (ScalLEOnBall ρ (2 * Q)) s x ∧
      H.ForallBack (fun B u z => s < u → u = B.start → ¬ N B z) s x := by
    intro s hs
    obtain ⟨s', hs', hlt⟩ := exists_lt_of_csInf_lt ⟨_, hG⟩ hs
    exact ⟨hs'.2.2.1.mono hlt.le, hs'.2.2.2.1.mono_time hlt.le,
      hs'.2.2.2.2.guard_mono hlt.le⟩
  have hu : H.IsUnscathed t₀ x := isUnscathed_of_forall_gt fun s hs => (hgt s hs).1
  obtain ⟨hp, hnew⟩ : H.ForallBack (ScalLEOnBall ρ (2 * Q)) t₀ x ∧
      H.ForallBack (fun B u z => t₀ < u → u = B.start → ¬ N B z) t₀ x := by
    rcases h₀S.eq_or_lt with heq | hlt
    · exact heq ▸ hG.2.2.2
    · exact ⟨forallBack_scalLEOnBall_of_forall_gt hH hlt fun s hs => (hgt s hs.1).2.1,
        forallBack_of_forall_gt hH hlt fun s hs => (hgt s hs.1).2.2⟩
  rcases (le_csInf ⟨_, hG⟩ fun s hs => hs.1).eq_or_lt with heq | hlt
  · exact ⟨t₀, ⟨heq.le, h₀S⟩, Or.inl heq.symm, hu, hp, hnew⟩
  have hkey : H.ForallBack
      (fun B u z => t₀ < u → u ∈ Ioo B.start B.finish → ScalLEOnBall ρ' Q B u z) t₀ x := by
    rcases h₀S.eq_or_lt with heq | hlt'
    · refine forallBack_of_start_lt (heq ▸ S.start_lt_finish) fun t ht h1 => ?_
      exact absurd (heq ▸ ht.2) h1.not_ge
    · exact hstep t₀ ⟨hlt.le, hlt'⟩ hu hp hnew
  rcases exists_lt_forallBack_scalLEOnBall hH hQ hρ hρ₁ hρ' ha hsource ⟨hlt, h₀S⟩ hu hp hnew
    hkey (fun _ => hfin) with hN | ⟨t₁, h1, h2, h3, h4⟩
  · exact ⟨t₀, ⟨hlt.le, h₀S⟩, Or.inr ⟨hlt, hN⟩, hu, hp, hnew⟩
  · exact absurd h1.2 (csInf_le hbdd ⟨h1.1, h1.2.le.trans h₀S, h2, h3, h4⟩).not_gt

end History

end Riemannian.Surgery
