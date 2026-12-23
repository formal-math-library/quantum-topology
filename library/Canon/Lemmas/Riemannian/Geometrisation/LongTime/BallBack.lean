/-
Balls of a history pulled back to the last stage, and how they grow backwards in time.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BallDistortion
import Canon.Lemmas.Riemannian.Geometrisation.NormalisedHistory
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Backward

/-!
# Balls backwards along a history

A ball at an earlier time is seen in the last stage through the points that survive.  Let a point
`x` be unscathed back to a time `a`, let a property hold on the balls of radius `r` about its
trajectory, and let these balls consist of old points at the surgeries.  Where the curvature is
bounded in slightly smaller balls, the balls about `x` then grow backwards at the rate of distance
distortion, also across surgeries, which are isometries there; so the points of the smaller balls
are unscathed too.

* `Riemannian.Surgery.History.ballBack`: the points of the last stage that were in a ball at an
  earlier time.
* `Riemannian.Surgery.BallCond`: the condition on the balls along the trajectory.
* `Riemannian.Surgery.History.valueBack_of_mem_ballBack`, `isUnscathed_of_mem_ballBack`: what
  membership gives.
* `Riemannian.Surgery.History.ballBack_grow`: the growth backwards.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

universe u

variable {P : SurgeryParams} {S : Stage.{u}}

/-- At the time `u` the property `p` holds on the ball of radius `r` about `z`, and if `u` is a
time of surgery after `a` then `z` satisfies `good`. -/
def BallCond (a r : ℝ) (good : ∀ B : Stage.{u}, B.space.carrier → Prop)
    (p : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop) (B : Stage.{u}) (u : ℝ)
    (z : B.space.carrier) : Prop :=
  (∀ y ∈ Riemannian.ball (B.metric u) z r, p B u y) ∧ (a < u → u = B.start → good B z)

namespace History

/-- The points of the last stage that were at distance less than `c` from the point `x`, followed
backwards, at the time `t`. -/
def ballBack (t : ℝ) : {S : Stage.{u}} → History S → S.space.carrier → ℝ → Set S.space.carrier
  | _, .start S, x, c => Riemannian.ball (S.metric t) x c
  | _, .surgery H B old, x, c =>
      if B.start ≤ t then Riemannian.ball (B.metric t) x c
      else {z | z ∈ old.source ∧ old z ∈ H.ballBack t (old x) c}

variable {H : History S} {a r : ℝ}

/-- During the last stage the balls are those of its metrics. -/
theorem ballBack_of_start_le {t : ℝ} (ht : S.start ≤ t) (x : S.space.carrier) (c : ℝ) :
    H.ballBack t x c = Riemannian.ball (S.metric t) x c := by
  cases H with
  | start S => rfl
  | surgery H B old => exact if_pos ht

/-- The balls grow with the radius. -/
theorem ballBack_mono {t c c' : ℝ} (hc : c ≤ c') (x : S.space.carrier) :
    H.ballBack t x c ⊆ H.ballBack t x c' := by
  induction H with
  | start S => exact ball_subset_ball hc
  | @surgery A H B old ih =>
    rw [ballBack, ballBack]
    split
    · exact ball_subset_ball hc
    · exact fun z hz => ⟨hz.1, ih (old x) hz.2⟩

/-- The points of the balls about an unscathed point are unscathed. -/
theorem isUnscathed_of_mem_ballBack {s c : ℝ} {x z : S.space.carrier} (hu : H.IsUnscathed s x)
    (hz : z ∈ H.ballBack s x c) : H.IsUnscathed s z := by
  induction H with
  | start S => exact hu
  | @surgery A H B old ih =>
    rcases le_or_gt B.start s with h | h
    · exact Or.inl h
    · rw [ballBack, if_neg h.not_ge] at hz
      exact Or.inr ⟨hz.1, ih (hu.resolve_left h.not_ge).2 hz.2⟩

/-- A property on a ball about the trajectory holds at the points of the ball followed
backwards. -/
theorem valueBack_of_mem_ballBack {p : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop} {t c : ℝ}
    {x z : S.space.carrier}
    (h : H.valueBack (fun B u y => ∀ w ∈ Riemannian.ball (B.metric u) y c, p B u w) t x)
    (hz : z ∈ H.ballBack t x c) : H.valueBack p t z := by
  induction H with
  | start S => exact h z hz
  | @surgery A H B old ih =>
    rw [valueBack] at h ⊢
    rw [ballBack] at hz
    split at hz
    · next hB => rw [if_pos hB] at h ⊢; exact h z hz
    · next hB => rw [if_neg hB] at h ⊢; exact ih h hz.2

/-- A function of a quantity followed backwards is the function of its value. -/
theorem valueBack_comp {α β : Sort*} (g : α → β) (f : ∀ S : Stage.{u}, ℝ → S.space.carrier → α)
    (t : ℝ) (x : S.space.carrier) :
    H.valueBack (fun B u z => g (f B u z)) t x = g (H.valueBack f t x) := by
  induction H with
  | start S => rfl
  | surgery H B old ih => simp only [History.valueBack]; split <;> simp [*]

/-- A weaker condition holds backwards as well. -/
theorem valueBack_mono {p q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop}
    (hpq : ∀ (S : Stage.{u}) t x, p S t x → q S t x) {t : ℝ} {x : S.space.carrier}
    (h : H.valueBack p t x) : H.valueBack q t x := by
  induction H with
  | start S => exact hpq S t x h
  | @surgery A H B old ih =>
    rw [History.valueBack] at h ⊢
    split at h
    · next hB => rw [if_pos hB]; exact hpq B t x h
    · next hB => rw [if_neg hB]; exact ih h

/-- A weaker condition holds along the trajectory as well. -/
theorem ForallBack.imp {p q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop}
    (hpq : ∀ (S : Stage.{u}) t x, p S t x → q S t x) {s : ℝ} :
    ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
      H.ForallBack p s x → H.ForallBack q s x
  | _, .start S, x, h => fun t ht => hpq S t x (h t ht)
  | _, .surgery _ B _, x, h =>
      ⟨fun t ht => hpq B t x (h.1 t ht), fun h1 h2 => (h.2 h1 h2).imp hpq⟩

/-- Along the trajectory of an unscathed point a condition holds at each time. -/
theorem ForallBack.valueBack {p : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop} {s t : ℝ}
    {x : S.space.carrier} (hH : H.IsBubblingOff P) (hu : H.IsUnscathed s x)
    (h : H.ForallBack p s x) (ht : t ∈ Icc s S.finish) : H.valueBack p t x := by
  induction H with
  | start S => exact h t ⟨max_le ht.1 ((show S.start ≤ s from hu).trans ht.1), ht.2⟩
  | @surgery A H B old ih =>
    obtain ⟨hA, hsurg, -⟩ := hH
    rw [History.valueBack]
    split
    · next hB => exact h.1 t ⟨max_le ht.1 hB, ht.2⟩
    · next hB =>
      have hlt : s < B.start := ht.1.trans_lt (not_le.1 hB)
      obtain ⟨hx, hu'⟩ := hu.resolve_left hlt.not_ge
      exact ih hA hu' (h.2 hlt hx) ⟨ht.1, (not_le.1 hB).le.trans_eq hsurg.time_eq⟩

end History

/-- A surgery maps a ball of old points into the ball about the image. -/
theorem IsSurgery.map_mem_ball {A B : Stage.{u}}
    {old : OpenPartialHomeomorph B.space.carrier A.space.carrier} (h : IsSurgery P A B old)
    {x z : B.space.carrier} {c : ℝ} (hsub : Riemannian.ball (B.metric B.start) x c ⊆ old.source)
    (hz : z ∈ Riemannian.ball (B.metric B.start) x c) :
    old z ∈ Riemannian.ball (A.metric A.finish) (old x) c := by
  have h1 := riemannianEDist_map_le (R := ENNReal.ofReal c) (p := x) h.contMDiffOn_old
    (zero_le_one (α := ℝ)) (g := B.metric B.start) (h := A.metric A.finish)
    (fun y hy v => by
      rw [one_pow, one_mul, Global.comapForm_apply]
      exact (h.isometry y hy v v).le)
    (fun y hy => hsub hy) hz
  rw [ENNReal.ofReal_one, one_mul] at h1
  exact h1.trans_lt hz

/-- The ball about the image is covered if a larger ball consists of old points. -/
theorem IsSurgery.exists_mem_ball_preimage {A B : Stage.{u}}
    {old : OpenPartialHomeomorph B.space.carrier A.space.carrier} (h : IsSurgery P A B old)
    {x : B.space.carrier} {z : A.space.carrier} {c r : ℝ} (hc : c < r)
    (hsub : Riemannian.ball (B.metric B.start) x r ⊆ old.source)
    (hz : z ∈ Riemannian.ball (A.metric A.finish) (old x) c) :
    ∃ q ∈ Riemannian.ball (B.metric B.start) x c, old q = z := by
  have hc0 : 0 < c := ENNReal.ofReal_pos.1 (pos_of_gt hz)
  let _ : RiemannianBundle (fun x : B.space.carrier => TangentSpace (𝓡 3) x) :=
    ⟨(B.metric B.start).toRiemannianMetric⟩
  have hK := isCompact_setOf_riemannianEDist_le (B.metric B.start) (IsComplete.of_compactSpace _) x c
  obtain ⟨q, hq, hqz⟩ := exists_preimage_of_riemannianEDist_lt (R := ENNReal.ofReal c) (p := x)
    (g := B.metric B.start) (h := A.metric A.finish) h.contMDiffOn_old one_pos
    (fun y hy v => by
      rw [one_pow, one_mul, Global.comapForm_apply]
      exact (h.isometry y hy v v).ge) hK
    (fun y hy => hsub (show _ < ENNReal.ofReal r from
      lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (hc0.trans hc)).2 hc)))
    (fun y hy => le_of_lt hy) (z := z) (by rw [ENNReal.ofReal_one, one_mul]; exact hz)
  exact ⟨q, hq, hqz⟩

namespace History

variable {H : History S} {a r : ℝ} {good : ∀ B : Stage.{u}, B.space.carrier → Prop}
  {p : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop}

/-- **Balls grow backwards at most at the rate of distance distortion, surgeries included.**  The
property `p` gives `Ric ≤ (R/2 + Λ) g`, good points of surgeries have balls of radius `r` of old
points, and `R ≤ K` is assumed in the balls of radius `ρ < r`, where `Λ ≤ K`. -/
theorem ballBack_grow (hH : H.IsBubblingOff P)
    (hsrc : ∀ {A B : Stage.{u}} {old : OpenPartialHomeomorph B.space.carrier A.space.carrier},
      IsSurgery P A B old → ∀ z, good B z → Riemannian.ball (B.metric B.start) z r ⊆ old.source)
    {x : S.space.carrier} (hu : H.IsUnscathed a x) (h : H.ForallBack (BallCond a r good p) a x)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hp : ∀ (A : Stage.{u}) (t : ℝ) (z : A.space.carrier), p A t z → ∀ v,
      ricciTensor (A.metric t) z v v ≤
        (Global.scal (A.metric t) z / 2 + Λ) * (A.metric t).inner z v v)
    {s t ρ K r₀ d : ℝ} (has : a ≤ s) (hst : s ≤ t) (htS : t ≤ S.finish) (hρ : ρ < r) (hK : Λ ≤ K)
    (hr₀ : 0 < r₀)
    (hR : ∀ u ∈ Icc s t, H.valueBack (fun B u z =>
      ∀ y ∈ Riemannian.ball (B.metric u) z ρ, Global.scal (B.metric u) y ≤ K) u x)
    (hd : d + 4 * (K * r₀ + r₀⁻¹) * (t - s) + r₀ ≤ ρ) :
    H.ballBack t x d ⊆ H.ballBack s x (d + 4 * (K * r₀ + r₀⁻¹) * (t - s)) := by
  -- the rate on a single stage
  have hstage : ∀ (A : Stage.{u}) (x : A.space.carrier) {s t d : ℝ}, A.start ≤ s → s ≤ t →
      t ≤ A.finish → d + 4 * (K * r₀ + r₀⁻¹) * (t - s) + r₀ ≤ ρ →
      (∀ u ∈ Icc s t, ∀ z ∈ Riemannian.ball (A.metric u) x ρ,
        p A u z ∧ Global.scal (A.metric u) z ≤ K) →
      Riemannian.ball (A.metric t) x d ⊆
        Riemannian.ball (A.metric s) x (d + 4 * (K * r₀ + r₀⁻¹) * (t - s)) := by
    intro A x s t d hAs hst htA hd hball
    rcases hst.eq_or_lt with rfl | hlt
    · simp
    have hflow := A.flow.mono (Icc_subset_Icc hAs htA) ordConnected_Icc
      (nontrivial_of_lt (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hlt)
    have hK0 : 0 ≤ K := hΛ.trans hK
    set C := 3 * K / 4
    have hC : 0 ≤ C := by positivity
    have hrate : 2 * ((3 : ℕ) - 1 : ℝ) * (C * r₀ + r₀⁻¹) * (t - s) ≤
        4 * (K * r₀ + r₀⁻¹) * (t - s) := by
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hst)
      simp only [C]
      push_cast
      linarith [mul_nonneg hK0 hr₀.le]
    refine (hflow.ball_subset_ball_add (ρ := ρ) (by norm_num) hst hC hr₀ (by linarith)
      fun u hu z hz v => ?_).trans (ball_subset_ball (by linarith))
    obtain ⟨h1, h2⟩ := hball u hu z hz
    refine (hp A u z h1 v).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · simp only [C]
      push_cast
      linarith
    · rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact ((A.metric u).pos z v hv).le
  induction H generalizing s t d with
  | start S =>
    have hS : S.start ≤ a := hu
    exact hstage S x (hS.trans has) hst htS hd fun u hu' z hz =>
      ⟨(h u ⟨max_le (has.trans hu'.1) (hS.trans (has.trans hu'.1)), hu'.2.trans htS⟩).1 z
        (ball_subset_ball hρ.le hz), hR u hu' z hz⟩
  | @surgery A H B old ih =>
    obtain ⟨hHA, hsurg, -⟩ := hH
    -- the part in the last stage
    have hlast : ∀ {s t d : ℝ}, a ≤ s → B.start ≤ s → s ≤ t → t ≤ B.finish →
        (∀ u ∈ Icc s t, (surgery H B old).valueBack (fun B u z =>
          ∀ y ∈ Riemannian.ball (B.metric u) z ρ, Global.scal (B.metric u) y ≤ K) u x) →
        d + 4 * (K * r₀ + r₀⁻¹) * (t - s) + r₀ ≤ ρ →
        Riemannian.ball (B.metric t) x d ⊆
          Riemannian.ball (B.metric s) x (d + 4 * (K * r₀ + r₀⁻¹) * (t - s)) :=
      fun {s t d} has hBs hst htB hR hd => hstage B x hBs hst htB hd fun u hu' z hz => by
        have h2 := hR u hu'
        rw [valueBack_of_start_le _ (hBs.trans hu'.1)] at h2
        exact ⟨(h.1 u ⟨max_le (has.trans hu'.1) (hBs.trans hu'.1), hu'.2.trans htB⟩).1 z
          (ball_subset_ball hρ.le hz), h2 z hz⟩
    rcases le_or_gt B.start s with hBs | hBs
    · rw [ballBack_of_start_le hBs, ballBack_of_start_le (hBs.trans hst)]
      exact hlast has hBs hst htS hR hd
    have haB : a < B.start := has.trans_lt hBs
    obtain ⟨hx, hu'⟩ := hu.resolve_left haB.not_ge
    have hsubr : Riemannian.ball (B.metric B.start) x r ⊆ old.source := hsrc hsurg x
      ((h.1 B.start ⟨(max_eq_right haB.le).le, B.start_lt_finish.le⟩).2 haB rfl)
    -- the part before the surgery
    have hA : ∀ {t d : ℝ}, s ≤ t → t ≤ A.finish →
        (∀ u ∈ Icc s t, (surgery H B old).valueBack (fun B u z =>
          ∀ y ∈ Riemannian.ball (B.metric u) z ρ, Global.scal (B.metric u) y ≤ K) u x) →
        d + 4 * (K * r₀ + r₀⁻¹) * (t - s) + r₀ ≤ ρ →
        H.ballBack t (old x) d ⊆ H.ballBack s (old x) (d + 4 * (K * r₀ + r₀⁻¹) * (t - s)) := by
      intro t d hst htA hR hd
      refine ih hHA hu' (h.2 haB hx) has hst htA (fun u hu => ?_) hd
      have hval := hR u hu
      rcases (hu.2.trans htA).lt_or_eq with hlt | rfl
      · rwa [valueBack, if_neg (by rw [hsurg.time_eq]; exact hlt.not_ge)] at hval
      · have hT : B.start = A.finish := hsurg.time_eq
        rw [valueBack_of_start_le _ hT.le, ← hT] at hval
        rw [valueBack_of_start_le _ A.start_lt_finish.le]
        intro z hz
        obtain ⟨q, hq, rfl⟩ := hsurg.exists_mem_ball_preimage hρ hsubr hz
        rw [← scal_start_eq hsurg (hsubr (ball_subset_ball hρ.le hq))]
        exact hval q hq
    have hsA : s ≤ A.finish := hsurg.time_eq ▸ hBs.le
    rcases lt_or_ge t B.start with htB | hBt
    · rw [ballBack, if_neg htB.not_ge, ballBack, if_neg (hst.trans_lt htB).not_ge]
      exact fun z hz => ⟨hz.1, hA hst (hsurg.time_eq ▸ htB.le) hR hd hz.2⟩
    · have hrate : 0 ≤ 4 * (K * r₀ + r₀⁻¹) :=
        mul_nonneg zero_le_four (add_nonneg (mul_nonneg (hΛ.trans hK) hr₀.le) (inv_nonneg.2 hr₀.le))
      set d' := d + 4 * (K * r₀ + r₀⁻¹) * (t - B.start)
      have hd' : d' + 4 * (K * r₀ + r₀⁻¹) * (B.start - s) + r₀ ≤ ρ := by
        simp only [d']; linarith
      intro z hz
      rw [ballBack, if_pos hBt] at hz
      have h1 := hlast haB.le le_rfl hBt htS
        (fun u hu => hR u ⟨hBs.le.trans hu.1, hu.2⟩)
        (by linarith [mul_nonneg hrate (sub_nonneg.2 hBs.le)]) hz
      have hd'r : d' ≤ r := by linarith [mul_nonneg hrate (sub_nonneg.2 hBs.le)]
      have hsub' := (ball_subset_ball hd'r).trans hsubr
      have h2 := hA hsA le_rfl (fun u hu => hR u ⟨hu.1, hu.2.trans (hsurg.time_eq ▸ hBt)⟩)
        (by rw [← hsurg.time_eq]; exact hd')
        (by rw [ballBack_of_start_le A.start_lt_finish.le]; exact hsurg.map_mem_ball hsub' h1)
      rw [ballBack, if_neg hBs.not_ge]
      refine ⟨hsub' h1, ?_⟩
      rw [← hsurg.time_eq] at h2
      convert h2 using 2
      simp only [d']; ring

end History

end Riemannian.Surgery
