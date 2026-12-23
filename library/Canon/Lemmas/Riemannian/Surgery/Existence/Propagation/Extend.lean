/-
A bound along trajectories extends backwards in time.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BallBack
import Canon.Lemmas.Riemannian.Surgery.Existence.NewPoints
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.BackwardInduction
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Setting
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Truncate

/-!
# Extending a bound backwards in time

Let `R` along the trajectory of a point be bounded back to a time `b` and be at most `Q` there, and
let `|∂R/∂t| ≤ C R²` hold along it where `R ≥ Q`, while it stays bounded. Then it is at most `2 Q`
for the time `1 / (4 C Q)` before `b`, as long as the point was not made by a surgery then. The
bound on the rate is asked only while the bound holds, as canonical neighbourhoods near bounded
trajectories give it.

* `Riemannian.Surgery.Stage.scal_le_div_of_guarded_rate`: the bound in one stage.
* `Riemannian.Surgery.History.IsBubblingOff.scalLEBack_extend`: along a history.
* `Riemannian.Surgery.exists_isBoundedBack_extend`: the step of the backward induction;
  `exists_isBoundedBack_extend_of_window` asks less of the surgeries.
* `Riemannian.Surgery.exists_scalLEBack_extend_finish`: the same at one distance from the present.
* `Riemannian.Surgery.BlowUpSequence.eventually_rate`: the rate in a blow-up sequence.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

universe u

variable {P : SurgeryParams}

/-- **Along one stage, with a guarded rate.** If `|∂R/∂t| ≤ C R²` along a point where `R ≥ Q`
while `R ≤ 2 Q` since, then a bound `Q / (1 - C Q (b - e))` at the time `e` holds at the times
`t` before, back to a time `a` with `C Q (b - a) ≤ 1/4`. -/
theorem Stage.scal_le_div_of_guarded_rate {S : Stage.{u}} {x : S.space.carrier} {C Q a b e : ℝ}
    (hC : 0 ≤ C) (hQ : 0 < Q) (ha : S.start ≤ a) (he : e ≤ S.finish) (heb : e ≤ b)
    (hsmall : C * Q * (b - a) ≤ 1 / 4)
    (hrate : ∀ u ∈ Ioo a e, (∀ r ∈ Icc u e, Global.scal (S.metric r) x ≤ 2 * Q) →
      Q ≤ Global.scal (S.metric u) x →
      |Global.lap (S.metric u) (Global.scal (S.metric u)) x +
        2 * Global.ricNormSq (S.metric u) x| ≤ C * Global.scal (S.metric u) x ^ 2)
    (hx : Global.scal (S.metric e) x ≤ Q / (1 - C * Q * (b - e))) :
    ∀ t ∈ Icc a e, Global.scal (S.metric t) x ≤ Q / (1 - C * Q * (b - t)) := by
  set f : ℝ → ℝ := fun t => Global.scal (S.metric t) x
  have hcont : ContinuousOn f (Icc S.start S.finish) := fun t ht =>
    (S.flow.hasDerivWithinAt_scal ht x).continuousWithinAt
  have hsm : ∀ {t}, a ≤ t → C * Q * (b - t) ≤ 1 / 4 := fun {t} ht =>
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC hQ.le)).trans hsmall
  have hlt : ∀ {t}, a ≤ t → Q / (1 - C * Q * (b - t)) < 2 * Q := fun {t} ht => by
    rw [div_lt_iff₀ (by linarith [hsm ht])]
    nlinarith [hsm ht]
  -- the guard gives the bound
  have hgood : ∀ t ∈ Icc a e, (∀ r ∈ Ioc t e, f r ≤ 2 * Q) →
      f t ≤ Q / (1 - C * Q * (b - t)) := fun t ht h => by
    rcases ht.2.eq_or_lt with rfl | hte
    · exact hx
    have hste : S.start < e := (ha.trans ht.1).trans_lt hte
    refine scal_le_div_of_rate (S := S.truncate e hste he) hC hQ heb
      ⟨ha.trans ht.1, ht.2⟩ ((hsm ht.1).trans (by norm_num)) (fun u hu hQu => ?_) hx
    exact hrate u ⟨ht.1.trans_lt hu.1, hu.2⟩ (fun r hr => h r ⟨hu.1.trans_le hr.1, hr.2⟩) hQu
  suffices key : ∀ t ∈ Icc a e, f t ≤ 2 * Q from fun t ht =>
    hgood t ht fun r hr => key r ⟨ht.1.trans hr.1.le, hr.2⟩
  intro t ht
  set E := {r ∈ Icc a e | ∀ r' ∈ Icc r e, f r' ≤ 2 * Q}
  have hae : a ≤ e := ht.1.trans ht.2
  have heE : e ∈ E := ⟨right_mem_Icc.2 hae, fun r hr => by
    rw [le_antisymm hr.2 hr.1]
    exact hx.trans (hlt hae).le⟩
  have hEb : BddBelow E := ⟨a, fun r hr => hr.1.1⟩
  set c := sInf E
  have hca : a ≤ c := le_csInf ⟨e, heE⟩ fun r hr => hr.1.1
  have hce : c ≤ e := csInf_le hEb heE
  have hright : ∀ r ∈ Ioc c e, f r ≤ 2 * Q := fun r hr => by
    obtain ⟨r₀, hr₀, hlt⟩ := exists_lt_of_csInf_lt ⟨e, heE⟩ hr.1
    exact hr₀.2 r ⟨hlt.le, hr.2⟩
  have hfc : f c < 2 * Q := (hgood c ⟨hca, hce⟩ hright).trans_lt (hlt hca)
  rcases hca.eq_or_lt with hac | hac
  · rcases ht.1.eq_or_lt with rfl | hat
    · rw [hac]; exact hfc.le
    · exact hright t ⟨hac ▸ hat, ht.2⟩
  exfalso
  have hev : ∀ᶠ r in 𝓝[Icc S.start S.finish] c, f r < 2 * Q :=
    (hcont c ⟨ha.trans hca, hce.trans he⟩).eventually (Iio_mem_nhds hfc)
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  set c' := max a (c - d / 2)
  have hc' : c' < c := max_lt hac (by linarith)
  refine (notMem_of_lt_csInf hc' hEb) ⟨⟨le_max_left _ _, hc'.le.trans hce⟩, fun r hr => ?_⟩
  rcases lt_or_ge c r with hcr | hcr
  · exact hright r ⟨hcr, hr.2⟩
  · refine (hball ?_ ⟨(ha.trans (le_max_left _ _)).trans hr.1, hr.2.trans he⟩).le
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith [(le_max_right a (c - d / 2)).trans hr.1]

namespace History

/-- At the present a bound along the trajectory is one on the present value. -/
theorem scalLEBack_finish_of_le {S : Stage.{u}} {H : History S} {B : ℝ → ℝ} {x : S.space.carrier}
    (h : Global.scal (S.metric S.finish) x ≤ B S.finish) : H.ScalLEBack S.finish B x := by
  cases H with
  | start S =>
    exact ⟨S.start_lt_finish.le, fun t ht => by rwa [le_antisymm ht.2 ht.1]⟩
  | surgery H _ old =>
    refine ⟨fun t ht => ?_, .inl (Stage.start_lt_finish _).le⟩
    rwa [le_antisymm ht.2 ((le_max_left _ _).trans ht.1)]

/-- **Along a history.** Let `R ≤ M` along the trajectory of a point back to `b`, `R ≤ Q` there,
`2 Q ≤ M`, and while the bound `M` holds let `|∂R/∂t| ≤ C R²` hold along it where `R ≥ Q` inside
the stages and let no surgery have made the point. Then `R ≤ M` back to `s`, if
`C Q (b - s) ≤ 1/4`. -/
theorem IsBubblingOff.scalLEBack_extend {C Q M s b : ℝ} (hC : 0 ≤ C) (hQ : 0 < Q)
    (hM : 2 * Q ≤ M) (hs : 0 ≤ s) (hsb : s ≤ b) (hsmall : C * Q * (b - s) ≤ 1 / 4)
    {S : Stage.{u}} {H : History S} (hH : H.IsBubblingOff P) (hb : b ≤ S.finish)
    {w : S.space.carrier} (h0 : H.ScalLEBack b (fun _ => M) w) (hR : H.scalBack b w ≤ Q)
    (hrate : ∀ u ∈ Ioo s b, H.ScalLEBack u (fun _ => M) w →
      H.valueBack (fun S u z => S.start < u → Q ≤ Global.scal (S.metric u) z →
        |Global.lap (S.metric u) (Global.scal (S.metric u)) z +
          2 * Global.ricNormSq (S.metric u) z| ≤ C * Global.scal (S.metric u) z ^ 2) u w)
    (hnew : ∀ u ∈ Ioc s b, H.ScalLEBack u (fun _ => M) w → ¬ H.IsNewAt u w) :
    H.ScalLEBack s (fun _ => M) w := by
  suffices key : ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → ∀ {w : S.space.carrier}
      {e : ℝ}, s ≤ e → e ≤ S.finish → e ≤ b → H.ScalLEBack e (fun _ => M) w →
      H.scalBack e w ≤ Q / (1 - C * Q * (b - e)) →
      (∀ u ∈ Ioo s e, H.ScalLEBack u (fun _ => M) w →
        H.valueBack (fun S u z => S.start < u → Q ≤ Global.scal (S.metric u) z →
          |Global.lap (S.metric u) (Global.scal (S.metric u)) z +
            2 * Global.ricNormSq (S.metric u) z| ≤ C * Global.scal (S.metric u) z ^ 2) u w) →
      (∀ u ∈ Ioc s e, H.ScalLEBack u (fun _ => M) w → ¬ H.IsNewAt u w) →
      H.ScalLEBack s (fun _ => M) w from
    key hH hsb hb le_rfl h0 (by rw [sub_self, mul_zero, sub_zero, div_one]; exact hR) hrate hnew
  clear hrate hnew h0 hR hb hH
  have hsm : ∀ {t : ℝ}, s ≤ t → C * Q * (b - t) ≤ 1 / 4 := fun {t} ht =>
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC hQ.le)).trans hsmall
  have hqM : ∀ {t : ℝ}, s ≤ t → Q / (1 - C * Q * (b - t)) ≤ M := fun {t} ht =>
    (div_one_sub_le_two_mul hQ ((hsm ht).trans (by norm_num))).trans hM
  intro S H
  induction H with
  | start S =>
    intro hH w e hse he heb h0 hR hrate _
    have hS : S.start ≤ s := hH.1.le.trans hs
    have hctrl := Stage.scal_le_div_of_guarded_rate (x := w) hC hQ hS he heb hsmall
      (fun u hu hguard => by
        refine hrate u hu ⟨hS.trans hu.1.le, fun r hr => ?_⟩ (hS.trans_lt hu.1)
        rcases le_or_gt r e with hre | hre
        · exact (hguard r ⟨hr.1, hre⟩).trans hM
        · exact h0.2 r ⟨hre.le, hr.2⟩) hR
    refine ⟨hS, fun t ht => ?_⟩
    rcases le_or_gt t e with hte | hte
    · exact (hctrl t ⟨ht.1, hte⟩).trans (hqM ht.1)
    · exact h0.2 t ⟨hte.le, ht.2⟩
  | @surgery A H B old ih =>
    intro hH w e hse he heb h0 hR hrate hnew
    have htime := hH.2.1.time_eq
    rcases hse.eq_or_lt with rfl | hse'
    · exact h0
    -- the bound in the last stage
    have hlast : ∀ t ∈ Icc (max s B.start) B.finish,
        Global.scal (B.metric t) w ≤ M ∧ (t ≤ e → B.start < e →
          Global.scal (B.metric t) w ≤ Q / (1 - C * Q * (b - t))) := by
      by_cases hBe : B.start < e
      · have hR' : Global.scal (B.metric e) w ≤ Q / (1 - C * Q * (b - e)) := by
          rwa [scalBack_of_start_le hBe.le] at hR
        have hctrl := Stage.scal_le_div_of_guarded_rate (x := w) hC hQ (le_max_right s B.start)
          he heb (hsm (le_max_left _ _)) (fun u hu hguard => by
            have hBu : B.start < u := (le_max_right _ _).trans_lt hu.1
            have hsu : s < u := (le_max_left _ _).trans_lt hu.1
            have h := hrate u ⟨hsu, hu.2⟩ ⟨fun r hr => ?_, .inl hBu.le⟩
            · rw [valueBack_of_start_le _ hBu.le] at h
              exact h hBu
            rcases le_or_gt r e with hre | hre
            · exact (hguard r ⟨(le_max_left _ _).trans hr.1, hre⟩).trans hM
            · exact h0.1 r ⟨max_le hre.le ((le_max_right _ _).trans hr.1), hr.2⟩) hR'
        refine fun t ht => ⟨?_, fun hte _ => hctrl t ⟨ht.1, hte⟩⟩
        rcases le_or_gt t e with hte | hte
        · exact (hctrl t ⟨ht.1, hte⟩).trans (hqM ((le_max_left _ _).trans ht.1))
        · exact h0.1 t ⟨max_le hte.le ((le_max_right _ _).trans ht.1), ht.2⟩
      · exact fun t ht => ⟨h0.1 t ⟨max_le ((not_lt.1 hBe).trans ((le_max_right _ _).trans ht.1))
          ((le_max_right _ _).trans ht.1), ht.2⟩, fun _ h => absurd h hBe⟩
    refine ⟨fun t ht => (hlast t ht).1, or_iff_not_imp_left.2 fun hBs => ?_⟩
    push Not at hBs
    -- the guard seen from the stage before
    have hup : ∀ {u : ℝ}, s ≤ u → w ∈ old.source → H.ScalLEBack u (fun _ => M) (old w) →
        (History.surgery H B old).ScalLEBack u (fun _ => M) w := fun hu hx h =>
      ⟨fun t ht => (hlast t ⟨(max_le_max hu le_rfl).trans ht.1, ht.2⟩).1, .inr ⟨hx, h⟩⟩
    set e' := min e B.start
    have he's : s < e' := lt_min hse' hBs
    have hold : w ∈ old.source ∧ H.ScalLEBack e' (fun _ => M) (old w) ∧
        H.scalBack e' (old w) ≤ Q / (1 - C * Q * (b - e')) := by
      by_cases hBe : e < B.start
      · rw [show e' = e from min_eq_left hBe.le]
        obtain ⟨hx, h⟩ := h0.2.resolve_left hBe.not_ge
        rw [scalBack, valueBack, if_neg hBe.not_ge] at hR
        exact ⟨hx, h, hR⟩
      push Not at hBe
      rw [show e' = B.start from min_eq_right hBe]
      have hx : w ∈ old.source := by_contra fun hout => hnew B.start ⟨hBs, hBe⟩
        ⟨fun t ht => (hlast t ⟨(max_le_max hBs.le le_rfl).trans ht.1, ht.2⟩).1, .inl le_rfl⟩
        (.inl ⟨rfl, hout⟩)
      have hRB : Global.scal (B.metric B.start) w ≤ Q / (1 - C * Q * (b - B.start)) := by
        rcases hBe.eq_or_lt with hBe' | hBe'
        · rw [← hBe', scalBack_of_start_le le_rfl] at hR
          exact hR
        · exact (hlast B.start ⟨(max_eq_right hBs.le).le, B.start_lt_finish.le⟩).2 hBe hBe'
      rw [scal_start_eq hH.2.1 hx, htime] at hRB
      rw [htime]
      refine ⟨hx, scalLEBack_finish_of_le (hRB.trans (hqM (htime ▸ hBs).le)), ?_⟩
      rwa [scalBack_of_start_le A.start_lt_finish.le]
    refine ⟨hold.1, ih hH.1 he's.le ((min_le_right _ _).trans htime.le) ((min_le_left _ _).trans heb)
      hold.2.1 hold.2.2 (fun u hu hg => ?_) fun u hu hg hn => ?_⟩
    · have huB : u < B.start := hu.2.trans_le (min_le_right _ _)
      have h := hrate u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩ (hup hu.1.le hold.1 hg)
      rwa [valueBack, if_neg huB.not_ge] at h
    · exact hnew u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩ (hup hu.1.le hold.1 hg)
        (.inr ⟨(hn.le_start.trans_lt A.start_lt_finish).trans_eq htime.symm, hold.1, hn⟩)

end History

section Sequence

variable {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}} {H : ∀ k, History (S k)}
  {x : ∀ k, (S k).space.carrier} {Q : ℕ → ℝ} {C Q₀ : ℝ}

/-- **The step of the backward induction, with new points excluded in a window.** At bounded
distance from the base points, while `R` along a trajectory is at most a multiple of `Q`, let
`|∂R/∂t| ≤ C R²` hold along it where `R ≥ Q₀ Q`, and wherever there is a bound back to `T / Q` let
no surgery have made it within the time `η₀ / Q` before that. Then a bound back to `T / Q` with
`R ≤ B Q` there extends by a time that depends on `B` and `η₀` alone. -/
theorem exists_isBoundedBack_extend_of_window (hH : ∀ k, (H k).IsBubblingOff (P k))
    (hQ : ∀ k, 0 < Q k) (hfin : Tendsto (fun k => Q k * (S k).finish) atTop atTop) (hC : 0 ≤ C)
    (hrate : ∀ A K T : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k)
      (A / √(Q k)), ∀ u ∈ Ioo ((S k).finish - T / Q k) (S k).finish,
        (H k).ScalLEBack u (fun _ => K * Q k) w →
        (H k).valueBack (fun S' u z => S'.start < u → Q₀ * Q k ≤ Global.scal (S'.metric u) z →
          |Global.lap (S'.metric u) (Global.scal (S'.metric u)) z +
            2 * Global.ricNormSq (S'.metric u) z| ≤ C * Global.scal (S'.metric u) z ^ 2) u w)
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hnew : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ T, 0 ≤ T → IsBoundedBack H x Q φ T → ∀ A K : ℝ,
      ∀ᶠ k in atTop,
        ∀ w ∈ Riemannian.ball ((S (φ k)).metric (S (φ k)).finish) (x (φ k)) (A / √(Q (φ k))),
        ∀ u ∈ Ioc ((S (φ k)).finish - (T + η₀) / Q (φ k)) ((S (φ k)).finish - T / Q (φ k)),
          (H (φ k)).ScalLEBack u (fun _ => K * Q (φ k)) w → ¬ (H (φ k)).IsNewAt u w)
    (B : ℝ) :
    ∃ η > 0, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ T, 0 ≤ T → IsBoundedBack H x Q φ T →
      (∀ A : ℝ, ∀ᶠ k in atTop,
        ∀ w ∈ Riemannian.ball ((S (φ k)).metric (S (φ k)).finish) (x (φ k)) (A / √(Q (φ k))),
          (H (φ k)).scalBack ((S (φ k)).finish - T / Q (φ k)) w ≤ B * Q (φ k)) →
      IsBoundedBack H x Q φ (T + η) := by
  set B' := max (max B Q₀) 1
  have hB1 : 1 ≤ B' := le_max_right _ _
  set η := min η₀ (4 * (C + 1) * B')⁻¹
  have hη : 0 < η := lt_min hη₀ (inv_pos.2 (by positivity))
  refine ⟨η, hη, fun φ hφ T hT hbdd hval => ?_⟩
  have hnew := hnew φ hφ T hT hbdd
  obtain ⟨B₀, hB₀⟩ := hbdd
  refine ⟨max B₀ (2 * B'), fun A => ?_⟩
  filter_upwards [hB₀ A, hval A,
    hφ.tendsto_atTop.eventually (hfin.eventually_ge_atTop (T + η)),
    hφ.tendsto_atTop.eventually (hrate A (max B₀ (2 * B')) (T + η)),
    hnew A (max B₀ (2 * B'))]
    with k hb hv hf hr hn w hw
  have hq := hQ (φ k)
  have hsb : (S (φ k)).finish - (T + η) / Q (φ k) ≤ (S (φ k)).finish - T / Q (φ k) :=
    sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hq.le) _
  have hbf : (S (φ k)).finish - T / Q (φ k) ≤ (S (φ k)).finish :=
    sub_le_self _ (div_nonneg hT hq.le)
  refine (hH (φ k)).scalLEBack_extend (C := C) (Q := B' * Q (φ k))
    (b := (S (φ k)).finish - T / Q (φ k)) hC (by positivity)
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le)
    ?_ hsb ?_ hbf ?_ ?_ (fun u hu hg => ?_) fun u hu hg => ?_
  · rw [sub_nonneg, div_le_iff₀ hq, mul_comm]
    exact hf
  · have : C * (B' * Q (φ k)) * ((T + η) / Q (φ k) - T / Q (φ k)) = C * B' * η := by
      field_simp
      ring
    rw [sub_sub_sub_cancel_left, this]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
    rw [show C * B' * (4 * (C + 1) * B')⁻¹ = C / (4 * (C + 1)) from by field_simp,
      div_le_iff₀ (by linarith)]
    linarith
  · exact (hb w hw).mono fun _ _ => mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le
  · exact (hv w hw).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hq.le)
  · refine History.valueBack_mono (fun S' t z h hlt hR => h hlt (le_trans ?_ hR))
      (hr w hw u ⟨hu.1, hu.2.trans_le hbf⟩ hg)
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hq.le
  · refine hn w hw u ⟨lt_of_le_of_lt ?_ hu.1, hu.2⟩ hg
    exact sub_le_sub_left
      (div_le_div_of_nonneg_right (by linarith [min_le_left η₀ (4 * (C + 1) * B')⁻¹]) hq.le) _

/-- **The step of the backward induction.** At bounded distance from the base points, while `R`
along a trajectory is at most a multiple of `Q`, let `|∂R/∂t| ≤ C R²` hold along it where
`R ≥ Q₀ Q` and let no surgery have made it. Then a bound back to `T / Q` with `R ≤ B Q` there
extends by a time that depends on `B` alone. -/
theorem exists_isBoundedBack_extend (hH : ∀ k, (H k).IsBubblingOff (P k)) (hQ : ∀ k, 0 < Q k)
    (hfin : Tendsto (fun k => Q k * (S k).finish) atTop atTop) (hC : 0 ≤ C)
    (hrate : ∀ A K T : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k)
      (A / √(Q k)), ∀ u ∈ Ioo ((S k).finish - T / Q k) (S k).finish,
        (H k).ScalLEBack u (fun _ => K * Q k) w →
        (H k).valueBack (fun S' u z => S'.start < u → Q₀ * Q k ≤ Global.scal (S'.metric u) z →
          |Global.lap (S'.metric u) (Global.scal (S'.metric u)) z +
            2 * Global.ricNormSq (S'.metric u) z| ≤ C * Global.scal (S'.metric u) z ^ 2) u w)
    (hnew : ∀ A K T : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k)
      (A / √(Q k)), ∀ u ∈ Ioc ((S k).finish - T / Q k) (S k).finish,
        (H k).ScalLEBack u (fun _ => K * Q k) w → ¬ (H k).IsNewAt u w)
    (B : ℝ) :
    ∃ η > 0, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ T, 0 ≤ T → IsBoundedBack H x Q φ T →
      (∀ A : ℝ, ∀ᶠ k in atTop,
        ∀ w ∈ Riemannian.ball ((S (φ k)).metric (S (φ k)).finish) (x (φ k)) (A / √(Q (φ k))),
          (H (φ k)).scalBack ((S (φ k)).finish - T / Q (φ k)) w ≤ B * Q (φ k)) →
      IsBoundedBack H x Q φ (T + η) :=
  exists_isBoundedBack_extend_of_window hH hQ hfin hC hrate one_pos
    (fun _ hφ T hT _ A K => (hφ.tendsto_atTop.eventually (hnew A K (T + 1))).mono fun _ hk w hw u
      hu => hk w hw u ⟨hu.1, hu.2.trans (sub_le_self _ (div_nonneg hT (hQ _).le))⟩) B

/-- **A short time back from the present.** Where new points are excluded for a time `η₀ / Q`, a
bound `K Q` on `R` at the last time at one point at bounded distance holds, doubled, for a time
`η / Q` back, where `η` depends on `K` and `η₀` alone. -/
theorem exists_scalLEBack_extend_finish (hH : ∀ k, (H k).IsBubblingOff (P k)) (hQ : ∀ k, 0 < Q k)
    (hfin : Tendsto (fun k => Q k * (S k).finish) atTop atTop) (hC : 0 ≤ C)
    (hrate : ∀ A K T : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k)
      (A / √(Q k)), ∀ u ∈ Ioo ((S k).finish - T / Q k) (S k).finish,
        (H k).ScalLEBack u (fun _ => K * Q k) w →
        (H k).valueBack (fun S' u z => S'.start < u → Q₀ * Q k ≤ Global.scal (S'.metric u) z →
          |Global.lap (S'.metric u) (Global.scal (S'.metric u)) z +
            2 * Global.ricNormSq (S'.metric u) z| ≤ C * Global.scal (S'.metric u) z ^ 2) u w)
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hnew : ∀ A K : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k)
      (A / √(Q k)), ∀ u ∈ Ioc ((S k).finish - η₀ / Q k) (S k).finish,
        (H k).ScalLEBack u (fun _ => K * Q k) w → ¬ (H k).IsNewAt u w)
    (K : ℝ) :
    ∃ η > 0, ∃ K' ≥ K, ∀ A : ℝ, ∀ᶠ k in atTop,
      ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k) (A / √(Q k)),
        Global.scal ((S k).metric (S k).finish) w ≤ K * Q k →
        (H k).ScalLEBack ((S k).finish - η / Q k) (fun _ => K' * Q k) w := by
  set B' := max (max K Q₀) 1
  have hB1 : 1 ≤ B' := le_max_right _ _
  have hKB : K ≤ B' := (le_max_left _ _).trans (le_max_left _ _)
  set η := min η₀ (4 * (C + 1) * B')⁻¹
  have hη : 0 < η := lt_min hη₀ (inv_pos.2 (by positivity))
  refine ⟨η, hη, 2 * B', by linarith, fun A => ?_⟩
  filter_upwards [hfin.eventually_ge_atTop η, hrate A (2 * B') η, hnew A (2 * B')]
    with k hf hr hn w hw hR
  have hq := hQ k
  have hR' : Global.scal ((S k).metric (S k).finish) w ≤ B' * Q k :=
    hR.trans (mul_le_mul_of_nonneg_right hKB hq.le)
  refine (hH k).scalLEBack_extend (C := C) (Q := B' * Q k) (b := (S k).finish) hC (by positivity)
    (by rw [mul_assoc]) ?_ (sub_le_self _ (div_nonneg hη.le hq.le)) ?_ le_rfl
    (History.scalLEBack_finish_of_le (hR'.trans ?_)) ?_ (fun u hu hg => ?_) fun u hu hg => ?_
  · rw [sub_nonneg, div_le_iff₀ hq, mul_comm]
    exact hf
  · have : C * (B' * Q k) * (η / Q k) = C * B' * η := by field_simp
    rw [sub_sub_cancel, this]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
    rw [show C * B' * (4 * (C + 1) * B')⁻¹ = C / (4 * (C + 1)) from by field_simp,
      div_le_iff₀ (by linarith)]
    linarith
  · exact mul_le_mul_of_nonneg_right (by linarith) hq.le
  · rwa [History.scalBack_of_start_le (S k).start_lt_finish.le]
  · refine History.valueBack_mono (fun S' t z h hlt hRz => h hlt (le_trans ?_ hRz)) (hr w hw u hu hg)
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hq.le
  · refine hn w hw u ⟨lt_of_le_of_lt ?_ hu.1, hu.2⟩ hg
    exact sub_le_sub_left (div_le_div_of_nonneg_right (min_le_left _ _) hq.le) _

end Sequence

/-- In a blow-up sequence the scalar curvature changes at a rate at most `C R²` along bounded
trajectories at bounded distance, where it is at least four times the scale. -/
theorem BlowUpSequence.eventually_rate {ε C κ : ℝ} (Q : BlowUpSequence.{u} ε C κ) (A K T : ℝ) :
    ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball ((Q.S k).metric (Q.S k).finish) (Q.x k)
      (A / √(Q.scale k)), ∀ u ∈ Ioo ((Q.S k).finish - T / Q.scale k) (Q.S k).finish,
        (Q.H k).ScalLEBack u (fun _ => K * Q.scale k) w →
        (Q.H k).valueBack (fun S' u z => S'.start < u →
          4 * Q.scale k ≤ Global.scal (S'.metric u) z →
          |Global.lap (S'.metric u) (Global.scal (S'.metric u)) z +
            2 * Global.ricNormSq (S'.metric u) z| ≤ C * Global.scal (S'.metric u) z ^ 2) u w := by
  set A' := max (max A T) 1
  have hA' : 0 < A' := lt_max_of_lt_right one_pos
  filter_upwards [Q.canonical A' hA' (max K 1) (lt_max_of_lt_right one_pos),
    Q.scal_mul_finish_tendsto.eventually_gt_atTop 0] with k hk hpos w hw u hu hg
  have hq : 0 < Q.scale k := pos_of_mul_pos_left hpos
    ((Q.bubbling k).isValid.start_nonneg.trans (Q.S k).start_lt_finish.le)
  have hball : A / √(Q.scale k) ≤ A' / √(Q.scale k) := div_le_div_of_nonneg_right
    ((le_max_left _ _).trans (le_max_left _ _)) (Real.sqrt_nonneg _)
  have hu' : (Q.S k).finish - A' / Q.scale k ≤ u := le_trans (sub_le_sub_left
    (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hq.le) _) hu.1.le
  have hg' : (Q.H k).ScalLEBack u (fun _ => max K 1 * Q.scale k) w :=
    hg.mono fun _ _ => mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le
  refine History.valueBack_mono (fun S' t z h hlt hR => ?_)
    ((hk w (ball_subset_ball hball hw) u hu' hu.2.le hg').valueBack (Q.bubbling k) hg'.isUnscathed
      ⟨le_rfl, hu.2.le⟩)
  exact (h hlt z (mem_ball_self _ _ (div_pos hA' (Real.sqrt_pos.2 hq))) hR).2.2

end Riemannian.Surgery
