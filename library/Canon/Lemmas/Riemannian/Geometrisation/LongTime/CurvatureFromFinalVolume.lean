/-
A bound on the curvature from the volume of the final ball along the trajectory of a point.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BallBackVolume
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BallPersistence
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.CurvatureFromVolume
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.NoBlowUp
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.Continuity
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.Spatial
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickBallBound

/-!
# Curvature from the final volume

Let a point be unscathed back to a time `a`, let the balls of radius `r` about its trajectory have
sectional curvature at least `-r⁻²` and consist of old points at the surgeries, and let the final
ball have volume at least `w r³`.  Over a time interval of length at most `τ r²` these balls keep
volume at least `w' r³`, and the curvature is at most `K / r² + K / (t - a)` in those of radius
`r / 16`; `τ`, `K` and `w'` depend on `w` alone.

The final ball persists as long as the curvature near it is bounded like that, and while it
persists volume decreases backwards at most exponentially, which with the comparison of Bishop and
Gromov gives the volumes of small balls that such a bound needs.

* `Riemannian.Surgery.exists_scal_le_of_final_volume_ge`: the bounds and the persistence.

Route: persistence of balls backwards, and curvature from volume at a quarter of the radius.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set MeasureTheory
open Geometrisation (CurvatureMemOn)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- **Curvature from the final volume.** For the volume ratio `w` there are `τ`, `K` and `w'`: if
over an interval of length at most `τ r²` up to the end of a history the balls of radius `r` about
the trajectory of a point have sectional curvature at least `-r⁻²` and consist of old points at the
surgeries, and the final one has volume at least `w r³`, then they all have volume at least
`w' r³`, `R ≤ K / r² + K / (t - a)` on those of radius `r / 16`, and the final ball of radius
`r / 64` stays in those of radius `r / 32`. -/
theorem exists_scal_le_of_final_volume_ge {w : ℝ} (hw : 0 < w) :
    ∃ τ K w' : ℝ, 0 < τ ∧ 0 < K ∧ 0 < w' ∧ ∀ (P : SurgeryParams) {S : Stage.{u}} {H : History S},
      H.IsBubblingOff P → ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier]
      {good : ∀ B : Stage.{u}, B.space.carrier → Prop} {a r : ℝ} {x : S.space.carrier},
      0 < r → a < S.finish → S.finish - a ≤ τ * r ^ 2 →
      (∀ {A B : Stage.{u}} {old : OpenPartialHomeomorph B.space.carrier A.space.carrier},
        IsSurgery P A B old → ∀ z, good B z →
          Riemannian.ball (B.metric B.start) z r ⊆ old.source) →
      H.IsUnscathed a x →
      H.ForallBack (BallCond a r good
        fun B u z => CurvatureMemOn (B.metric u) {z} (Ici (-(r ^ 2)⁻¹))) a x →
      ENNReal.ofReal (w * r ^ 3) ≤ Riemannian.volumeMeasure (S.metric S.finish)
        (Riemannian.ball (S.metric S.finish) x r) →
      ∀ t ∈ Ioc a S.finish,
        H.valueBack (fun B u z => ∀ [MeasurableSpace B.space.carrier]
          [BorelSpace B.space.carrier], ENNReal.ofReal (w' * r ^ 3) ≤
            Riemannian.volumeMeasure (B.metric u) (Riemannian.ball (B.metric u) z r)) t x ∧
        H.valueBack (fun B u z => ∀ y ∈ Riemannian.ball (B.metric u) z (r / 16),
          Global.scal (B.metric u) y ≤ K / r ^ 2 + K / (t - a)) t x ∧
        H.scalBack t x ≤ K / r ^ 2 + K / (t - a) ∧
        Riemannian.ball (S.metric S.finish) x (r / 64) ⊆ H.ballBack t x (r / 32) := by
  set D : ℝ := (6 * Real.exp 2 * 128) ^ 3
  set m : ℝ := Real.exp (-6) * (w / D)
  set v : ℝ := m * (64 / 3) ^ 3 / (6 * Real.exp (2 * (11 / 3) ^ 2) * (11 / 3)) ^ 3
  have hv : 0 < v := by positivity
  obtain ⟨A, hA, hnone⟩ := exists_not_isBlowUpPoint.{u} hv
  obtain ⟨L, hL, hcore⟩ := exists_scal_le_of_volume_ge.{u} v hA
  obtain ⟨τ₀, hτ₀, hpersist⟩ := LongTime.exists_ball_subset_of_le_add_div (C := 4) (L := L)
    (ρ := 1 / 8) (16 * L) (by norm_num) hL.le (by norm_num)
  refine ⟨min τ₀ 1, 16 * L, m, lt_min hτ₀ one_pos, by positivity, by positivity,
    fun P {S H} hH _ _ {good a r x} hr hab hτ hsrc hu hctrl hfinal => ?_⟩
  set b := S.finish
  set p : ∀ B : Stage.{u}, ℝ → B.space.carrier → Prop :=
    fun B u z => CurvatureMemOn (B.metric u) {z} (Ici (-(r ^ 2)⁻¹))
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hb2 : S.start ≤ b := S.start_lt_finish.le
  have hbK : ∀ z ∈ Riemannian.ball (S.metric b) x r, p S b z := by
    have h := (hctrl.valueBack hH hu (⟨hab.le, le_rfl⟩ : b ∈ Icc a b))
    rw [History.valueBack_of_start_le _ hb2] at h
    exact h.1
  set O := Riemannian.ball (S.metric b) x (r / 64)
  -- small balls of the final ball, and a compact set in it
  have hKb := isCompact_setOf_riemannianEDist_le (S.metric b) (IsComplete.of_compactSpace _) x
    (r / 128)
  set Kb := {z | letI : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
    ⟨(S.metric b).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 3) x z ≤ ENNReal.ofReal (r / 128)}
  have hKbO : Kb ⊆ O := fun z hz =>
    lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  have hKbvol : ENNReal.ofReal (w / D * r ^ 3) ≤ Riemannian.volumeMeasure (S.metric b) Kb := by
    refine le_trans ?_ (measure_mono (fun z hz => le_of_lt
      (show _ < ENNReal.ofReal (r / 128) from hz) : Riemannian.ball (S.metric b) x (r / 128) ⊆ Kb))
    refine le_trans (le_of_eq ?_) (ofReal_mul_pow_le_volume_ball (a := 1) (R := r) (c := r / 128) hr
      (by positivity) (by linarith) (one_mul r).ge (fun z hz => hbK z hz z rfl) subset_rfl hfinal)
    congr 1
    simp only [D]
    field_simp
  have hstage : ∀ t ∈ Icc a b, ∃ (S' : Stage.{u}) (H' : History S') (x' : S'.space.carrier),
      t ∈ Icc S'.start S'.finish ∧
      (∀ z ∈ Riemannian.ball (S'.metric t) x' r, p S' t z) ∧
      ∀ (f : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop), ∀ u ≤ t,
        H.valueBack f u x ↔ H'.valueBack f u x' := fun t ht => by
    obtain ⟨S', H', x', h1, h2, h3, h4, h5⟩ := History.exists_stage hH hu hctrl ht
    have h := h4.valueBack h1 h3 (⟨ht.1, h2.2⟩ : t ∈ Icc a S'.finish)
    rw [History.valueBack_of_start_le _ h2.1] at h
    exact ⟨S', H', x', h2, h.1, h5⟩
  have htime : ∀ t, a < t → t ≤ b → Real.exp (-6) ≤
      Real.exp (-(3 * (2 * (r ^ 2)⁻¹) * (b - t))) := fun t hat htb => by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h1 : b - t ≤ r ^ 2 := by nlinarith [min_le_right τ₀ 1]
    rw [show 3 * (2 * (r ^ 2)⁻¹) * (b - t) = 6 * ((r ^ 2)⁻¹ * (b - t)) by ring]
    nlinarith [(inv_mul_le_iff₀ hr2).2 (h1.trans_eq (mul_one _).symm)]
  -- while the final ball persists, the volume of small balls is bounded below
  have hback : ∀ s, a ≤ s → (∀ u ∈ Ioc s b, O ⊆ H.ballBack u x (3 * r / 64)) → ∀ t ∈ Ioc s b,
      H.valueBack (fun B u z => ∀ [MeasurableSpace B.space.carrier] [BorelSpace B.space.carrier],
        ENNReal.ofReal (m * r ^ 3) ≤
          Riemannian.volumeMeasure (B.metric u) (Riemannian.ball (B.metric u) z (3 * r / 64)))
        t x := by
    intro s has hgood t ht
    refine History.le_volume_valueBack hH hsrc (k := 2 * (r ^ 2)⁻¹)
      (fun B u z hz w' => neg_mul_le_ricciTensor_of_curvatureMemOn hz w') hu hctrl
      (has.trans ht.1.le) ht.2 hb2 le_rfl (isOpen_ball _ x _)
      (fun u hu => (hgood u ⟨ht.1.trans_le hu.1, hu.2⟩).trans
        (History.ballBack_mono (by linarith) x)) hKb hKbO (hKbO.trans (hgood t ht)) ?_
    refine le_trans ?_ (mul_le_mul' le_rfl hKbvol)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [m]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (htime t (has.trans_lt ht.1) ht.2) (by positivity)
  -- curvature from volume at a quarter of the radius
  have hbound : ∀ s, a ≤ s → (∀ u ∈ Ioc s b, O ⊆ H.ballBack u x (3 * r / 64)) →
      ∀ t ∈ Ioc s b, H.valueBack (fun B u z => ∀ y ∈ Riemannian.ball (B.metric u) z (r / 16),
        Global.scal (B.metric u) y ≤ 16 * L / r ^ 2 + L / (t - s)) t x := by
    intro s has hgood t ht
    have hle : (r ^ 2)⁻¹ ≤ ((r / 4) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have hs' : H.ForallBack (BallCond s (r / 4) good
        fun B u z => CurvatureMemOn (B.metric u) {z} (Ici (-((r / 4) ^ 2)⁻¹))) s x :=
      (hctrl.mono_time has).imp fun B u z hz => ⟨fun y hy y' hy' e he hye i j hij =>
        Ici_subset_Ici.2 (neg_le_neg hle) (hz.1 y (ball_subset_ball (by linarith) hy) y' hy' e he
          hye i j hij), fun h => hz.2 (has.trans_lt h)⟩
    have h := hcore P (hnone P) hH (good := good) (a := s) (r := r / 4) (x := x) (by positivity)
      (fun hS z hz => (ball_subset_ball (by linarith)).trans (hsrc hS z hz)) (hu.mono has) hs'
      (fun t ht => by
        obtain ⟨S', H', x', h2, hK, h5⟩ := hstage t ⟨has.trans ht.1.le, ht.2⟩
        have hb := (h5 _ t le_rfl).1 (hback s has hgood t ht)
        rw [History.valueBack_of_start_le _ h2.1] at hb
        rw [h5 _ t le_rfl, History.valueBack_of_start_le _ h2.1,
          show r / 4 / 2 = r / 8 by ring, show r / 4 / 4 = r / 16 by ring]
        intro y hy _ _ c hc
        have hsub : Riemannian.ball (S'.metric t) x' (3 * r / 64) ⊆
            Riemannian.ball (S'.metric t) y (11 * r / 64) :=
          (ball_subset_ball_add _ ((mem_ball_comm _).1 hy) (by positivity) (by positivity)).trans
            (ball_subset_ball (by linarith))
        have hc0 := hc.1
        refine le_trans (le_of_eq ?_) (ofReal_mul_pow_le_volume_ball (a := 11 / 3)
          (r := 3 * r / 64) (R := 11 * r / 64) (w := m * (64 / 3) ^ 3) (by positivity) hc0
          (hc.2.trans (by linarith)) (le_of_eq (by ring)) (fun z hz e he hze i j hij => ?_) hsub
          (le_of_eq_of_le (by congr 1; ring) hb))
        · congr 1
        · refine Ici_subset_Ici.2 (neg_le_neg (inv_anti₀ (pow_pos (by linarith) 2)
            (pow_le_pow_left₀ (by linarith) (show 3 * r / 64 ≤ r by linarith) 2))) ?_
          exact hK z ((ball_subset_ball_add _ hy (by positivity) (by positivity)).trans
            (ball_subset_ball (by linarith)) hz) z rfl e he hze i j hij)
      t ht
    rwa [show r / 4 / 4 = r / 16 by ring,
      show L / (r / 4) ^ 2 = 16 * L / r ^ 2 by field_simp; ring] at h
  -- the final ball persists
  have hbackt : ∀ u : ℝ, u / r ^ 2 * r ^ 2 = u := fun u => div_mul_cancel₀ u hr2.ne'
  set N : ℝ → ℝ → Set S.space.carrier := fun u c => H.ballBack (u * r ^ 2) x (c * r)
  set Bd : ℝ → ℝ → ℝ → Prop := fun u c K => H.valueBack (fun B v z =>
    ∀ y ∈ Riemannian.ball (B.metric v) z (c * r), Global.scal (B.metric v) y ≤ K / r ^ 2)
      (u * r ^ 2) x
  have hNb : N (b / r ^ 2) (1 / 8 / 8) = O := by
    simp only [N, hbackt]
    rw [History.ballBack_of_start_le hb2, show 1 / 8 / 8 * r = r / 64 by ring]
  -- bounds in scaled units
  have hBd : ∀ {u : ℝ}, u * r ^ 2 ∈ Icc a b → ∀ {c c' K K' : ℝ}, c' * r ≤ c → K ≤ K' / r ^ 2 →
      H.valueBack (fun B v z => ∀ y ∈ Riemannian.ball (B.metric v) z c,
        Global.scal (B.metric v) y ≤ K) (u * r ^ 2) x → Bd u c' K' := by
    intro u hu c c' K K' hc hK h
    obtain ⟨S', H', x', h2, -, h5⟩ := hstage _ hu
    have h' := (h5 _ _ le_rfl).1 h
    rw [History.valueBack_of_start_le _ h2.1] at h'
    refine (h5 _ _ le_rfl).2 ?_
    rw [History.valueBack_of_start_le _ h2.1]
    exact fun y hy => (h' y (ball_subset_ball hc hy)).trans hK
  have hkeep := hpersist N Bd (a := a / r ^ 2) (b := b / r ^ 2)
    (by rw [← sub_div, div_le_iff₀ hr2]
        exact hτ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr2.le))
    (fun t d d' hd => History.ballBack_mono (mul_le_mul_of_nonneg_right hd hr.le) x)
    (fun t d K K' h hK => ?_)
    (fun s t ρ' K r₀ y d has hst htb hρ hK hr₀ hR hy hd => ?_)
    ⟨r ^ 2 * P.Θ, fun t ht => ?_⟩
    (fun s has hgood u hu => ?_)
  · intro t ht
    have hkeep' : ∀ u ∈ Ioc a b, O ⊆ H.ballBack u x (r / 32) := fun u hu => by
      have := hkeep (u / r ^ 2)
        ⟨(div_lt_div_iff_of_pos_right hr2).2 hu.1, (div_le_div_iff_of_pos_right hr2).2 hu.2⟩
      rw [hNb] at this
      simp only [N, hbackt] at this
      rwa [show 1 / 8 / 4 * r = r / 32 by ring] at this
    have hgood : ∀ u ∈ Ioc a b, O ⊆ H.ballBack u x (3 * r / 64) := fun u hu =>
      (hkeep' u hu).trans (History.ballBack_mono (by linarith) x)
    obtain ⟨S', H', x', h2, -, h5⟩ := hstage t ⟨ht.1.le, ht.2⟩
    have hb := (h5 _ t le_rfl).1 (hback a le_rfl hgood t ht)
    have hR := (h5 _ t le_rfl).1 (hbound a le_rfl hgood t ht)
    rw [History.valueBack_of_start_le _ h2.1] at hb hR
    have hta : 0 < t - a := sub_pos.2 ht.1
    have hle : 16 * L / r ^ 2 + L / (t - a) ≤ 16 * L / r ^ 2 + 16 * L / (t - a) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hta.le)
    refine ⟨(h5 _ t le_rfl).2 ?_, (h5 _ t le_rfl).2 ?_, ?_, hkeep' t ht⟩
    · rw [History.valueBack_of_start_le _ h2.1]
      intro _ _
      exact hb.trans (measure_mono (ball_subset_ball (by linarith)))
    · rw [History.valueBack_of_start_le _ h2.1]
      exact fun y hy => (hR y hy).trans hle
    · have h : H.valueBack (fun B u z => Global.scal (B.metric u) z ≤
          16 * L / r ^ 2 + 16 * L / (t - a)) t x := (h5 _ t le_rfl).2 (by
        rw [History.valueBack_of_start_le _ h2.1]
        exact (hR x' (mem_ball_self _ x' (by positivity))).trans hle)
      rwa [History.valueBack_comp (fun e => e ≤ 16 * L / r ^ 2 + 16 * L / (t - a))] at h
  · -- larger bounds are weaker
    unfold Bd at h ⊢
    have hmono : ∀ (B : Stage.{u}) (v : ℝ) (z : B.space.carrier),
        (∀ y ∈ Riemannian.ball (B.metric v) z (d * r), Global.scal (B.metric v) y ≤ K / r ^ 2) →
          ∀ y ∈ Riemannian.ball (B.metric v) z (d * r), Global.scal (B.metric v) y ≤ K' / r ^ 2 :=
      fun B v z h y hy => (h y hy).trans (div_le_div_of_nonneg_right hK hr2.le)
    exact History.valueBack_mono hmono h
  · -- distances grow at the rate of the scaled curvature
    have hsI : a ≤ s * r ^ 2 := ((div_lt_iff₀ hr2).1 has).le
    have hinc : 4 * (K / r ^ 2 * (r * r₀) + (r * r₀)⁻¹) * (t * r ^ 2 - s * r ^ 2) =
        4 * (K * r₀ + r₀⁻¹) * (t - s) * r := by field_simp
    have hgrow := History.ballBack_grow hH hsrc hu hctrl (Λ := (r ^ 2)⁻¹) (by positivity)
      (fun B u z hz w' => ricciTensor_le_of_curvatureMemOn hz w') (ρ := ρ' * r) (K := K / r ^ 2)
      (r₀ := r * r₀) (d := d * r) hsI (mul_le_mul_of_nonneg_right hst hr2.le)
      ((le_div_iff₀ hr2).1 htb) (by nlinarith)
      (by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hK hr2.le)
      (mul_pos hr hr₀) (fun v hv => ?_) (by rw [hinc]; nlinarith) hy
    · rw [hinc, ← add_mul] at hgrow
      exact hgrow
    · have h1 := hR (v / r ^ 2) ⟨(le_div_iff₀ hr2).2 hv.1, (div_le_iff₀ hr2).2 hv.2⟩
      simp only [Bd, hbackt] at h1
      exact h1
  · -- the curvature is bounded
    have ht' : t * r ^ 2 ∈ Icc a b := ⟨((div_lt_iff₀ hr2).1 ht.1).le, (le_div_iff₀ hr2).1 ht.2⟩
    obtain ⟨S', H', x', h1, h2, -, -, h5⟩ := History.exists_stage hH hu hctrl ht'
    refine (h5 _ _ le_rfl).2 ?_
    rw [History.valueBack_of_start_le _ h2.1]
    intro y _
    rw [mul_div_cancel_left₀ _ hr2.ne']
    exact h1.isValid.scal_le _ h2 y
  · -- the hypothesis of persistence
    have has' : a ≤ s * r ^ 2 := (div_le_iff₀ hr2).1 has
    have hu' : u * r ^ 2 ∈ Ioc (s * r ^ 2) b :=
      ⟨mul_lt_mul_of_pos_right hu.1 hr2, (le_div_iff₀ hr2).1 hu.2⟩
    refine hBd ⟨has'.trans hu'.1.le, hu'.2⟩ (le_of_eq (by ring)) (le_of_eq ?_)
      (hbound (s * r ^ 2) has' (fun v hv => ?_) (u * r ^ 2) hu')
    · have h1 : 0 < u - s := sub_pos.2 hu.1
      rw [← sub_mul]
      field_simp
    · have := hgood (v / r ^ 2)
        ⟨(lt_div_iff₀ hr2).2 hv.1, (div_le_div_iff_of_pos_right hr2).2 hv.2⟩
      rw [hNb] at this
      simp only [N, hbackt] at this
      rwa [show 3 * (1 / 8) / 8 * r = 3 * r / 64 by ring] at this

end Riemannian.Surgery
