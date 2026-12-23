/-
Curvature at bounded distance along sequences of histories.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BallBack
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BoundedDistanceHistory
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.GlobalBound
import Canon.Lemmas.Riemannian.PathAppend
import Canon.Lemmas.Riemannian.Surgery.Existence.NewPoints

/-!
# Curvature at bounded distance along sequences of histories

In the last stage of a history let `R y ≤ Q`, let larger curvature near `y` have canonical
neighbourhoods, also near the trajectory of `y` while `R` along it is bounded on the scale `Q`, and
let no point of a connected region about `y` of bounded curvature be new shortly before. Then `R`
at bounded distance is at most a multiple of `Q`. So it is along sequences of histories.

* `Riemannian.Surgery.History.exists_scal_le_at_bounded_distance_of_no_new_points`: the bound in a
  history.
* `Riemannian.Surgery.exists_eventually_scal_le_of_no_new_points`: along sequences of histories.

Route: bounded curvature at bounded distance along a history; a path to a neck centre and on into
the neck has curvature comparable to the centre's, so is controlled backwards as a whole.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 4

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- **Curvature at bounded distance where no points are new.** Let `R y ≤ Q` now with `Q t` large.
Let the points with `R ≥ Q` within `D / √Q` of `y` have canonical neighbourhoods, and so within
that distance of the trajectory of `y`, while `R ≤ D Q` along it, for the time `D / Q` back. Let
no point of a connected set in that ball about `y` with `R ≤ D Q` on it be new in the time `η / Q`
back with `R ≤ D Q` along it since. Then `R ≤ K Q` on the ball of radius `A / √Q`, for `K` and `D`
that depend on `ε`, `C`, `A` and `η` only. -/
theorem History.exists_scal_le_at_bounded_distance_of_no_new_points :
    ∃ ε₀ > 0, ∀ ε C A η : ℝ, 0 < ε → ε ≤ ε₀ → 1 ≤ C → 0 < η →
      ∃ K ≥ (1 : ℝ), ∃ D > (0 : ℝ), ∃ Φ,
      ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S}, H.IsBubblingOff P →
      ∀ {y : S.space.carrier} {Q : ℝ}, 0 < Q → Global.scal (S.metric S.finish) y ≤ Q →
      Φ ≤ Q * S.finish →
      (∀ z ∈ ball (S.metric S.finish) y (D / √Q), Q ≤ Global.scal (S.metric S.finish) z →
        IsCanonicalAt (S.metric S.finish) ε C z) →
      (∀ u ∈ Ico (S.finish - D / Q) S.finish, H.ScalLEBack u (fun _ => D * Q) y →
        H.ForallBack (fun S' t y' => S'.start < t → ∀ z ∈ ball (S'.metric t) y' (D / √Q),
          Q ≤ Global.scal (S'.metric t) z → IsCanonicalAt (S'.metric t) ε C z) u y) →
      (∀ U : Set S.space.carrier, IsPreconnected U → y ∈ U →
        U ⊆ ball (S.metric S.finish) y (D / √Q) →
        (∀ v ∈ U, Global.scal (S.metric S.finish) v ≤ D * Q) →
        ∀ w ∈ U, ∀ u ∈ Ioc (S.finish - η / Q) S.finish,
          H.ScalLEBack u (fun _ => D * Q) w → ¬ H.IsNewAt u w) →
      ∀ w ∈ ball (S.metric S.finish) y (A / √Q), Global.scal (S.metric S.finish) w ≤ K * Q := by
  obtain ⟨ε₁, hε₁, hbound⟩ := History.exists_scal_le_at_bounded_distance.{u}
  obtain ⟨ε₂, hε₂, hnear⟩ := exists_scal_le_two_mul_of_neckCentre.{u}
  refine ⟨min ε₁ (ε₂ / 2), lt_min hε₁ (half_pos hε₂), fun ε C A η hε hεε hC hη => ?_⟩
  set c₀ := C + (216 + 36 * Real.exp 4)
  have hc₀ : 2 ≤ c₀ := by simp only [c₀]; linarith [Real.exp_pos 4]
  obtain ⟨K, hK, Φ, hbound⟩ := hbound ε C A hε (hεε.trans (min_le_left _ _)) hC
    (fun Λ => min (1 / (4 * c₀ * max Λ 1)) η) fun Λ => lt_min (by positivity) hη
  have hK0 : 0 < K := one_pos.trans_le hK
  set L₀ := |A| + 4
  set D := max (2 * L₀) (8 * K)
  have hD : 0 < D := lt_max_of_lt_right (by linarith)
  refine ⟨K, hK, D, hD, max Φ 2,
    fun {P S H} h {y Q} hQ hy hΦ hcan₀ hcan hold w hw => ?_⟩
  set g₀ := S.metric S.finish
  have hfin : 0 ≤ S.finish := h.isValid.start_nonneg.trans S.start_lt_finish.le
  have hsQ : 0 < √Q := Real.sqrt_pos.2 hQ
  have hA1 : (A + 1) / √Q ≤ D / √Q := div_le_div_of_nonneg_right
    (le_trans (by simp only [L₀]; linarith [le_abs_self A, abs_nonneg A]) (le_max_left _ _)) hsQ.le
  refine hbound h hQ hy (((le_max_left _ _).trans hΦ).trans (by nlinarith))
    (fun z hz hQz _ => hcan₀ z (ball_subset_ball hA1 hz) hQz)
    (fun z _ hzn hQz Λ hΛ hΛK γ hγ hγ0 hγ1 hlen hγR q hq => ?_) w hw
  set R := Global.scal g₀ z
  have hR : 0 < R := hQ.trans_le hQz
  -- on along a path inside the neck
  have hεn : 2 * ε ≤ ε₂ := by linarith [hεε.trans (min_le_right _ _)]
  let _ : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
    ⟨g₀.toRiemannianMetric⟩
  obtain ⟨σ, hσ0, hσ1, hσ, hσlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hq
  have hσR : ∀ v ∈ Icc (0 : ℝ) 1, Global.scal g₀ (σ v) ≤ 2 * R := fun v hv => by
    refine (hnear g₀ hεn hzn ?_).2
    exact (Manifold.riemannianEDist_le_pathELength (hσ.mono (Icc_subset_Icc_right hv.2)) hσ0 rfl
      hv.1).trans_lt ((Manifold.pathELength_mono le_rfl hv.2).trans_lt hσlen)
  obtain ⟨χ, hχ, hχ0, hχ1, himage, hχlen⟩ :=
    Manifold.exists_contMDiffOn_append hγ hσ (hγ1.trans hσ0.symm)
  have hχR : ∀ v ∈ Icc (0 : ℝ) 1, Global.scal g₀ (χ v) ≤ 2 * Λ * R := fun v hv => by
    rcases himage (mem_image_of_mem χ hv) with ⟨v', hv', he⟩ | ⟨v', hv', he⟩ <;> rw [← he]
    · exact (hγR v' hv').trans (by nlinarith)
    · exact (hσR v' hv').trans (by nlinarith)
  have h3 : 3 / √R ≤ 3 / √Q :=
    div_le_div_of_nonneg_left (by norm_num) hsQ (Real.sqrt_le_sqrt hQz)
  have hχL : Manifold.pathELength (𝓡 3) χ 0 1 < ENNReal.ofReal (L₀ / √Q) := by
    refine hχlen.trans_lt ((ENNReal.add_lt_add hlen hσlen).trans_le ?_)
    rcases le_or_gt 0 ((A + 1) / √Q) with hpos | hneg
    · rw [← ENNReal.ofReal_add hpos (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((add_le_add le_rfl h3).trans ?_)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by simp only [L₀]; linarith [le_abs_self A]) hsQ.le
    · rw [ENNReal.ofReal_of_nonpos hneg.le, zero_add]
      exact ENNReal.ofReal_le_ofReal (h3.trans
        (div_le_div_of_nonneg_right (by simp only [L₀]; linarith [abs_nonneg A]) hsQ.le))
  -- the time back
  set τ := min (1 / (4 * c₀ * max Λ 1)) η
  have hτ0 : 0 < τ := lt_min (by positivity) hη
  have hΛτ : c₀ * (2 * Λ) * τ ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq ?_
    rw [max_eq_left hΛ]
    field_simp
    norm_num
  have hτη : τ / R ≤ η / Q := div_le_div₀ hη.le (min_le_right _ _) hQ hQz
  have hτ1 : τ ≤ 1 := by nlinarith [mul_le_mul hc₀ hΛ zero_le_one (by linarith : (0 : ℝ) ≤ c₀)]
  have hτR : τ / R ≤ 1 / Q := div_le_div₀ zero_le_one hτ1 hQ hQz
  have hτD : τ / R ≤ D / Q := hτR.trans
    (div_le_div_of_nonneg_right (by linarith [le_max_right (2 * L₀) (8 * K)]) hQ.le)
  have hs : 0 ≤ S.finish - τ / R := by
    rw [sub_nonneg]
    refine hτR.trans ((div_le_iff₀ hQ).2 ?_)
    linarith [(le_max_right Φ 2).trans hΦ]
  set Q' := 2 * Λ * R
  have hQ'Q : Q ≤ Q' := hQz.trans (le_mul_of_one_le_left hR.le (by linarith))
  have hQ'D : 3 * Q' ≤ D * Q := le_trans (by simp only [Q']; linarith)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le)
  refine History.ScalLEBack.mono (fun _ _ => ?_) (hχ1.trans hσ1 ▸ h.scalLEBack_of_path
    (zero_le_one.trans hC) (by linarith : 0 < Q') hs ?_ (sub_le_self _ (div_pos hτ0 hR).le) ?_ hχ
    hχL hχR (fun u hu hback => ?_) (fun v hv u hu hback => ?_) 1 (right_mem_Icc.2 zero_le_one))
  · simp only [Q']
    nlinarith
  · have h2 : 2 ≤ Q' * (1 + S.finish) := ((le_max_right Φ 2).trans hΦ).trans
      (by nlinarith)
    have : Q' * (τ / R) ≤ 1 := by
      rw [show Q' * (τ / R) = 2 * Λ * τ by simp only [Q']; field_simp]
      nlinarith
    nlinarith
  · rw [sub_sub_cancel, show c₀ * Q' * (τ / R) = c₀ * (2 * Λ) * τ by simp only [Q']; field_simp]
    exact hΛτ
  · rw [hχ0, hγ0] at hback ⊢
    refine History.valueBack_mono (fun S' t y' hy' hlt z hz hQ'z => ?_)
      ((hcan u ⟨(sub_le_sub_left hτD _).trans hu.1.le, hu.2⟩
        (hback.mono fun _ _ => hQ'D)).valueBack h hback.isUnscathed ⟨le_rfl, hu.2.le⟩)
    refine (hy' hlt z (ball_subset_ball ?_ hz) (hQ'Q.trans hQ'z)).2.2
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_left _ _) hsQ.le
  · have hL : L₀ ≤ D := le_trans (by linarith [abs_nonneg A]) (le_max_left _ _)
    refine hold (χ '' Icc 0 1) (isPreconnected_Icc.image χ hχ.continuousOn)
      ⟨0, left_mem_Icc.2 zero_le_one, hχ0.trans hγ0⟩ ?_ ?_ (χ v) (mem_image_of_mem χ hv) u
      ⟨(sub_le_sub_left hτη _).trans_lt hu.1, hu.2⟩
      (hback.mono fun _ _ => le_trans (by linarith) hQ'D)
    · rintro _ ⟨v, hv, rfl⟩
      refine ball_subset_ball (div_le_div_of_nonneg_right hL hsQ.le) ?_
      exact (Manifold.riemannianEDist_le_pathELength (hχ.mono (Icc_subset_Icc_right hv.2))
        (hχ0.trans hγ0) rfl hv.1).trans_lt ((Manifold.pathELength_mono le_rfl hv.2).trans_lt hχL)
    · rintro _ ⟨v, hv, rfl⟩
      exact (hχR v hv).trans (le_trans (by linarith) hQ'D)

/-- **Curvature at bounded distance along sequences of histories.** Let base points have `R` at
most a multiple of the scales `Q`, with `Q t → ∞`, canonical neighbourhoods where `R ≥ 4 Q` at
bounded distance now, and near their trajectories while `R` along those is bounded on that scale.
If in the end no point of a connected set about a base point, at bounded distance and with bounded
curvature, is new in a fixed time at that scale, then `R` at bounded distance is at most a multiple
of `Q`. -/
theorem exists_eventually_scal_le_of_no_new_points :
    ∃ ε₀ > 0, ∀ ε C : ℝ, 0 < ε → ε ≤ ε₀ → 1 ≤ C → ∀ {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}}
      {H : ∀ k, History (S k)} {x : ∀ k, (S k).space.carrier} {Q : ℕ → ℝ},
      (∀ k, (H k).IsBubblingOff (P k)) → (∀ k, 0 < Q k) →
      Tendsto (fun k => Q k * (S k).finish) atTop atTop →
      (∃ B, ∀ᶠ k in atTop, Global.scal ((S k).metric (S k).finish) (x k) ≤ B * Q k) →
      (∀ A : ℝ, 0 < A → ∀ᶠ k in atTop, ∀ z ∈ ball ((S k).metric (S k).finish) (x k) (A / √(Q k)),
        4 * Q k ≤ Global.scal ((S k).metric (S k).finish) z →
          IsCanonicalAt ((S k).metric (S k).finish) ε C z) →
      (∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ᶠ k in atTop, ∀ s,
        (S k).finish - A / Q k ≤ s → s ≤ (S k).finish →
        (H k).ScalLEBack s (fun _ => B * Q k) (x k) →
        (H k).ForallBack (fun S' t y => S'.start < t →
          ∀ z ∈ ball (S'.metric t) y (A / √(Q k)),
            4 * Q k ≤ Global.scal (S'.metric t) z → IsCanonicalAt (S'.metric t) ε C z) s (x k)) →
      (∃ η > 0, ∀ A K : ℝ, ∀ᶠ k in atTop, ∀ U : Set (S k).space.carrier, IsPreconnected U →
        x k ∈ U → U ⊆ ball ((S k).metric (S k).finish) (x k) (A / √(Q k)) →
        (∀ v ∈ U, Global.scal ((S k).metric (S k).finish) v ≤ K * Q k) →
        ∀ w ∈ U, ∀ s ∈ Ioc ((S k).finish - η / Q k) (S k).finish,
          (H k).ScalLEBack s (fun _ => K * Q k) w → ¬ (H k).IsNewAt s w) →
      ∀ A : ℝ, ∃ K, ∀ᶠ k in atTop, ∀ w ∈ ball ((S k).metric (S k).finish) (x k) (A / √(Q k)),
        Global.scal ((S k).metric (S k).finish) w ≤ K * Q k := by
  obtain ⟨ε₀, hε₀, hbound⟩ := History.exists_scal_le_at_bounded_distance_of_no_new_points.{u}
  refine ⟨ε₀, hε₀,
    fun ε C hε hεε hC {P S H x Q} hH hQ0 hfin ⟨B, hB⟩ hcan₀ hcan ⟨η, hη, hold⟩ A => ?_⟩
  set c := max B 4
  have hc : 4 ≤ c := le_max_right _ _
  have hc0 : 0 < c := by linarith
  obtain ⟨K, -, D, hD, Φ, hbound⟩ := hbound ε C (A * √c) (η * c) hε hεε hC (by positivity)
  refine ⟨K * c, ?_⟩
  filter_upwards [hB, hcan₀ D hD, hcan D hD (D * c) (by positivity), hold D (D * c),
    hfin.eventually_ge_atTop (max Φ 0)] with k hBk hc₀ hck ho hΦ w hw
  have hq := hQ0 k
  have hQ : 0 < c * Q k := by positivity
  have hQc : Q k ≤ c * Q k := le_mul_of_one_le_left hq.le (by linarith)
  have hrad : D / √(c * Q k) ≤ D / √(Q k) :=
    div_le_div_of_nonneg_left hD.le (Real.sqrt_pos.2 hq) (Real.sqrt_le_sqrt hQc)
  have htime : (S k).finish - D / Q k ≤ (S k).finish - D / (c * Q k) :=
    sub_le_sub_left (div_le_div_of_nonneg_left hD.le hq hQc) _
  have h4 : ∀ {R}, c * Q k ≤ R → 4 * Q k ≤ R := fun h =>
    (mul_le_mul_of_nonneg_right hc hq.le).trans h
  have hDq : D * (c * Q k) = D * c * Q k := (mul_assoc _ _ _).symm
  refine (hbound (hH k) (y := x k) hQ
    (hBk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le)) ?_
    (fun z hz hQz => hc₀ z (ball_subset_ball hrad hz) (h4 hQz))
    (fun u hu hback => ((hck u (htime.trans hu.1) hu.2.le (hback.mono fun _ _ => hDq.le)).imp
      fun _ _ _ h hlt z hz hR => h hlt z (ball_subset_ball hrad hz) (h4 hR)))
    (fun U hU hxU hUball hUR v hv u hu hback => ho U hU hxU
      (fun a ha => ball_subset_ball hrad (hUball ha)) (fun a ha => (hUR a ha).trans_eq hDq) v hv u
      (by rwa [mul_comm η, mul_div_mul_left _ _ hc0.ne'] at hu)
      (hback.mono fun _ _ => hDq.le)) w ?_).trans_eq (mul_assoc _ _ _).symm
  · calc Φ ≤ Q k * (S k).finish := (le_max_left _ _).trans hΦ
      _ ≤ c * (Q k * (S k).finish) :=
        le_mul_of_one_le_left ((le_max_right _ _).trans hΦ) (by linarith)
      _ = c * Q k * (S k).finish := (mul_assoc _ _ _).symm
  · rwa [Real.sqrt_mul hc0.le, mul_comm A, mul_div_mul_left _ _ (Real.sqrt_pos.2 hc0).ne']

end Riemannian.Surgery

end
