/-
A bound on the curvature from a lower bound on volume along a history.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostGeometric
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BallBackStage
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicPicking
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickBallBound
import Canon.Lemmas.Riemannian.HamiltonIvey.Comparison

/-!
# Curvature from volume

Let a point be unscathed back to a time `a`, let the balls of radius `r` about its trajectory have
sectional curvature at least `-r⁻²` and consist of old points at the surgeries, and let the small
balls inside them have volume at least `v c³`.  Then `R ≤ L / r² + L / (t - a)` in the balls of
radius `r / 4`, with `L` depending on `v` alone.  The hypothesis is that there are no blow-up
points: points whose curvature is within a factor of the value at the point in arbitrarily large
backward neighbourhoods at that scale, on which the curvature is almost non-negative at that
scale, with volume bounded below at all smaller scales.  Their limits would be kappa solutions of
positive asymptotic volume ratio.

* `Riemannian.Surgery.ricciTensor_le_of_curvatureMemOn`: `sec ≥ -k` gives `Ric ≤ (R/2 + k) g`.
* `Riemannian.Surgery.IsBlowUpPoint`: a point to be excluded.
* `Riemannian.Surgery.exists_scal_le_of_volume_ge`: the bound.

Route: point picking in parabolic balls.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set MeasureTheory
open Geometrisation (CurvatureMemOn)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- `sec ≥ -k` gives `Ric ≤ (R/2 + k) g` in dimension three. -/
theorem ricciTensor_le_of_curvatureMemOn {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {z : M} {k : ℝ} (h : CurvatureMemOn g {z} (Ici (-k))) (v : TangentSpace (𝓡 3) z) :
    ricciTensor g z v v ≤ (Global.scal g z / 2 + k) * g.inner z v v := by
  set e := chartAt (Space 3) z
  have he : e ∈ atlas (Space 3) M := chart_mem_atlas _ z
  have hz : z ∈ e.source := mem_chart_source _ z
  have hd := (HamiltonIvey.forall_defectAt_iff g he hz (P := fun X => X ≤ -2 * -k)).2
    ((HamiltonIvey.forall_le_sectionalCurvature_iff (isMetricOn_chartMetric g he)
      (e.map_source hz)).1 fun a b hab => h z rfl e he hz a b hab)
  rcases eq_or_ne v 0 with rfl | hv
  · have h0 : ricciTensor g z 0 0 = 0 := by
      refine (Coord.ricci_eq_sum_ric (isMetricOn_chartMetric g he) (e.map_source hz)
        (0 : Space 3) 0).trans ?_
      simp
    rw [h0]
    simp
  have hpos := g.pos z v hv
  have h1 := hd v hv
  rw [HamiltonIvey.defectAt, sub_le_iff_le_add, div_le_iff₀ hpos] at h1
  linarith

/-- A point whose curvature is within the factor `8` of its value `Q` on the backward parabolic
neighbourhood of size `A` at that scale, with sectional curvature at least `-Q / A` there and, at
the points of the ball, volume ratio at least `v` at all scales up to `A`. -/
def IsBlowUpPoint {S : Stage.{u}} (H : History S) (v A t : ℝ) (y : S.space.carrier) (Q : ℝ) :
    Prop :=
  Global.scal (S.metric t) y = Q ∧
    (∀ z ∈ Riemannian.ball (S.metric t) y (A / √Q), H.IsUnscathed (t - A ^ 2 / Q) z ∧
      ∀ u ∈ Icc (t - A ^ 2 / Q) t, H.scalBack u z ≤ 8 * Q ∧
        H.valueBack (fun B u z => CurvatureMemOn (B.metric u) {z} (Ici (-(Q / A)))) u z) ∧
    ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
      ∀ z ∈ Riemannian.ball (S.metric t) y (A / √Q), ∀ c ∈ Ioc 0 (A / √Q),
        ENNReal.ofReal (v * c ^ 3) ≤
          Riemannian.volumeMeasure (S.metric t) (Riemannian.ball (S.metric t) z c)

/-- **Curvature from volume.** Without blow-up points for the volume ratio `v` and the size `A` a
history has `R` at most `L / r² + L / (t - a)` on the balls of radius `r / 4` about the trajectory
of a point, if the balls of radius `r` there have sectional curvature at least `-r⁻²`, consist of
old points at the surgeries and have that volume ratio at small scales. -/
theorem exists_scal_le_of_volume_ge (v : ℝ) {A : ℝ} (hA : 0 < A) :
    ∃ L : ℝ, 0 < L ∧ ∀ (P : SurgeryParams),
      (∀ (S : Stage.{u}) (H : History S), H.IsBubblingOff P → ∀ t ∈ Icc S.start S.finish,
        ∀ y Q, 0 < Q → ¬ IsBlowUpPoint H v A t y Q) →
      ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P →
      ∀ {good : ∀ B : Stage.{u}, B.space.carrier → Prop} {a r : ℝ} {x : S.space.carrier},
        0 < r →
        (∀ {A B : Stage.{u}} {old : OpenPartialHomeomorph B.space.carrier A.space.carrier},
          IsSurgery P A B old → ∀ z, good B z →
            Riemannian.ball (B.metric B.start) z r ⊆ old.source) →
        H.IsUnscathed a x →
        H.ForallBack (BallCond a r good
          fun B u z => CurvatureMemOn (B.metric u) {z} (Ici (-(r ^ 2)⁻¹))) a x →
        (∀ t ∈ Ioc a S.finish, H.valueBack (fun B u z =>
          ∀ y ∈ Riemannian.ball (B.metric u) z (r / 2), ∀ [MeasurableSpace B.space.carrier]
            [BorelSpace B.space.carrier], ∀ c ∈ Ioc 0 (r / 4), ENNReal.ofReal (v * c ^ 3) ≤
              Riemannian.volumeMeasure (B.metric u) (Riemannian.ball (B.metric u) y c)) t x) →
        ∀ t ∈ Ioc a S.finish, H.valueBack (fun B u z =>
          ∀ y ∈ Riemannian.ball (B.metric u) z (r / 4),
            Global.scal (B.metric u) y ≤ L / r ^ 2 + L / (t - a)) t x := by
  set k := A + 36 * A ^ 2 + 1
  obtain ⟨L, hL, hpick⟩ := LongTime.exists_forall_mul_min_le A (max 1 (max A (16 * A ^ 2))) k
  refine ⟨16 * L, by positivity,
    fun P hnone {S H} hH {good a r x} hr hsrc hu hctrl hvol t₀ ht₀ => ?_⟩
  set p : ∀ B : Stage.{u}, ℝ → B.space.carrier → Prop :=
    fun B u z => CurvatureMemOn (B.metric u) {z} (Ici (-(r ^ 2)⁻¹))
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  -- time and length in units of the radius
  have htime : ∀ {τ : ℝ}, τ ∈ Ioc (a / r ^ 2) (S.finish / r ^ 2) → τ * r ^ 2 ∈ Ioc a S.finish :=
    fun hτ => ⟨(div_lt_iff₀ hr2).1 hτ.1, (le_div_iff₀ hr2).1 hτ.2⟩
  have hbackt : ∀ τ : ℝ, τ / r ^ 2 * r ^ 2 = τ := fun τ => div_mul_cancel₀ τ hr2.ne'
  set V : ℝ → ℝ → Set ℝ := fun τ d => {v | H.valueBack (fun B u z =>
    ∃ y ∈ Riemannian.ball (B.metric u) z (d * r), r ^ 2 * Global.scal (B.metric u) y = v)
      (τ * r ^ 2) x}
  -- a bound of the values bounds the curvature on the ball
  have hofV : ∀ {τ d M : ℝ}, τ * r ^ 2 ∈ Icc a S.finish → (∀ w ∈ V τ d, w ≤ M) →
      H.valueBack (fun B u z => ∀ y ∈ Riemannian.ball (B.metric u) z (d * r),
        Global.scal (B.metric u) y ≤ M / r ^ 2) (τ * r ^ 2) x := by
    intro τ d M hτ hM
    obtain ⟨S', H', x', -, h2, -, -, h5⟩ := History.exists_stage hH hu hctrl hτ
    rw [h5 _ _ le_rfl, History.valueBack_of_start_le _ h2.1]
    intro y hy
    rw [le_div_iff₀' hr2]
    refine hM _ ((h5 _ _ le_rfl).2 ?_)
    rw [History.valueBack_of_start_le _ h2.1]
    exact ⟨y, hy, rfl⟩
  have hmain := hpick V (a := a / r ^ 2) (b := S.finish / r ^ 2) (ρ := 1 / 2) (by norm_num)
    ⟨r ^ 2 * P.Θ, fun τ hτ d _ w hw => ?_⟩ ?_
  · have h := hofV (d := 1 / 4) (M := 4 * L / (1 / 2) ^ 2 + L / (t₀ / r ^ 2 - a / r ^ 2))
      (τ := t₀ / r ^ 2) (by rw [hbackt]; exact ⟨ht₀.1.le, ht₀.2⟩) fun w hw =>
        LongTime.le_add_div_of_mul_min_le (by norm_num) hL.le hmain
          ⟨(div_lt_div_iff_of_pos_right hr2).2 ht₀.1, (div_le_div_iff_of_pos_right hr2).2 ht₀.2⟩
          (by rwa [show (1 : ℝ) / 2 / 2 = 1 / 4 by norm_num])
    rw [hbackt] at h
    obtain ⟨S', H', x', -, h2, -, -, h5⟩ := History.exists_stage hH hu hctrl
      (⟨ht₀.1.le, ht₀.2⟩ : t₀ ∈ Icc a S.finish)
    rw [h5 _ _ le_rfl, History.valueBack_of_start_le _ h2.1] at h ⊢
    intro y hy
    refine (h y (by rwa [show 1 / 4 * r = r / 4 by ring])).trans ?_
    have hta : 0 < t₀ - a := sub_pos.2 ht₀.1
    rw [← sub_div, div_div_eq_mul_div, add_div, mul_div_assoc, mul_div_assoc]
    refine add_le_add (le_of_eq (by field_simp; ring)) ?_
    rw [show L * r ^ 2 / (t₀ - a) / r ^ 2 = L / (t₀ - a) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hta.le
  · -- the values are bounded
    obtain ⟨S', H', x', h1, h2, -, -, h5⟩ := History.exists_stage hH hu hctrl
      ⟨(htime hτ).1.le, (htime hτ).2⟩
    have hw' := (h5 _ _ le_rfl).1 hw
    rw [History.valueBack_of_start_le _ h2.1] at hw'
    obtain ⟨y, -, rfl⟩ := hw'
    exact mul_le_mul_of_nonneg_left (h1.isValid.scal_le _ h2 y) hr2.le
  intro τ d Q₀ hτ hd hQV hΛ hQ0 hat hmargin h8
  set t := τ * r ^ 2
  set Q := Q₀ / r ^ 2 with hQdef
  set c := A / √Q with hcdef
  have hQpos : 0 < Q := div_pos hQ0 hr2
  have hsQ : 0 < √Q := Real.sqrt_pos.2 hQpos
  obtain ⟨ht1, ht2⟩ := htime hτ
  obtain ⟨S', H', x', h1, h2, hu', hctrl', h5⟩ := History.exists_stage hH hu hctrl
    ⟨ht1.le, ht2⟩
  obtain ⟨y, hy, hyQ⟩ : ∃ y ∈ Riemannian.ball (S'.metric t) x' (d * r),
      r ^ 2 * Global.scal (S'.metric t) y = Q₀ := by
    have := (h5 _ _ le_rfl).1 hQV
    rwa [History.valueBack_of_start_le _ h2.1] at this
  have hsqrt : ∀ α : ℝ, α / √Q₀ * r = α / √Q := fun α => by
    rw [hQdef, Real.sqrt_div' _ hr2.le, Real.sqrt_sq hr.le, div_div_eq_mul_div,
      div_mul_eq_mul_div]
  have htA : t - A ^ 2 / Q = (τ - A ^ 2 / Q₀) * r ^ 2 := by
    rw [hQdef, div_div_eq_mul_div, sub_mul, div_mul_eq_mul_div]
  have htA' : a ≤ t - A ^ 2 / Q := htA ▸ ((div_lt_iff₀ hr2).1 hat).le
  have htt : t - A ^ 2 / Q ≤ t := sub_le_self _ (by positivity)
  obtain ⟨hQ1, hAQ, hA2⟩ : 1 ≤ Q₀ ∧ A ≤ Q₀ ∧ 16 * A ^ 2 ≤ Q₀ := by
    rwa [max_le_iff, max_le_iff] at hΛ
  have hle : (r ^ 2)⁻¹ ≤ Q / A := by
    rw [hQdef, div_div, inv_eq_one_div, div_le_div_iff₀ hr2 (by positivity), one_mul]
    nlinarith
  have hc : c ≤ r / 4 := by
    rw [hcdef, ← hsqrt, div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.2 hQ0)]
    have : 4 * A ≤ √Q₀ := by
      rw [Real.le_sqrt (by positivity) hQ0.le]
      linarith
    nlinarith
  set ρ' := (1 / 2 + d) / 2 * r with hρ'
  have hρr : ρ' < r / 2 := by simp only [ρ']; nlinarith [hd.2]
  have hsum : d * r + c + 36 * A ^ 2 / √Q + (√Q)⁻¹ ≤ ρ' := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hmargin hr.le)
    rw [add_mul, hsqrt, hcdef, add_assoc (d * r), add_assoc (d * r), ← one_div, ← add_div,
      ← add_div]
  -- the curvature near the trajectory over the interval of the neighbourhood
  have h8' : ∀ u ∈ Icc (t - A ^ 2 / Q) t, H'.valueBack (fun B u z =>
      ∀ y ∈ Riemannian.ball (B.metric u) z ρ', Global.scal (B.metric u) y ≤ 8 * Q) u x' := by
    intro u hu
    rw [← h5 _ u hu.2, ← hbackt u]
    have := hofV (d := (1 / 2 + d) / 2) (M := 8 * Q₀) (τ := u / r ^ 2)
      (by rw [hbackt]; exact ⟨htA'.trans hu.1, hu.2.trans ht2⟩)
      (h8 _ ⟨(le_div_iff₀ hr2).2 (htA ▸ hu.1), (div_le_iff₀ hr2).2 hu.2⟩)
    rwa [mul_div_assoc, ← hQdef] at this
  -- the ball followed backwards
  have hnbhd : ∀ u ∈ Icc (t - A ^ 2 / Q) t, ∀ z ∈ Riemannian.ball (S'.metric t) y c,
      z ∈ H'.ballBack u x' ρ' := by
    intro u hu z hz
    have hinc : 4 * (8 * Q * (√Q)⁻¹ + (√Q)⁻¹⁻¹) * (t - u) ≤ 36 * A ^ 2 / √Q := by
      rw [inv_inv, show 8 * Q * (√Q)⁻¹ = 8 * √Q by
        rw [mul_assoc, ← div_eq_mul_inv, Real.div_sqrt]]
      calc 4 * (8 * √Q + √Q) * (t - u) ≤ 4 * (8 * √Q + √Q) * (A ^ 2 / Q) :=
            mul_le_mul_of_nonneg_left (by linarith [hu.1]) (by positivity)
        _ = 36 * A ^ 2 / √Q := by
            field_simp
            rw [Real.sq_sqrt hQpos.le]
            ring
    have hK : (r ^ 2)⁻¹ ≤ 8 * Q := by
      rw [hQdef, inv_eq_one_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hr2.le
      linarith
    have hgrow := History.ballBack_grow h1 hsrc hu' hctrl' (Λ := (r ^ 2)⁻¹) (by positivity)
      (fun B u z hz w => ricciTensor_le_of_curvatureMemOn hz w) (ρ := ρ') (K := 8 * Q)
      (r₀ := (√Q)⁻¹) (d := d * r + c) (htA'.trans hu.1) hu.2 h2.2 (by linarith) hK
      (inv_pos.2 hsQ) (fun v hv => h8' v ⟨hu.1.trans hv.1, hv.2⟩) (by linarith)
    refine History.ballBack_mono (by linarith [inv_pos.2 hsQ]) x' (hgrow ?_)
    rw [History.ballBack_of_start_le h2.1]
    exact ball_subset_ball_add _ hy (by nlinarith [hd.1]) (by positivity) hz
  refine hnone S' H' h1 t h2 y Q hQpos ⟨?_, fun z hz => ⟨?_, fun u hu => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [hQdef, eq_div_iff hr2.ne', mul_comm]
    exact hyQ
  · exact History.isUnscathed_of_mem_ballBack (hu'.mono htA') (hnbhd _ (left_mem_Icc.2 htt) z hz)
  · have h := History.valueBack_of_mem_ballBack
      (p := fun B u w => Global.scal (B.metric u) w ≤ 8 * Q) (h8' u hu) (hnbhd u hu z hz)
    rwa [History.valueBack_comp (fun e => e ≤ 8 * Q)] at h
  · refine History.valueBack_of_mem_ballBack
      (p := fun B u w => CurvatureMemOn (B.metric u) {w} (Ici (-(Q / A))))
      ((hctrl'.imp fun B u w hw y hy y' hy' e he hye i j hij =>
        Ici_subset_Ici.2 (neg_le_neg hle) (hw.1 y hy y' hy' e he hye i j hij)).valueBack h1 hu'
        ⟨htA'.trans hu.1, hu.2.trans h2.2⟩)
      (History.ballBack_mono (by linarith) x' (hnbhd u hu z hz))
  · intro _ _ z hz c' hc'
    have hv := (h5 _ t le_rfl).1 (hvol t ⟨ht1, ht2⟩)
    rw [History.valueBack_of_start_le _ h2.1] at hv
    have hzρ := hnbhd t (right_mem_Icc.2 htt) z hz
    rw [History.ballBack_of_start_le h2.1] at hzρ
    exact hv z (ball_subset_ball hρr.le hzρ) c' ⟨hc'.1, hc'.2.trans hc⟩

end Riemannian.Surgery
