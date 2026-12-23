/-
Almost hyperbolic balls about thick points at small drop of the volume.
-/
import Canon.Lemmas.Riemannian.Entropy.UpperBound
import Canon.Lemmas.Riemannian.Geometrisation.HyperbolicCharts
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.HyperbolicPoint
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.Propagation
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickNoncollapsing
import Canon.Lemmas.Riemannian.HamiltonIvey.Relative

/-!
# Large almost hyperbolic balls

At a time `t` of small drop of the normalised volume let `x` be a point of the normalised metric
that is not thin at a level `j ≤ k`.  Parabolic control bounds the curvature on a ball of radius
`ρ √t` about `x`.  On a ball of that radius with `|Rm|` of order `(ρ √t)⁻²`, the balls of all
smaller radii are not collapsed, so parabolic control at the centre, the relative bound of the
curvature and parabolic control at every point of the double ball make the double ball almost
hyperbolic; an almost hyperbolic ball has such a bound again, so this spreads to the ball of
radius `k + 1`.

* `Geometrisation.exists_isHyperbolicNear_of_estimates`: the fourth hypothesis of
  `Geometrisation.supply_of_estimates`.

Route: Perelman II.7.3, with the local entropy in place of the reduced volume.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff
open Riemannian Riemannian.Surgery

noncomputable section

set_option maxSynthPendingDepth 3

namespace Geometrisation

universe u

section Static

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- Where `R ≤ M s⁻²` on a pinched manifold, `|Rm|` and the negative part of the sectional
curvature are at most the inverse square of `s / √((36 + 6 e⁴) M)`. -/
private theorem bounds_of_scal_le {t M' s : ℝ} (hp : HamiltonIvey.IsPinched g t) (ht : 0 ≤ t)
    (hM : 1 ≤ M') (hs : 0 < s) (hst : s ^ 2 ≤ t) {U : Set M}
    (h : ∀ p ∈ U, Riemannian.Global.scal g p ≤ M' / s ^ 2) :
    CurvatureMemOn g U (Ici (-((s / √((36 + 6 * Real.exp 4) * M')) ^ 2)⁻¹)) ∧
      ∀ p ∈ U, curvatureNorm g p ≤ ((s / √((36 + 6 * Real.exp 4) * M')) ^ 2)⁻¹ := by
  set Q := M' / s ^ 2 with hQdef
  have hQ0 : 0 < Q := by positivity
  have hQ : 1 ≤ Q * (1 + t) := by
    rw [hQdef, div_mul_eq_mul_div, one_le_div (by positivity)]
    exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith) hM)
  have hr : ((s / √((36 + 6 * Real.exp 4) * M')) ^ 2)⁻¹ = (36 + 6 * Real.exp 4) * Q := by
    rw [div_pow, Real.sq_sqrt (by positivity), inv_div, hQdef, mul_div_assoc]
  rw [hr]
  refine ⟨fun p hp' e he hpe u v huv => mem_Ici.2 ?_, fun p hp' => ?_⟩
  · refine le_trans ?_ (hp.neg_le_sectionalCurvature_of_one_le ht one_pos hQ he hpe huv)
    have hmax : max (Riemannian.Global.scal g p) 0 ≤ Q := max_le (h p hp') hQ0.le
    rw [one_mul, inv_one, show (3 : ℝ) + 1 = 4 by norm_num]
    nlinarith [mul_pos (Real.exp_pos 4) hQ0]
  · rw [Global.curvatureNorm_eq_sqrt_derivSq_zero]
    exact (Real.sqrt_le_left (by positivity)).2 (hp.derivSq_zero_le_of_scal_le ht hQ
      ((h p hp').trans (le_mul_of_one_le_left hQ0.le one_le_two)))

/-- Where the normalised metric is almost hyperbolic the scalar curvature is at most `216 / t`. -/
private theorem scal_le_of_curvatureMemOn {t d δ : ℝ} (ht : 0 < t) (hd : 0 < d) (hδ : δ ≤ 1)
    {p : M} (h : CurvatureMemOn (scaleMetric g (4 * (t + d))⁻¹) {p} (Icc (-1 - δ) (-1 + δ))) :
    Riemannian.Global.scal g p ≤ 216 / t := by
  have h' := derivSq_zero_le_of_curvatureMemOn
    (h.mono subset_rfl (Icc_subset_Icc (by linarith) (by linarith))) (mem_singleton p)
  rw [Riemannian.Global.derivSq_scaleMetric (by positivity), add_zero, inv_pow, inv_inv] at h'
  have h2 : √(Riemannian.Global.derivSq g 0 p) ≤ 24 / t := by
    rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : 4 * t ≤ 4 * (t + d)) 2)
      (Riemannian.Global.derivSq_nonneg (g := g) 0 p)]
  refine (le_abs_self _).trans ((Riemannian.Global.abs_scal_le g p).trans ?_)
  rw [Global.curvatureNorm_eq_sqrt_derivSq_zero]
  exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by push_cast; ring)

/-- If the double of every ball of radius `r = ρ √t` near `x` with `R ≤ 9 r⁻²` is almost
hyperbolic in `g / (4 (t + d))` and the ball of radius `r` about `x` has that bound, then
`g / (4 (t + d))` is almost hyperbolic of level `k` near `x`. -/
private theorem isHyperbolicNear_of_double [RegularSpace M] {t d ρ : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hdt : d ≤ t) (hρ : 0 < ρ) (hρ5 : ρ ≤ 1 / 5) {k : ℕ} {x : M}
    (hdouble : ∀ z ∈ Riemannian.ball g x (3 * ((k : ℝ) + 1) * √t),
      (∀ p ∈ Riemannian.ball g z (ρ * √t),
        Riemannian.Global.scal g p ≤ 9 / (ρ * √t) ^ 2) →
      ∀ y ∈ Riemannian.ball g z (2 * (ρ * √t)),
        CurvatureMemOn (scaleMetric g (4 * (t + d))⁻¹) {y}
            (Icc (-1 - 1 / (k + 1)) (-1 + 1 / (k + 1))) ∧
          ∀ m, 1 ≤ m → m ≤ k →
            Riemannian.Global.derivSq (scaleMetric g (4 * (t + d))⁻¹) m y ≤ 1 / (k + 1))
    (hbase : ∀ p ∈ Riemannian.ball g x (ρ * √t),
      Riemannian.Global.scal g p ≤ 9 / (ρ * √t) ^ 2) :
    IsHyperbolicNear (scaleMetric g (4 * (t + d))⁻¹) k x := by
  set g' := scaleMetric g (4 * (t + d))⁻¹ with hg'
  set G := {y : M | CurvatureMemOn g' {y} (Icc (-1 - 1 / (k + 1)) (-1 + 1 / (k + 1))) ∧
    ∀ i, 1 ≤ i → i ≤ k → Riemannian.Global.derivSq g' i y ≤ 1 / (k + 1)}
  have hk : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [k.cast_nonneg (α := ℝ)]
  have hsub : Riemannian.ball g x (3 * ((k : ℝ) + 1) * √t) ⊆ G := by
    refine Riemannian.ball_subset_of_forall_double g (by positivity : 0 < ρ * √t)
      (fun z hz hzG => hdouble z hz fun p hp => ?_)
      (hdouble x (mem_ball_self g x (by positivity)) hbase)
    refine (scal_le_of_curvatureMemOn ht hd hk (hzG hp).1).trans ?_
    rw [mul_pow, Real.sq_sqrt ht.le, div_le_div_iff₀ ht (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le hρ5 2) ht.le]
  set L := √(4 * (t + d)) with hL'
  have hL3 : L ≤ 3 * √t := by
    rw [show (3 : ℝ) = √9 by norm_num, hL', ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hball : Riemannian.ball g' x (k + 1) ⊆ G := by
    refine Subset.trans ?_ hsub
    rw [hg', show (4 * (t + d))⁻¹ = L⁻¹ ^ 2 by rw [inv_pow, hL', Real.sq_sqrt (by positivity)],
      ball_rescaled (Real.sqrt_pos.2 (by positivity))]
    exact Riemannian.ball_subset_ball g x
      ((mul_le_mul_of_nonneg_right hL3 (by positivity)).trans_eq (by ring))
  exact ⟨fun y hy => (hball hy).1 y rfl, fun y hy => (hball hy).2⟩

end Static

/-- **The doubling step.** For non-collapsing constants `σ`, `κ` and parabolic control at the
volume ratio `κ` there is a ratio `A` such that, given the relative bound of the curvature at
`A`, at every small relative radius `ρ` and small drop of the volume the double of a ball of
radius `ρ √t` with `R ≤ 9 (ρ √t)⁻²`, near which the balls of bounded curvature are not collapsed,
is almost hyperbolic. -/
private theorem exists_double_step {σ κ rbar τ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hrbar : 0 < rbar)
    (hτ : 0 < τ) (B : ℝ) : ∃ A > (0 : ℝ), ∀ {rbar' : ℝ}, 0 < rbar' → ∀ K₂ : ℝ,
    ∃ ρmax ∈ Ioc (0 : ℝ) (1 / 5), ∀ ρ ∈ Ioc 0 ρmax, ∀ k : ℕ, ∃ ε > (0 : ℝ), ∃ l > (0 : ℝ),
      ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S}
        [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier] {d : ℝ},
      H.IsBubblingOff P → H.CapsNonneg → 0 < d → H.first.HasScalBound d 0 →
      d ≤ ε * S.finish →
      H.volumeAt (S.finish / 2) * (S.finish / 2 + d) ^ (-(3 : ℝ) / 2) -
        S.volume S.finish * (S.finish + d) ^ (-(3 : ℝ) / 2) ≤ ε →
      (∀ (x : S.space.carrier) (r : ℝ), l * √S.finish ≤ r → r ≤ rbar * √S.finish →
        CurvatureMemOn (S.metric S.finish) (Riemannian.ball (S.metric S.finish) x r)
          (Ici (-(r ^ 2)⁻¹)) →
        κ * r ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
          (Riemannian.ball (S.metric S.finish) x r) →
        ∀ z ∈ Riemannian.ball (S.metric S.finish) x (r / 12),
          H.ScalLEBack (S.finish - τ * r ^ 2) (fun _ => B / r ^ 2) z) →
      (∀ (x : S.space.carrier) (r : ℝ), l * √S.finish ≤ r → r ≤ rbar' * √S.finish →
        (∀ z ∈ Riemannian.ball (S.metric S.finish) x r,
          H.ScalLEBack (S.finish - r ^ 2) (fun _ => (r ^ 2)⁻¹) z) →
        κ * r ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
          (Riemannian.ball (S.metric S.finish) x r) →
        ∀ y ∈ Riemannian.ball (S.metric S.finish) x (A * r),
          Riemannian.Global.scal (S.metric S.finish) y ≤ K₂ / r ^ 2) →
      ∀ z : S.space.carrier,
        (∀ y ∈ Riemannian.ball (S.metric S.finish) z (2 * (ρ * √S.finish)),
          ∀ s, 0 < s → s ≤ σ * √S.finish →
            (∀ p ∈ Riemannian.ball (S.metric S.finish) y s,
              curvatureNorm (S.metric S.finish) p ≤ (s ^ 2)⁻¹) →
            κ * s ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
              (Riemannian.ball (S.metric S.finish) y s)) →
        (∀ p ∈ Riemannian.ball (S.metric S.finish) z (ρ * √S.finish),
          Riemannian.Global.scal (S.metric S.finish) p ≤ 9 / (ρ * √S.finish) ^ 2) →
        ∀ y ∈ Riemannian.ball (S.metric S.finish) z (2 * (ρ * √S.finish)),
          CurvatureMemOn (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) {y}
              (Icc (-1 - 1 / (k + 1)) (-1 + 1 / (k + 1))) ∧
            ∀ m, 1 ≤ m → m ≤ k → Riemannian.Global.derivSq
              (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) m y ≤ 1 / (k + 1) := by
  set q₁ := √((36 + 6 * Real.exp 4) * 9) with hq₁
  have hΛ : 36 ≤ (36 + 6 * Real.exp 4) := by linarith [Real.exp_pos 4]
  have hq₁1 : 1 ≤ q₁ := Real.one_le_sqrt.2 (by linarith)
  set c := min (1 / 12) (min √τ (√(max B 1))⁻¹) with hcdef
  have hB1 : 0 < max B 1 := lt_max_of_lt_right one_pos
  have hc : 0 < c := lt_min (by norm_num)
    (lt_min (Real.sqrt_pos.2 hτ) (inv_pos.2 (Real.sqrt_pos.2 hB1)))
  have hc12 : c ≤ 1 / 12 := min_le_left _ _
  have hcτ : c ^ 2 ≤ τ :=
    (pow_le_pow_left₀ hc.le ((min_le_right _ _).trans (min_le_left _ _)) 2).trans_eq
      (Real.sq_sqrt hτ.le)
  have hcB : c ^ 2 * B ≤ 1 := by
    have h := pow_le_pow_left₀ hc.le
      ((min_le_right _ _).trans (min_le_right _ _) : c ≤ (√(max B 1))⁻¹) 2
    rw [inv_pow, Real.sq_sqrt hB1.le] at h
    exact (mul_le_mul_of_nonneg_left (le_max_left B 1) (sq_nonneg c)).trans
      ((mul_le_mul_of_nonneg_right h hB1.le).trans_eq (inv_mul_cancel₀ hB1.ne'))
  refine ⟨3 * q₁ / c, by positivity, fun {rbar'} hrbar' K₂ => ?_⟩
  set M₂ := max 1 (K₂ * (q₁ / c) ^ 2) with hM₂
  set q₂ := √((36 + 6 * Real.exp 4) * M₂) with hq₂
  have hM₂1 : 1 ≤ M₂ := le_max_left _ _
  have hq₂1 : 1 ≤ q₂ := Real.one_le_sqrt.2 (by nlinarith)
  refine ⟨min (1 / 5) (min σ (min rbar rbar')), ⟨lt_min (by norm_num) (lt_min hσ
    (lt_min hrbar hrbar')), min_le_left _ _⟩, fun ρ hρ k => ?_⟩
  obtain ⟨hρ0, hρle⟩ := hρ
  simp only [le_min_iff] at hρle
  obtain ⟨hρ5, hρσ, hρr, hρr'⟩ := hρle
  obtain ⟨ε, hε, hpoint⟩ := History.exists_hyperbolic_of_scalLEBack.{u}
    (ρ := ρ / (12 * q₂)) (τ := 144 * τ) (by positivity) (by positivity) hκ (B / 144) k
  refine ⟨ε, hε, min (c * ρ / q₁) (ρ / q₂), lt_min (by positivity) (by positivity),
    fun {P S H} _ _ {d} hbo hcaps hd h0 hdt hdrop hfirst hrel z hvol hscal y hy => ?_⟩
  set g := S.metric S.finish
  set t := S.finish
  have ht : 0 < t := pos_of_mul_pos_right (hd.trans_le hdt) hε.le
  set r := ρ * √t with hr
  have hr0 : 0 < r := by positivity
  have hst : 0 ≤ √t := Real.sqrt_nonneg t
  have hrt : r ^ 2 ≤ t := by
    rw [hr, mul_pow, Real.sq_sqrt ht.le]
    exact mul_le_of_le_one_left ht.le (pow_le_one₀ hρ0.le (by linarith))
  have hp := hbo.isValid.pinched t (right_mem_Icc.2 S.start_lt_finish.le)
  have hrσ : r ≤ σ * √t := mul_le_mul_of_nonneg_right hρσ hst
  -- non-collapsing and parabolic control at the centre
  obtain ⟨hsec₁, hnorm₁⟩ := bounds_of_scal_le hp ht.le (by norm_num) hr0 hrt hscal
  set r₁ := r / q₁ with hr₁
  have hr₁0 : 0 < r₁ := by positivity
  have hr₁r : r₁ ≤ r := div_le_self hr0.le hq₁1
  have hz : z ∈ Riemannian.ball g z (2 * r) := mem_ball_self g z (by positivity)
  have hvol₁ : ∀ s, 0 < s → s ≤ r₁ →
      κ * s ^ 3 ≤ (Riemannian.volumeMeasure g).real (Riemannian.ball g z s) := fun s hs hs₁ =>
    hvol z hz s hs (hs₁.trans (hr₁r.trans hrσ)) fun p hp' =>
      (hnorm₁ p (Riemannian.ball_subset_ball g z (hs₁.trans hr₁r) hp')).trans (by gcongr)
  have hback₁ := hfirst z r₁ (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hst) ?_)
    (hr₁r.trans (mul_le_mul_of_nonneg_right hρr hst))
    (hsec₁.mono (Riemannian.ball_subset_ball g z hr₁r) subset_rfl) (hvol₁ r₁ hr₁0 le_rfl)
  swap
  · rw [hr₁, hr, show c * ρ / q₁ * √t = c * (ρ * √t / q₁) by ring]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  -- the relative bound on the ball of three times the radius
  have hcr : c * r₁ ≤ r₁ := mul_le_of_le_one_left hr₁0.le (by linarith)
  have hscal₂ := hrel z (c * r₁) ?_ ?_ (fun p hp' => ?_) (hvol₁ _ (by positivity) hcr)
  rotate_left
  · refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hst) (le_of_eq ?_)
    rw [hr₁, hr]
    ring
  · exact (hcr.trans hr₁r).trans (mul_le_mul_of_nonneg_right hρr' hst)
  · refine ((hback₁ p (Riemannian.ball_subset_ball g z
      ((mul_le_mul_of_nonneg_right hc12 hr₁0.le).trans_eq (by ring)) hp')).mono_time ?_).mono
      fun _ _ => ?_
    · rw [mul_pow]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hcτ (sq_nonneg r₁)) _
    · rw [mul_pow, mul_inv, ← div_eq_mul_inv]
      gcongr
      rwa [← one_div, le_div_iff₀ (by positivity), mul_comm]
  rw [show 3 * q₁ / c * (c * r₁) = 3 * r by rw [hr₁]; field_simp] at hscal₂
  -- parabolic control at a point of the double ball
  have hsub : Riemannian.ball g y r ⊆ Riemannian.ball g z (3 * r) :=
    (Riemannian.ball_subset_ball_add g hy (by positivity) hr0.le).trans
      (Riemannian.ball_subset_ball g z (by linarith))
  obtain ⟨hsec₂, hnorm₂⟩ := bounds_of_scal_le (U := Riemannian.ball g y r) hp ht.le hM₂1 hr0 hrt
    fun p hp' => by
      refine (hscal₂ p (hsub hp')).trans (le_trans (le_of_eq ?_)
        (div_le_div_of_nonneg_right (le_max_right 1 (K₂ * (q₁ / c) ^ 2)) (sq_nonneg r)))
      rw [hr₁]
      field_simp
  set r₂ := r / q₂ with hr₂
  have hr₂0 : 0 < r₂ := by positivity
  have hr₂r : r₂ ≤ r := div_le_self hr0.le hq₂1
  have hvol₂ : ∀ s, 0 < s → s ≤ r₂ →
      κ * s ^ 3 ≤ (Riemannian.volumeMeasure g).real (Riemannian.ball g y s) := fun s hs hs₂ =>
    hvol y hy s hs (hs₂.trans (hr₂r.trans hrσ)) fun p hp' =>
      (hnorm₂ p (Riemannian.ball_subset_ball g y (hs₂.trans hr₂r) hp')).trans (by gcongr)
  have hback₂ := hfirst y r₂
    (le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hst)
      (le_of_eq (by rw [hr₂, hr]; ring)))
    (hr₂r.trans (mul_le_mul_of_nonneg_right hρr hst))
    (hsec₂.mono (Riemannian.ball_subset_ball g y hr₂r) subset_rfl) (hvol₂ r₂ hr₂0 le_rfl)
  have e : ρ / (12 * q₂) * √t = r₂ / 12 := by rw [hr₂, hr]; ring
  refine hpoint hbo hcaps hd h0 hdt hdrop y (fun p hp' => ?_) fun s hs hs' => hvol₂ s hs ?_
  · rw [e] at hp' ⊢
    refine ((hback₂ p hp').mono_time (le_of_eq ?_)).mono fun _ _ => le_of_eq ?_
    · ring
    · field_simp
      ring
  · linarith

/-- **The first ball.** Parabolic control at the volume ratio `1/(j+1)` gives a relative radius
`ρb` such that at a point that is not thin at level `j`, with curvature at least `-c⁻²` on its
ball of radius `c`, the scalar curvature is at most `9 (ρ √t)⁻²` on the ball of radius `ρ √t`
for `ρ ≤ ρb`. -/
private theorem exists_first_ball {rbar τ c : ℝ} (hrbar : 0 < rbar) (hτ : 0 < τ) (hc : 0 < c)
    (hc1 : c ≤ 1) (B : ℝ) (j : ℕ) : ∃ ρb > (0 : ℝ), ∃ l > (0 : ℝ), ∀ ρ ∈ Ioc 0 ρb,
    ∀ {S : Stage.{u}} {H : History S} [MeasurableSpace S.space.carrier]
      [BorelSpace S.space.carrier] {d : ℝ}, 0 < d → d ≤ S.finish →
      (∀ (x : S.space.carrier) (r : ℝ), l * √S.finish ≤ r → r ≤ rbar * √S.finish →
        CurvatureMemOn (S.metric S.finish) (Riemannian.ball (S.metric S.finish) x r)
          (Ici (-(r ^ 2)⁻¹)) →
        1 / (j + 1) * r ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
          (Riemannian.ball (S.metric S.finish) x r) →
        ∀ z ∈ Riemannian.ball (S.metric S.finish) x (r / 12),
          H.ScalLEBack (S.finish - τ * r ^ 2) (fun _ => B / r ^ 2) z) →
      ∀ x : S.space.carrier,
        ¬IsThinAt (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) j x →
        CurvatureMemOn (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹)
          (Riemannian.ball (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) x c)
          (Ici (-(c ^ 2)⁻¹)) →
        ∀ p ∈ Riemannian.ball (S.metric S.finish) x (ρ * √S.finish),
          Riemannian.Global.scal (S.metric S.finish) p ≤ 9 / (ρ * √S.finish) ^ 2 := by
  set a := min (1 / 3) (rbar / 3)
  have ha : 0 < a := lt_min (by norm_num) (div_pos hrbar three_pos)
  set b := a * c
  have hb : 0 < b := mul_pos ha hc
  have hbc : b ≤ c := mul_le_of_le_one_left hc.le ((min_le_left _ _).trans (by norm_num))
  have hB : 0 < max B 1 := lt_max_of_lt_right one_pos
  refine ⟨min (b / 6) (b / √(max B 1)), lt_min (by linarith) (div_pos hb (Real.sqrt_pos.2 hB)),
    2 * b, by linarith, fun ρ hρ {S H} _ _ {d} hd hdt hfirst x hx hcurv p hp => ?_⟩
  obtain ⟨hρ0, hρle⟩ := hρ
  obtain ⟨hρ6, hρB⟩ := le_min_iff.1 hρle
  set t := S.finish
  have ht : 0 < t := hd.trans_le hdt
  set L := √(4 * (t + d)) with hL'
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  have hL2 : 2 * √t ≤ L := by
    rw [hL', Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by norm_num]
    gcongr
    linarith
  have hL3 : L ≤ 3 * √t := by
    rw [show (3 : ℝ) = √9 by norm_num, hL', ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [show (4 * (t + d))⁻¹ = L⁻¹ ^ 2 by rw [inv_pow, hL', Real.sq_sqrt (by positivity)]]
    at hx hcurv
  obtain ⟨hsec, hvol⟩ :=
    controlled_ball_of_not_isThinAt hL hb (hbc.trans hc1) hx (hcurv.ball_of_le hb hbc)
  have hlo : 2 * b * √t ≤ L * b :=
    le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hL2 hb.le)
  have hhi : L * b ≤ rbar * √t := by
    refine (mul_le_mul hL3 (mul_le_of_le_one_right ha.le hc1) hb.le (by positivity)).trans ?_
    rw [mul_right_comm 3]
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_right (1 / 3 : ℝ) (rbar / 3)])
      (Real.sqrt_nonneg t)
  have hr : ρ * √t ≤ L * b / 12 :=
    (mul_le_mul_of_nonneg_right hρ6 (Real.sqrt_nonneg t)).trans
      (le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right hlo (by norm_num)))
  refine ((hfirst x (L * b) hlo hhi hsec (by rwa [one_div_mul_eq_div]) p
    (Riemannian.ball_subset_ball _ x hr hp)).scal_le (sub_le_self _ (by positivity))).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : ρ * √(max B 1) ≤ b := (le_div_iff₀ (Real.sqrt_pos.2 hB)).1 hρB
  have hsq := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow, Real.sq_sqrt hB.le] at hsq
  have h1 := pow_le_pow_left₀ (by positivity) hlo 2
  calc B * (ρ * √t) ^ 2 ≤ max B 1 * (ρ * √t) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ = ρ ^ 2 * max B 1 * √t ^ 2 := by ring
    _ ≤ b ^ 2 * √t ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ ≤ 9 * (2 * b * √t) ^ 2 := by nlinarith [sq_nonneg (b * √t)]
    _ ≤ 9 * (L * b) ^ 2 := mul_le_mul_of_nonneg_left h1 (by norm_num)

variable {Data Aux : Type*}

private theorem exists_pos_forall_le (f : ℕ → ℝ) (hf : ∀ j, 0 < f j) (k : ℕ) :
    ∃ b > 0, ∀ j ≤ k, b ≤ f j :=
  ⟨(Finset.range (k + 1)).inf' Finset.nonempty_range_add_one f,
    (Finset.lt_inf'_iff _).2 fun j _ => hf j,
    fun _ hj => Finset.inf'_le f (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩

/-- **Almost hyperbolic balls from the estimates.** Let the histories with the property
`Base k D E`, with small quality and scale of surgery, have parabolic control without caps above a
multiple of the scale of surgery (`hL7`), the relative bound of the curvature on controlled balls
(`hL5`), and what the local entropy bound across surgeries needs (`hentropy`).  Then for radii
`c j` and a level `k` there is `ε > 0` such that at a late time of drop at most `ε` of the
normalised volume the normalised metric is almost hyperbolic of level `k` near every point that
is not thin at a level `j ≤ k` and has curvature at least `-c j⁻²` on its ball of radius `c j`. -/
theorem exists_isHyperbolicNear_of_estimates
    (Base : ℕ → Data → Aux → SurgeryParams → ∀ S : Stage.{u}, History S → Prop)
    (hL7 : ∀ w : ℝ, 0 < w → ∃ rbar τ B θ : ℝ, 0 < rbar ∧ 0 < τ ∧ 0 < θ ∧
      ∀ k D, ∃ δ₀ > 0, ∀ E, ∃ h₀ > 0,
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → Base k D E P S H →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier]
        (x : S.space.carrier) (r : ℝ), 0 < r → P.h < θ * r → r ≤ rbar * √S.finish →
        CurvatureMemOn (S.metric S.finish) (Riemannian.ball (S.metric S.finish) x r)
          (Ici (-(r ^ 2)⁻¹)) →
        w * r ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
          (Riemannian.ball (S.metric S.finish) x r) →
        ∀ z ∈ Riemannian.ball (S.metric S.finish) x (r / 12),
          H.ScalLEBack (S.finish - τ * r ^ 2) (fun _ => B / r ^ 2) z)
    (hL5 : ∀ w A : ℝ, 0 < w → 0 < A → ∃ rbar K₂ : ℝ, 0 < rbar ∧
      ∀ k D, ∃ δ₀ > 0, ∀ E, ∃ h₀ > 0, ∃ θ > 0,
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → Base k D E P S H →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier]
        (x : S.space.carrier) (r : ℝ), 0 < r → P.h < θ * r → r ≤ rbar * √S.finish →
        (∀ z ∈ Riemannian.ball (S.metric S.finish) x r,
          H.ScalLEBack (S.finish - r ^ 2) (fun _ => (r ^ 2)⁻¹) z) →
        w * r ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
          (Riemannian.ball (S.metric S.finish) x r) →
        ∀ y ∈ Riemannian.ball (S.metric S.finish) x (A * r),
          Riemannian.Global.scal (S.metric S.finish) y ≤ K₂ / r ^ 2)
    (hentropy : ∃ C : ℝ, ∀ k D, ∃ μg Λ ρ R₀ T₀ δ₀ : ℝ, 1 ≤ ρ ∧ ρ ^ 3 ≤ 2 ∧ 0 ≤ R₀ ∧ 0 < δ₀ ∧
      ∀ E, ∃ DΘ h₀ : ℝ, 0 < h₀ ∧
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → Base k D E P S H →
        P.T ≤ T₀ ∧ S.finish ≤ T₀ ∧ Real.exp 4 ≤ P.Θ ∧ P.Θ ≤ DΘ / P.h ^ 2 ∧
        HasHornCoordinates.{u} P C Λ ρ R₀ T₀ ∧
        (∃ cN, S.start < cN ∧ H.CanonicalBefore P cN) ∧
        H.ForallTimes fun A s => ∀ τ ∈ Ioc 0 T₀, A.EntropyGe s τ μg) :
    ∀ c : ℕ → ℝ, (∀ j, 0 < c j ∧ c j ≤ 1) → ∀ k, ∃ ε > 0, ∀ D d, 0 < d →
      ∃ δ₀ > 0, ∀ E, ∃ h₀ > 0,
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → H.CapsNonneg → H.first.HasScalBound d 0 →
        Base k D E P S H → d ≤ ε * S.finish →
        H.volumeAt (S.finish / 2) * (S.finish / 2 + d) ^ (-(3 : ℝ) / 2) -
          S.volume S.finish * (S.finish + d) ^ (-(3 : ℝ) / 2) ≤ ε →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier], ∀ j ≤ k, ∀ x,
        ¬IsThinAt (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) j x →
        CurvatureMemOn (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹)
          (Riemannian.ball (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) x (c j))
          (Ici (-(c j ^ 2)⁻¹)) →
        IsHyperbolicNear (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) k x := by
  intro c hc k
  obtain ⟨σ, κ, hσ, hκ, hnc⟩ := exists_le_volume_ball_of_thick Base hL7 hentropy c hc k
  obtain ⟨rbar, τ, B, θ, hrbar, hτ, hθ, hfirst⟩ := hL7 κ hκ
  obtain ⟨A, hA, hstep⟩ := exists_double_step.{u} hσ hκ hrbar hτ B
  obtain ⟨rbar', K₂, hrbar', hrel⟩ := hL5 κ A hκ hA
  obtain ⟨ρmax, ⟨hρmax, hρmax5⟩, hstep⟩ := hstep hrbar' K₂
  choose rb τb Bb θb hrb hτb hθb hbase using fun j : ℕ => hL7 (1 / (j + 1)) (by positivity)
  choose ρj hρj lj hlj hball₀ using fun j =>
    exists_first_ball.{u} (hrb j) (hτb j) (hc j).1 (hc j).2 (Bb j) j
  obtain ⟨ρb, hρb, hρble⟩ := exists_pos_forall_le ρj hρj k
  set ρ := min ρmax ρb
  have hρ : 0 < ρ := lt_min hρmax hρb
  have hρ5 : ρ ≤ 1 / 5 := (min_le_left _ _).trans hρmax5
  obtain ⟨ε, hε, l, hl, hstep⟩ := hstep ρ ⟨hρ, min_le_left _ _⟩ k
  refine ⟨min ε 1, lt_min hε one_pos, fun D d hd => ?_⟩
  obtain ⟨δn, hδn, hnc⟩ := hnc D d hd
  obtain ⟨δf, hδf, hfirst⟩ := hfirst k D
  obtain ⟨δr, hδr, hrel⟩ := hrel k D
  choose δb hδb hbase using fun j => hbase j k D
  obtain ⟨δB, hδB, hδBle⟩ := exists_pos_forall_le δb hδb k
  refine ⟨min (min δn δf) (min δr δB), lt_min (lt_min hδn hδf) (lt_min hδr hδB), fun E => ?_⟩
  obtain ⟨hn, hhn, hnc⟩ := hnc E
  obtain ⟨hf, hhf, hfirst⟩ := hfirst E
  obtain ⟨hr, hhr, θ', hθ', hrel⟩ := hrel E
  choose hb hhb hbase using fun j => hbase j E
  obtain ⟨hB, hhB, hhBle⟩ := exists_pos_forall_le
    (fun j => min (hb j) (θb j * (lj j * √d) / 2)) (fun j => lt_min (hhb j)
      (half_pos (mul_pos (hθb j) (mul_pos (hlj j) (Real.sqrt_pos.2 hd))))) k
  refine ⟨min (min hn hf) (min hr (min hB (min θ θ' * (l * √d) / 2))),
    lt_min (lt_min hhn hhf) (lt_min hhr (lt_min hhB (by positivity))), ?_⟩
  intro P S H hδ hδle hh hhle hbo hcaps h0 hBase hdt hdrop _ _ j hj x hx hcurv
  simp only [le_min_iff] at hδle hhle
  obtain ⟨⟨hδ1, hδ2⟩, hδ3, hδ4⟩ := hδle
  obtain ⟨⟨hh1, hh2⟩, hh3, hh4, hh5⟩ := hhle
  set t := S.finish
  have ht0 : 0 ≤ t := hbo.isValid.start_nonneg.trans S.start_lt_finish.le
  have hdt1 : d ≤ t := hdt.trans (mul_le_of_le_one_left ht0 (min_le_right _ _))
  have hdtε : d ≤ ε * t := hdt.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht0)
  have ht : 0 < t := hd.trans_le hdt1
  -- no cap is near at the radii that are a definite multiple of `√t`
  have hnocap : ∀ {θ₀ l₀ r : ℝ}, 0 < θ₀ → 0 < l₀ → P.h ≤ θ₀ * (l₀ * √d) / 2 → l₀ * √t ≤ r →
      0 < r ∧ P.h < θ₀ * r := fun {θ₀ l₀ r} hθ₀ hl₀ hle hlr => by
    refine ⟨(mul_pos hl₀ (Real.sqrt_pos.2 ht)).trans_le hlr, hle.trans_lt ?_⟩
    have h1 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdt1) hl₀.le).trans hlr) hθ₀.le
    have h2 : 0 < θ₀ * (l₀ * √d) := mul_pos hθ₀ (mul_pos hl₀ (Real.sqrt_pos.2 hd))
    linarith
  have hθle : ∀ {θ₀}, min θ θ' ≤ θ₀ → P.h ≤ θ₀ * (l * √d) / 2 := fun {θ₀} h =>
    hh5.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) two_pos.le)
  refine isHyperbolicNear_of_double ht hd hdt1 hρ hρ5 (fun z hz => ?_) ?_
  · refine hstep hbo hcaps hd h0 hdtε (hdrop.trans (min_le_left _ _)) ?_ ?_ z fun y hy => ?_
    · exact fun y r hlr => hfirst P S H hδ hδ2 hh hh2 hbo hBase y r
        (hnocap hθ hl (hθle (min_le_left _ _)) hlr).1 (hnocap hθ hl (hθle (min_le_left _ _)) hlr).2
    · exact fun y r hlr => hrel P S H hδ hδ3 hh hh3 hbo hBase y r
        (hnocap hθ' hl (hθle (min_le_right _ _)) hlr).1
        (hnocap hθ' hl (hθle (min_le_right _ _)) hlr).2
    · refine hnc P S H hδ hδ1 hh hh1 hbo hBase hdt1 j hj x hx hcurv y ?_
      have hρt := mul_le_mul_of_nonneg_right hρ5 (Real.sqrt_nonneg t)
      exact Riemannian.ball_subset_ball _ x (by linarith [Real.sqrt_nonneg t])
        (Riemannian.ball_subset_ball_add _ hz (by positivity) (by positivity) hy)
  · have hhj := hh4.trans (hhBle j hj)
    rw [le_min_iff] at hhj
    exact hball₀ j ρ ⟨hρ, (min_le_right _ _).trans (hρble j hj)⟩ hd hdt1
      (fun y r hlr => hbase j P S H hδ (hδ4.trans (hδBle j hj)) hh hhj.1 hbo hBase y r
        (hnocap (hθb j) (hlj j) hhj.2 hlr).1 (hnocap (hθb j) (hlj j) hhj.2 hlr).2) x hx hcurv

end Geometrisation
