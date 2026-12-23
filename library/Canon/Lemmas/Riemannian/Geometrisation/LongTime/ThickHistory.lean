/-
The curvature scale at the points of a history that are not thin.
-/
import Canon.Lemmas.Riemannian.Entropy.UpperBound
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.Rescaling
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CurvatureControl
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickBound
import Canon.Lemmas.Riemannian.Geometrisation.NormalisedHistory
import Canon.Lemmas.Riemannian.Surgery.Existence.PathControl

/-!
# Thick points along a history

At a late time `t` let `g / (4 (t + d))` be the normalised metric of the last stage of a history
with curvature control, and let the scalar curvature spread from a controlled ball to a ball of a
fixed multiple of its radius, with universal constants above a scale `σ` and with any constant,
small against `t / σ²`, below it.  Then at a point that is not thin at level `j` the curvature is
at least `-c⁻²` on the ball of radius `c`, with `c` depending on the constants of level `j` alone,
so (`Geometrisation.le_volume_ball_one_of_not_isThinAt`) the unit ball has volume at least
`c³ / (j + 1)`.

* `Riemannian.Surgery.History.exists_thick_radius`: the radius `c`.
* `Geometrisation.exists_thick_scales`: the radii `c j` of all levels, in the form that
  `Geometrisation.supply_almostGeometric` takes.
-/

open Set MeasureTheory
open scoped Manifold ContDiff
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery.History

universe u

/-- **The curvature scale at the points that are not thin.** The constants of curvature control
and of the relative bound at level `j` give a radius `c` such that, in the normalised metric at
every late enough time, a point that is not thin at level `j` has curvature at least `-c⁻²` on the
ball of radius `c`.  Here `a r` is the radius at which the relative bound is applied to a
controlled ball of radius `r`. -/
theorem exists_thick_radius (j : ℕ) {rbar rbar' τ B a K₂ : ℝ} (hrbar : 0 < rbar)
    (hrbar' : 0 < rbar') (ha : 0 < a) (ha' : a ≤ 1 / 12) (haτ : a ^ 2 ≤ τ)
    (haB : a ^ 2 * B ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ {S : Stage.{u}} [MeasurableSpace S.space.carrier]
      [BorelSpace S.space.carrier] (H : History S) {d σ K₃ : ℝ} {k : ℕ} {K : ℕ → ℝ},
      0 < d → d ≤ S.finish → HamiltonIvey.IsPinched (S.metric S.finish) S.finish →
      H.HasCurvatureControl k (1 / (j + 1)) rbar τ B K → 9 * √(K 0) * a ^ 2 ≤ 1 →
      -- above the scale `σ` no cap is near
      (∀ (x : S.space.carrier) (r : ℝ), 0 < r → σ < a * r → r ≤ rbar * √S.finish →
        Geometrisation.CurvatureMemOn (S.metric S.finish)
          (Riemannian.ball (S.metric S.finish) x r) (Ici (-(r ^ 2)⁻¹)) →
        r ^ 3 / (j + 1) ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
          (Riemannian.ball (S.metric S.finish) x r) →
        ∀ z ∈ Riemannian.ball (S.metric S.finish) x (r / 12),
          H.ScalLEBack (S.finish - τ * r ^ 2) (fun _ => B / r ^ 2) z) →
      -- the relative bound above the scale `σ`
      (∀ (x : S.space.carrier) (r : ℝ), 0 < r → σ < r → r ≤ rbar' * √S.finish →
        (∀ z ∈ Riemannian.ball (S.metric S.finish) x r,
          H.ScalLEBack (S.finish - r ^ 2) (fun _ => (r ^ 2)⁻¹) z) →
        r ^ 3 / (j + 1) ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
          (Riemannian.ball (S.metric S.finish) x r) →
        ∀ y ∈ Riemannian.ball (S.metric S.finish) x (2 / a * r),
          Global.scal (S.metric S.finish) y ≤ K₂ / r ^ 2) →
      -- the bound below the scale `σ`
      (∀ (x : S.space.carrier) (r : ℝ), 0 < r → r ≤ σ →
        Global.scal (S.metric S.finish) x ≤ (r ^ 2)⁻¹ →
        ∀ y ∈ Riemannian.ball (S.metric S.finish) x (2 / a * r),
          Global.scal (S.metric S.finish) y ≤ K₃ / r ^ 2) →
      σ ^ 2 * Real.exp (3 + 8 * max (K₃ / a ^ 2) 1) ≤ a ^ 2 * S.finish / 8 →
      ∀ x : S.space.carrier,
        ¬ Geometrisation.IsThinAt (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) j x →
        Geometrisation.CurvatureMemOn (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹)
          (Riemannian.ball (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) x c)
          (Ici (-(c ^ 2)⁻¹)) := by
  set E := Real.exp (3 + 8 * max (K₂ / a ^ 2) 1)
  have hE : 0 < E := Real.exp_pos _
  set c := min (min 1 (rbar / 3)) (min (rbar' / (3 * a)) (√(32 * E))⁻¹)
  have hc : 0 < c := lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨c, hc, (min_le_left _ _).trans (min_le_left _ _),
    fun {S} _ _ H {d σ K₃ k K} hd hdt hp hctrl hK hfirst hrel hnear hσ x hx => ?_⟩
  set g := S.metric S.finish
  set t := S.finish
  have ht0 : 0 < t := hd.trans_le hdt
  set L := √(4 * (t + d))
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  have hLsq : L ^ 2 = 4 * (t + d) := Real.sq_sqrt (by positivity)
  have hs : (4 * (t + d))⁻¹ = L⁻¹ ^ 2 := by rw [inv_pow, hLsq]
  have hL3 : L ≤ 3 * √t := by
    rw [show (3 : ℝ) = √(3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  set g' := scaleMetric g (4 * (t + d))⁻¹ with hg'
  have hball : ∀ z b, Riemannian.ball g' z b = Riemannian.ball g z (L * b) := fun z b => by
    rw [hg', hs, Geometrisation.ball_rescaled hL]
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  refine Geometrisation.curvatureMemOn_ball_of_not_isThinAt
    (D := fun ε => 4 * Real.exp (3 + ε⁻¹))
    (fun ε hε y => hp.curvatureMemOn_scaleMetric ht0.le hd hdt hε y) hx hc hc1 ?_
  intro ρ hρ hρc hcurv hvol
  rw [← hg'] at hcurv hvol ⊢
  set r := L * ρ with hr
  have hr0 : 0 < r := mul_pos hL hρ
  -- the controlled ball of the present metric
  have hcurv' : Geometrisation.CurvatureMemOn g (Riemannian.ball g x r) (Ici (-(r ^ 2)⁻¹)) := by
    intro y hy e he hye u v huv
    have h := mem_Ici.1 (hcurv y (by rwa [hball]) e he hye u v huv)
    rw [hg', hs, show chartMetric (scaleMetric g (L⁻¹ ^ 2)).inner e =
        fun z => L⁻¹ ^ 2 • chartMetric g.inner e z from
      funext (chartMetric_scaleMetric (by positivity) e),
      (isMetricOn_chartMetric g he).sectionalCurvature_smul (e.map_source hye) (by positivity),
      inv_pow, inv_inv] at h
    rw [mem_Ici, hr, mul_pow, mul_inv, ← mul_neg]
    exact (inv_mul_le_iff₀ (by positivity)).2 h
  have hvol' : ∀ b : ℝ, 0 < b →
      (Riemannian.volumeMeasure g').real (Riemannian.ball g' x b) =
        L⁻¹ ^ 3 * (Riemannian.volumeMeasure g).real (Riemannian.ball g x (L * b)) := fun b hb => by
    rw [hball, hg', hs, volumeMeasure_scaleMetric (by positivity), measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal (by positivity), Real.sqrt_sq (inv_nonneg.2 hL.le)]
  have hvolr : 1 / (j + 1 : ℝ) * r ^ 3 ≤
      (Riemannian.volumeMeasure g).real (Riemannian.ball g x r) := by
    have := hvol' ρ hρ ▸ hvol
    rw [inv_pow, le_inv_mul_iff₀ (by positivity)] at this
    exact le_trans (le_of_eq (by rw [hr]; ring)) this
  have hr_le : r ≤ rbar * √t := by
    have : ρ ≤ rbar / 3 := hρc.trans ((min_le_left _ _).trans (min_le_right _ _))
    nlinarith [mul_le_mul hL3 this hρ.le (by positivity)]
  have hscale : ∀ Q : ℝ, ∀ y, Global.scal g y ≤ Q / (a * r) ^ 2 →
      Global.scal g' y ≤ max (Q / a ^ 2) 1 / ρ ^ 2 := fun Q y hy => by
    rw [hg', hs, Global.scal_scaleMetric (by positivity), inv_pow, inv_inv]
    refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans ?_
    rw [show L ^ 2 * (Q / (a * r) ^ 2) = Q / a ^ 2 / ρ ^ 2 by rw [hr]; field_simp]
    gcongr
    exact le_max_left _ _
  have hdouble : ∀ y ∈ Riemannian.ball g' x (2 * ρ),
      y ∈ Riemannian.ball g x (2 / a * (a * r)) := fun y hy => by
    rw [hball] at hy
    rwa [show 2 / a * (a * r) = L * (2 * ρ) by rw [hr]; field_simp]
  have har : 0 < a * r := mul_pos ha hr0
  have hbound : ∀ Q, a ^ 2 * Q ≤ 1 → Q / r ^ 2 ≤ ((a * r) ^ 2)⁻¹ := fun Q hQ => by
    rw [show ((a * r) ^ 2)⁻¹ = (a ^ 2)⁻¹ / r ^ 2 by field_simp]
    gcongr
    rwa [← one_div, le_div_iff₀ (by positivity), mul_comm]
  rcases le_or_gt (a * r) σ with hsmall | hlarge
  · refine ⟨max (K₃ / a ^ 2) 1, lt_max_of_lt_right one_pos, ?_, fun y hy => ?_⟩
    · have h1 : (a * r) ^ 2 ≤ σ ^ 2 := by gcongr
      have h2 := (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans hσ
      rw [show (1 / (8 * max (K₃ / a ^ 2) 1))⁻¹ = 8 * max (K₃ / a ^ 2) 1 by rw [one_div, inv_inv]]
      rw [hr, mul_pow, mul_pow, hLsq] at h2
      set X := ρ ^ 2 * Real.exp (3 + 8 * max (K₃ / a ^ 2) 1) with hX
      have h3 : 4 * t * X ≤ 4 * (t + d) * X :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 : a ^ 2 * (4 * (t + d) * X) ≤ a ^ 2 * (t / 8) := by rw [hX]; linarith
      nlinarith [le_of_mul_le_mul_left (h4.trans' (mul_le_mul_of_nonneg_left h3 (sq_nonneg a)))
        (pow_pos ha 2)]
    · refine hscale _ y (hnear x _ har hsmall ?_ y (hdouble y hy))
      have hx0 : ∀ Q, Global.scal g x ≤ Q / r ^ 2 → a ^ 2 * Q ≤ 1 →
          Global.scal g x ≤ ((a * r) ^ 2)⁻¹ := fun Q h hQ => h.trans (hbound Q hQ)
      rcases hctrl x r hr0 hr_le hcurv' hvolr x (mem_ball_self g x (by positivity)) with h | h
      · exact hx0 B ((h x (mem_ball_self g x (by positivity))).scal_le (sub_le_self _
          (mul_nonneg (le_trans (sq_nonneg a) haτ) (sq_nonneg r)))) haB
      · refine hx0 (9 * √(K 0)) ?_ (by rwa [mul_comm] at hK)
        refine (le_abs_self _).trans ((Global.abs_scal_le g x).trans ?_)
        rw [Global.curvatureNorm_eq_sqrt_derivSq_zero]
        refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h 0 (Nat.zero_le _)))
          (by positivity)).trans_eq ?_
        rw [Real.sqrt_mul' _ (by positivity), show ((r : ℝ) ^ (4 + 2 * 0))⁻¹ = ((r ^ 2)⁻¹) ^ 2 by
          ring, Real.sqrt_sq (by positivity)]
        push_cast
        ring
  · refine ⟨max (K₂ / a ^ 2) 1, lt_max_of_lt_right one_pos, ?_, fun y hy => ?_⟩
    · rw [show (1 / (8 * max (K₂ / a ^ 2) 1))⁻¹ = 8 * max (K₂ / a ^ 2) 1 by rw [one_div, inv_inv]]
      have h1 : ρ ≤ (√(32 * E))⁻¹ := hρc.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := pow_le_pow_left₀ hρ.le h1 2
      rw [inv_pow, Real.sq_sqrt (by positivity), le_inv_comm₀ (by positivity) (by positivity),
        le_inv_comm₀ (by positivity) (by positivity), ← one_div,
        le_div_iff₀ (by positivity)] at h2
      linarith
    · have hz := hfirst x r hr0 hlarge hr_le hcurv' (by rwa [one_div_mul_eq_div] at hvolr)
      refine hscale _ y (hrel x _ har hlarge ?_ (fun z hzb => ?_) ?_ y (hdouble y hy))
      · have h1 : ρ ≤ rbar' / (3 * a) := hρc.trans ((min_le_right _ _).trans (min_le_left _ _))
        rw [le_div_iff₀ (by positivity)] at h1
        nlinarith [mul_le_mul_of_nonneg_left hL3 (mul_nonneg ha.le hρ.le),
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg t)]
      · refine ((hz z (Riemannian.ball_subset_ball g x (by nlinarith) hzb)).mono_time ?_).mono
          fun u _ => ?_
        · rw [mul_pow]
          nlinarith [mul_le_mul_of_nonneg_right haτ (sq_nonneg r)]
        · exact hbound B haB
      · -- the smaller ball is not collapsed since `x` is not thin
        have hρa : a * ρ ≤ ρ := mul_le_of_le_one_left hρ.le (by linarith)
        have h1 := (Geometrisation.lt_volume_of_not_isThinAt hx (mul_pos ha hρ)
          (hρa.trans (hρc.trans hc1)) (hcurv.ball_of_le (mul_pos ha hρ) hρa)).le
        rw [hvol' _ (mul_pos ha hρ), inv_pow, le_inv_mul_iff₀ (by positivity),
          show L * (a * ρ) = a * r by rw [hr]; ring] at h1
        exact le_trans (le_of_eq (by rw [hr]; ring)) h1

end Riemannian.Surgery.History

namespace Geometrisation

open Riemannian Riemannian.Surgery

universe u

/-- **The scales of the thick part.** If the histories with the property `Good k d` have at every
level `j ≤ k` curvature control and the relative bounds with the constants of that level, then
radii `c j` depending on `j` alone bound the curvature scale from below at all points that are not
thin at level `j` of the normalised metric at late times. -/
theorem exists_thick_scales
    (Good : ℕ → ℝ → SurgeryParams → ∀ S : Stage.{u}, History S → Prop)
    {rbar rbar' τ B a K₂ : ℕ → ℝ} (hrbar : ∀ j, 0 < rbar j) (hrbar' : ∀ j, 0 < rbar' j)
    (ha : ∀ j, 0 < a j ∧ a j ≤ 1 / 12) (haτ : ∀ j, a j ^ 2 ≤ τ j)
    (haB : ∀ j, a j ^ 2 * B j ≤ 1)
    (hGood : ∀ k : ℕ, ∃ ε > 0, ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S) (d : ℝ),
      0 < d → H.IsBubblingOff P → H.CapsNonneg → H.first.HasScalBound d 0 → Good k d P S H →
      d ≤ ε * S.finish → ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
      ∀ j ≤ k, ∃ (m : ℕ) (K : ℕ → ℝ) (σ K₃ : ℝ),
        H.HasCurvatureControl m (1 / (j + 1)) (rbar j) (τ j) (B j) K ∧
        9 * √(K 0) * a j ^ 2 ≤ 1 ∧
        (∀ (x : S.space.carrier) (r : ℝ), 0 < r → σ < a j * r → r ≤ rbar j * √S.finish →
          CurvatureMemOn (S.metric S.finish) (Riemannian.ball (S.metric S.finish) x r)
            (Ici (-(r ^ 2)⁻¹)) →
          r ^ 3 / (j + 1) ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
            (Riemannian.ball (S.metric S.finish) x r) →
          ∀ z ∈ Riemannian.ball (S.metric S.finish) x (r / 12),
            H.ScalLEBack (S.finish - τ j * r ^ 2) (fun _ => B j / r ^ 2) z) ∧
        (∀ (x : S.space.carrier) (r : ℝ), 0 < r → σ < r → r ≤ rbar' j * √S.finish →
          (∀ z ∈ Riemannian.ball (S.metric S.finish) x r,
            H.ScalLEBack (S.finish - r ^ 2) (fun _ => (r ^ 2)⁻¹) z) →
          r ^ 3 / (j + 1) ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
            (Riemannian.ball (S.metric S.finish) x r) →
          ∀ y ∈ Riemannian.ball (S.metric S.finish) x (2 / a j * r),
            Global.scal (S.metric S.finish) y ≤ K₂ j / r ^ 2) ∧
        (∀ (x : S.space.carrier) (r : ℝ), 0 < r → r ≤ σ →
          Global.scal (S.metric S.finish) x ≤ (r ^ 2)⁻¹ →
          ∀ y ∈ Riemannian.ball (S.metric S.finish) x (2 / a j * r),
            Global.scal (S.metric S.finish) y ≤ K₃ / r ^ 2) ∧
        σ ^ 2 * Real.exp (3 + 8 * max (K₃ / a j ^ 2) 1) ≤ a j ^ 2 * S.finish / 8) :
    ∃ c : ℕ → ℝ, (∀ j, 0 < c j ∧ c j ≤ 1) ∧
      ∀ k : ℕ, ∃ ε > 0, ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S) (d : ℝ),
      0 < d → H.IsBubblingOff P → H.CapsNonneg → H.first.HasScalBound d 0 → Good k d P S H →
      d ≤ ε * S.finish → ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
      ∀ j ≤ k, ∀ x,
        ¬IsThinAt (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) j x →
        CurvatureMemOn (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹)
          (Riemannian.ball (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) x (c j))
          (Ici (-(c j ^ 2)⁻¹)) := by
  choose c hc hc1 hcx using fun j => History.exists_thick_radius.{u} j (hrbar j) (hrbar' j)
    (ha j).1 (ha j).2 (haτ j) (haB j) (K₂ := K₂ j)
  refine ⟨c, fun j => ⟨hc j, hc1 j⟩, fun k => ?_⟩
  obtain ⟨ε, hε, h⟩ := hGood k
  refine ⟨min ε 1, lt_min hε one_pos, fun P S H d hd hbo hcaps h0 hg hdt _ _ j hj x hx => ?_⟩
  have hfin : 0 ≤ S.finish := hbo.isValid.start_nonneg.trans S.start_lt_finish.le
  obtain ⟨m, K, σ, K₃, h1, h2, h3, h4, h5, h6⟩ := h P S H d hd hbo hcaps h0 hg
    (hdt.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hfin)) j hj
  exact hcx j H hd (hdt.trans (mul_le_of_le_one_left hfin (min_le_right _ _)))
    (hbo.isValid.pinched _ (right_mem_Icc.2 S.start_lt_finish.le)) h1 h2 h3 h4 h5 h6 x hx

end Geometrisation
