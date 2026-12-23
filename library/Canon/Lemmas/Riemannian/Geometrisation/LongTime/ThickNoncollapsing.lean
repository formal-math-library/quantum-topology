/-
Non-collapsing at a bounded normalised distance from the thick points of a history.
-/
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.Rescaling
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.RelativeVolume
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.SolutionBase
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickBallBound
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickBound
import Canon.Lemmas.Riemannian.Surgery.Existence.DerivativesBack
import Canon.Lemmas.Riemannian.VolumeComparison.Component

/-!
# Non-collapsing near the thick part

At a late time `t` let `x` be a point of the normalised last metric of a history that is not thin
at a level `j ≤ k`, with curvature at least `-c⁻²` on its ball of radius `c = c j`.  A ball of
radius a definite small multiple of `√t` about `x` then has definite volume and, by parabolic
control, bounded derivatives of the curvature backwards in time, so every ball at distance a
bounded multiple of `√t` from `x`, of radius a small multiple of `√t`, on which `|Rm|` is at most
the inverse square of the radius has volume at least a definite multiple of the cube of its
radius.

* `Geometrisation.exists_le_volume_ball_of_thick`: the bound, with constants of the level alone.
* `Geometrisation.exists_entropyData`: the entropy data of the solutions on a horizon.

Route: the local entropy across surgeries in place of the reduced volume.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff
open Riemannian Riemannian.Surgery
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Geometrisation

universe u

section Static

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- A lower bound of the curvature of the metric divided by `s²` is one of the metric. -/
private theorem curvatureMemOn_of_rescaled {s a : ℝ} (hs : 0 < s) {S : Set M}
    (h : CurvatureMemOn (scaleMetric g (s⁻¹ ^ 2)) S (Ici a)) :
    CurvatureMemOn g S (Ici (a / s ^ 2)) := fun y hy e he hye u v huv => by
  have hc : 0 < s⁻¹ ^ 2 := by positivity
  have h1 := mem_Ici.1 (h y hy e he hye u v huv)
  rw [show chartMetric (scaleMetric g (s⁻¹ ^ 2)).inner e =
      fun z => s⁻¹ ^ 2 • chartMetric g.inner e z from funext (chartMetric_scaleMetric hc e),
    (isMetricOn_chartMetric g he).sectionalCurvature_smul (e.map_source hye) hc,
    inv_pow, inv_inv] at h1
  rwa [mem_Ici, div_le_iff₀' (by positivity)]

variable [MeasurableSpace M] [BorelSpace M]

/-- A point that is not thin has definite volume around it at the scale of the curvature. -/
theorem controlled_ball_of_not_isThinAt {j : ℕ} {x : M} {L c : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hc1 : c ≤ 1) (hx : ¬ IsThinAt (scaleMetric g (L⁻¹ ^ 2)) j x)
    (hcurv : CurvatureMemOn (scaleMetric g (L⁻¹ ^ 2))
      (Riemannian.ball (scaleMetric g (L⁻¹ ^ 2)) x c) (Ici (-(c ^ 2)⁻¹))) :
    CurvatureMemOn g (Riemannian.ball g x (L * c)) (Ici (-((L * c) ^ 2)⁻¹)) ∧
      (L * c) ^ 3 / (j + 1) ≤ (Riemannian.volumeMeasure g).real (Riemannian.ball g x (L * c)) := by
  constructor
  · have h := curvatureMemOn_of_rescaled hL hcurv
    rw [ball_rescaled hL] at h
    rwa [show -((L * c) ^ 2)⁻¹ = -(c ^ 2)⁻¹ / L ^ 2 by rw [mul_pow, mul_inv]; ring]
  · have h := (lt_volume_of_not_isThinAt hx hc hc1 hcurv).le
    rw [ball_rescaled hL, volumeMeasure_scaleMetric (by positivity), measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal (by positivity), Real.sqrt_sq (inv_nonneg.2 hL.le), inv_pow,
      le_inv_mul_iff₀ (by positivity)] at h
    exact le_trans (le_of_eq (by ring)) h

/-- The volumes of the concentric balls inside a ball of radius `r` with curvature `≥ -r⁻²`. -/
private theorem mul_le_volume_ball [T2Space M] [CompactSpace M] {x : M} {r w t : ℝ} (hr : 0 < r)
    (h : CurvatureMemOn g (Riemannian.ball g x r) (Ici (-(r ^ 2)⁻¹)))
    (hv : w * r ^ 3 ≤ (Riemannian.volumeMeasure g).real (Riemannian.ball g x r))
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    w / (6 * Real.exp 2) ^ 3 * (t * r) ^ 3 ≤
      (Riemannian.volumeMeasure g).real (Riemannian.ball g x (t * r)) := by
  have := isFiniteMeasure_volumeMeasure g
  simp only [measureReal_def] at hv ⊢
  have h0 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
    (volumeMeasure_ball_le_of_sectional_ge_of_compactSpace g (k := (r ^ 2)⁻¹) (by positivity)
      (fun e he y hy hye u v huv => by
        have h2 := mem_Ici.1 (h _ hye e he (e.map_target hy) u v huv)
        rwa [e.right_inv hy] at h2) ht)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (div_nonneg (by positivity) ht.1.le)] at h0
  have h1 := hv.trans h0
  have hk : 2 * (r ^ 2)⁻¹ * r ^ 2 = 2 := by field_simp
  rw [hk, div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht.1 3)] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end Static

variable {Data Aux : Type*}

/-- **Non-collapsing near the thick part.** Let the histories with the property `Base k D`, with
small quality and scale of surgery, have control without caps above a multiple of the scale of
surgery (`hL7`) and what the local entropy bound across surgeries needs, with one constant of the
horns (`hentropy`).  Then, for radii `c j` and a level `k`, there are `σ` and `κ` such that near a
point that is not thin at a level `j ≤ k` the balls of radius `≤ σ √t` of bounded curvature have
volume at least `κ` times the cube of the radius. -/
theorem exists_le_volume_ball_of_thick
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
    (hentropy : ∃ C : ℝ, ∀ k D, ∃ μg Λ ρ R₀ T₀ δ₀ : ℝ, 1 ≤ ρ ∧ ρ ^ 3 ≤ 2 ∧ 0 ≤ R₀ ∧ 0 < δ₀ ∧
      ∀ E, ∃ DΘ h₀ : ℝ, 0 < h₀ ∧
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → Base k D E P S H →
        P.T ≤ T₀ ∧ S.finish ≤ T₀ ∧ Real.exp 4 ≤ P.Θ ∧ P.Θ ≤ DΘ / P.h ^ 2 ∧
        HasHornCoordinates.{u} P C Λ ρ R₀ T₀ ∧
        (∃ cN, S.start < cN ∧ H.CanonicalBefore P cN) ∧
        H.ForallTimes fun A s => ∀ τ ∈ Ioc 0 T₀, A.EntropyGe s τ μg) :
    ∀ c : ℕ → ℝ, (∀ j, 0 < c j ∧ c j ≤ 1) → ∀ k : ℕ, ∃ σ κ : ℝ, 0 < σ ∧ 0 < κ ∧
      ∀ D d, 0 < d → ∃ δ₀ > 0, ∀ E, ∃ h₀ > 0,
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → Base k D E P S H → d ≤ S.finish →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier], ∀ j ≤ k, ∀ x,
        ¬IsThinAt (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) j x →
        CurvatureMemOn (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹)
          (Riemannian.ball (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) x (c j))
          (Ici (-(c j ^ 2)⁻¹)) →
        ∀ y ∈ Riemannian.ball (S.metric S.finish) x (3 * (k + 2) * √S.finish),
        ∀ s, 0 < s → s ≤ σ * √S.finish →
          (∀ p ∈ Riemannian.ball (S.metric S.finish) y s,
            curvatureNorm (S.metric S.finish) p ≤ (s ^ 2)⁻¹) →
          κ * s ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
            (Riemannian.ball (S.metric S.finish) y s) := by
  intro c hc k
  obtain ⟨C, hdata⟩ := hentropy
  obtain ⟨c₀, hc₀, δ₁, hδ₁, hnear⟩ := History.exists_le_volume_ball_near.{u}
  set w := 1 / ((k : ℝ) + 1) / (6 * Real.exp 2) ^ 3 with hw
  have hw0 : 0 < w := by positivity
  obtain ⟨rbar, τ, B, θ, hrbar, hτ, hθ, hfirst⟩ := hL7 w hw0
  choose δ₇ hδ₇ h₇ hh₇ h7 using hfirst
  obtain ⟨Cd, hCd⟩ := History.exists_derivSq_family_le.{u} (τ := 144 * τ) (B := max B 1 / 144)
    (by positivity) (by positivity)
  set Bm : ℕ → ℝ := fun m => Cd m * 12 ^ (4 + 2 * m)
  set rr := min (1 / 48) (c₀ / (|Bm 0| + 1))
  have hrr : 0 < rr := lt_min (by norm_num) (by positivity)
  have hrr1 : rr ≤ 1 / 48 := min_le_left _ _
  have hBm : Bm 0 * rr ^ 4 ≤ c₀ := by
    have h1 : rr * (|Bm 0| + 1) ≤ c₀ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith [mul_le_mul (le_abs_self (Bm 0))
      (pow_le_of_le_one hrr.le (hrr1.trans (by norm_num)) (by norm_num : (4 : ℕ) ≠ 0))
      (pow_nonneg hrr.le 4) (abs_nonneg _)]
  obtain ⟨cm, hcm, hcmle⟩ : ∃ cm > 0, ∀ j ≤ k, cm ≤ c j :=
    ⟨(Finset.range (k + 1)).inf' Finset.nonempty_range_add_one c,
      (Finset.lt_inf'_iff _).2 fun j _ => (hc j).1,
      fun j hj => Finset.inf'_le c (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩
  set a := min (1 / 6) (min (rbar / 3) (1 / (3 * (τ + 1))))
  have ha : 0 < a := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ha6 : a ≤ 1 / 6 := min_le_left _ _
  have har : a ≤ rbar / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have haτ : 3 * a * (τ + 1) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity)).1
      ((min_le_right (1 / 6 : ℝ) _).trans (min_le_right _ _) : a ≤ 1 / (3 * (τ + 1)))
    linarith
  obtain ⟨κ, hκ, hκ'⟩ := hnear (v := w / (6 * Real.exp 2) ^ 3 * (rr / 8) ^ 3) (τ := τ / 2) Bm hrr
    (hrr1.trans (by norm_num)) (by positivity) (by positivity) hBm
    ((3 * (k + 2) + 1) / (2 * a * cm)) C
  refine ⟨min 1 (2 * a * cm), κ, lt_min one_pos (by positivity), hκ, fun D d hd => ?_⟩
  obtain ⟨μg, Λ, ρ, R₀, T₀, δ₂, hρ, hρ3, hR₀, hδ₂, hdata⟩ := hdata k D
  refine ⟨min δ₁ (min δ₂ (δ₇ k D)), lt_min hδ₁ (lt_min hδ₂ (hδ₇ k D)), fun E => ?_⟩
  obtain ⟨DΘ, h₂, hh₂, hbase⟩ := hdata E
  set rmin := 2 * a * cm * √d
  have hrmin : 0 < rmin := by positivity
  obtain ⟨θ₀, hθ₀, hκ'⟩ := hκ' √(T₀ / 2) μg Λ ρ R₀ DΘ hρ hρ3 hR₀
  refine ⟨min (min (θ₀ * rmin) (θ * rmin / 2)) (min h₂ (h₇ k D E)),
    lt_min (lt_min (by positivity) (by positivity)) (lt_min hh₂ (hh₇ k D E)),
    fun P S H hδ hδle hh hhle hbo hB hdt _ _ j hj x hx hcurv y hy s hs hsσ hRm => ?_⟩
  simp only [le_min_iff] at hδle hhle
  obtain ⟨hT, hfT, hΘ, hΘD, hhorn, ⟨cN, hcN, hCN⟩, hglob⟩ :=
    hbase P S H hδ hδle.2.1 hh hhle.2.1 hbo hB
  have ht : 0 < S.finish := hd.trans_le hdt
  set L := √(4 * (S.finish + d)) with hL'
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  have hL2 : 2 * √S.finish ≤ L := by
    rw [hL', Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by norm_num]
    gcongr
    linarith
  have hL3 : L ≤ 3 * √S.finish := by
    rw [show (3 : ℝ) = √9 by norm_num, hL', ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs2 : (4 * (S.finish + d))⁻¹ = L⁻¹ ^ 2 := by
    rw [inv_pow, hL', Real.sq_sqrt (by positivity)]
  rw [hs2] at hx hcurv
  obtain ⟨hsec, hvol⟩ := controlled_ball_of_not_isThinAt hL (hc j).1 (hc j).2 hx hcurv
  set r := a * (L * c j) with hr'
  have hcj := (hc j).1
  have hr : 0 < r := by positivity
  have hrlo : 2 * a * cm * √S.finish ≤ r := by
    rw [hr']
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul hL2 (hcmle j hj) hcm.le hL.le) ha.le]
  have hrhi : r ≤ 3 * a * √S.finish := by
    rw [hr']
    linarith [mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hL.le (hc j).2).trans hL3) ha.le]
  have hrτ : (1 + τ) * r ^ 2 ≤ S.finish := by
    have h1 := pow_le_pow_left₀ hr.le hrhi 2
    rw [mul_pow (3 * a), Real.sq_sqrt ht.le] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_of_le_one_left ht.le ?_
    calc (1 + τ) * (3 * a) ^ 2 = 3 * a * (τ + 1) * (3 * a) := by ring
      _ ≤ 1 * (3 * a) := mul_le_mul_of_nonneg_right haτ (by positivity)
      _ ≤ 1 := by linarith
  have hsec' : CurvatureMemOn (S.metric S.finish) (Riemannian.ball (S.metric S.finish) x r)
      (Ici (-(r ^ 2)⁻¹)) :=
    hsec.ball_of_le hr (mul_le_of_le_one_left (by positivity) (by linarith))
  have hwr : w * r ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
      (Riemannian.ball (S.metric S.finish) x r) := by
    refine mul_le_volume_ball (by positivity) hsec (le_trans ?_ hvol) ⟨ha, by linarith⟩
    rw [one_div_mul_eq_div]
    gcongr
  have hback := h7 k D E P S H hδ hδle.2.2 hh hhle.2.2 hbo hB x r hr ?_ ?_ hsec' hwr
  rotate_left
  · refine hhle.1.2.trans_lt (lt_of_lt_of_le (half_lt_self (by positivity)) ?_)
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hrlo) hθ.le
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdt) (by positivity)
  · exact hrhi.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have hder := hCd hbo x (r := r / 12) (by positivity) (by linarith [sq_nonneg r]) ?_
    fun z hz => ?_
  rotate_left
  · linarith [mul_le_mul_of_nonneg_right (le_max_right B 1)
      (show 0 ≤ 1 + (S.finish - τ * r ^ 2) by linarith [sq_nonneg r]), sq_nonneg r]
  · rw [show S.finish - 144 * τ * (r / 12) ^ 2 = S.finish - τ * r ^ 2 by ring]
    refine (hback z hz).mono fun u _ => ?_
    rw [show max B 1 / 144 / (r / 12) ^ 2 = max B 1 / r ^ 2 by field_simp; norm_num]
    gcongr
    exact le_max_left _ _
  have hfin : Riemannian.volumeMeasure (S.metric S.finish)
      (Riemannian.ball (S.metric S.finish) x (rr * r / 8)) ≠ ⊤ :=
    have := isFiniteMeasure_volumeMeasure (S.metric S.finish)
    measure_ne_top _ _
  refine hκ' hh hδ hδle.1 hΘ hΘD ?_ hbo hCN hcN ?_ S.finish
    (right_mem_Icc.2 S.start_lt_finish.le) r ⟨hr, ?_⟩ ?_ x ?_ (fun z hz => ?_)
    (fun φ W hW hφ hφi hφm m u hu z hz => ?_) y s hs ?_ ?_ hRm
  · rwa [Real.sq_sqrt (by linarith), mul_div_cancel₀ _ two_ne_zero]
  · rwa [Real.sq_sqrt (by linarith), mul_div_cancel₀ _ two_ne_zero]
  · refine Real.le_sqrt_of_sq_le ?_
    have h1 := pow_le_pow_left₀ hr.le (hrhi.trans (mul_le_mul_of_nonneg_right
      (show 3 * a ≤ 1 / 2 by linarith) (Real.sqrt_nonneg _))) 2
    rw [mul_pow (1 / 2 : ℝ), Real.sq_sqrt ht.le] at h1
    linarith
  · exact hhle.1.1.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdt) (by positivity)).trans hrlo) hθ₀.le)
  · rw [ENNReal.ofReal_le_iff_le_toReal hfin]
    refine le_trans (le_of_eq (by ring)) ((mul_le_volume_ball hr hsec' hwr
      (t := rr / 8) ⟨by positivity, by linarith⟩).trans ?_)
    rw [div_mul_eq_mul_div rr 8 r]
    rfl
  · exact History.IsUnscathed.mono (by linarith [mul_pos hτ (pow_pos hr 2)]) (hback z
      (Riemannian.ball_subset_ball _ x
        (by linarith [mul_le_mul_of_nonneg_right hrr1 hr.le]) hz)).isUnscathed
  · have h := hder φ W hW hφ hφi (hφm.mono_right (Riemannian.ball_subset_ball _ x
      (by linarith [mul_le_mul_of_nonneg_right hrr1 hr.le]))) u
      ⟨by linarith [hu.1], hu.2⟩ z hz m
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    simp only [Bm, div_pow, inv_div, ← pow_mul]
    field_simp
    ring_nf
  · exact (hsσ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))).trans
      hrlo
  · refine (ball_subset_ball_add (S.metric S.finish) hy (by positivity) hs.le).trans
      (Riemannian.ball_subset_ball _ x ?_)
    have h1 : s ≤ √S.finish := hsσ.trans
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) (min_le_left _ _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hrlo (by positivity))
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    linarith

/-- The solutions on a horizon carry what the local entropy bound across surgeries needs. -/
theorem exists_entropyData (ε C₀ : ℝ) : ∃ C : ℝ, ∀ (_ : ℕ) (D : HorizonData),
    ∃ μg Λ ρ R₀ T₀ δ₀ : ℝ, 1 ≤ ρ ∧ ρ ^ 3 ≤ 2 ∧ 0 ≤ R₀ ∧ 0 < δ₀ ∧
      ∀ E : ℝ, ∃ DΘ h₀ : ℝ, 0 < h₀ ∧
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → IsHorizonSolution.{u} ε C₀ D E P S H →
        P.T ≤ T₀ ∧ S.finish ≤ T₀ ∧ Real.exp 4 ≤ P.Θ ∧ P.Θ ≤ DΘ / P.h ^ 2 ∧
        HasHornCoordinates.{u} P C Λ ρ R₀ T₀ ∧
        (∃ cN, S.start < cN ∧ H.CanonicalBefore P cN) ∧
        H.ForallTimes fun A s => ∀ τ ∈ Ioc 0 T₀, A.EntropyGe s τ μg :=
  ⟨C₀, fun _ D => ⟨D.μ, D.Λ, D.ρ, D.R₀, D.T, 1, D.one_le_ρ, D.pow_ρ_le, D.R₀_nonneg, one_pos,
    fun E => ⟨E, 1, one_pos, fun _ S _ _ _ _ _ hbo h =>
      ⟨h.T_le, hbo.isValid.finish_le.trans h.T_le, h.exp_le, h.threshold_le, h.horn,
        ⟨S.finish, S.start_lt_finish, h.canonical _⟩, h.entropy⟩⟩⟩⟩

end Geometrisation
