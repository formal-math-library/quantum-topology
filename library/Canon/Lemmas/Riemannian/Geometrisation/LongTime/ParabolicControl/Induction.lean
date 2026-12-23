/-
Parabolic control at all scales by induction on the radius.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.EarlyTimes
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.OneBall
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.SubBall
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.VolumeStep

/-!
# Parabolic control at all scales

At a radius up to a multiple of the scale `h` of the surgeries the threshold `Θ` of the surgeries
bounds the curvature on a larger ball, by a constant of the solution; above it a sub-ball of
universal volume ratio, controlled backwards by induction on the radius, and the relative bound of
the curvature give a universal bound there.  With the control of one ball this gives at every
radius `r ≤ r̄ √t` the bound `L / r² + L / (u - s)` at the centre back to a time `s`, which is
`t - τ₀ r²` unless `r < D h` and a cap core is within `3 r` at `s`.

* `Riemannian.Surgery.exists_scalLEOnBall_of_subball`: the spatial step.
* `Riemannian.Surgery.exists_scalBack_le_of_spatial`: one volume ratio from the spatial bound.
* `Riemannian.Surgery.exists_parabolicControl`: all scales.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Filter MeasureTheory
open Geometrisation (CurvatureMemOn)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open Coord (Space)

universe u

variable {Data Aux : Type*}
  {Base : ℕ → Data → Aux → SurgeryParams → ∀ S : Stage.{u}, History S → Prop}

/-- A bound `L / r² + L / (u - s)` from `s = t - τ r²` is a bound `L (1 + 2 / τ) / r²` for half the
time. -/
private theorem scalLEBack_half {P : SurgeryParams} {S : Stage.{u}} {H : History S}
    (hH : H.IsBubblingOff P) {x : S.space.carrier} {τ L r : ℝ} (hτ : 0 < τ) (hL : 0 ≤ L)
    (hr : 0 < r) (hu : H.IsUnscathed (S.finish - τ * r ^ 2) x)
    (h : ∀ u ∈ Ioc (S.finish - τ * r ^ 2) S.finish,
      H.scalBack u x ≤ L / r ^ 2 + L / (u - (S.finish - τ * r ^ 2))) :
    H.ScalLEBack (S.finish - τ / 2 * r ^ 2) (fun _ => L * (1 + 2 / τ) / r ^ 2) x := by
  have hτr : 0 < τ * r ^ 2 := by positivity
  refine History.scalLEBack_of_forall_scalBack_le hH (hu.mono (by linarith)) fun u hu' => ?_
  have h1 := hu'.1
  refine (h u ⟨by linarith, hu'.2⟩).trans ?_
  have h2 : L / (u - (S.finish - τ * r ^ 2)) ≤ L / (τ / 2 * r ^ 2) :=
    div_le_div_of_nonneg_left hL (by positivity) (by linarith)
  calc L / r ^ 2 + L / (u - (S.finish - τ * r ^ 2)) ≤ L / r ^ 2 + L / (τ / 2 * r ^ 2) := by
        linarith
    _ = L * (1 + 2 / τ) / r ^ 2 := by field_simp

/-- **The spatial step.** Let `hrel` be the relative bound of the curvature about controlled balls.
There are a volume ratio `w₁` and for every `w'` a fraction `θ` such that parabolic control with
constants `τ₁`, `B₁` at the radii `ρ ∈ [θ r, r / 4]` and the ratio `w₁` gives `R ≤ K / r²` on the
balls of radius `8 r` about the centres of balls of radius `r` with curvature at least `-r⁻²` and
volume at least `w' r³`. -/
theorem exists_scalLEOnBall_of_subball
    (hrel : ∀ w A : ℝ, 0 < w → 0 < A → ∃ rbar K₂ : ℝ, 0 < rbar ∧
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
          Global.scal (S.metric S.finish) y ≤ K₂ / r ^ 2) :
    ∃ w₁ > 0, ∀ w', 0 < w' → ∃ θ > 0, ∀ τ₁ > (0 : ℝ), ∀ B₁ > (0 : ℝ),
      ∃ K > 0, ∃ rbar > 0, ∀ k D, ∃ δ₀ > 0, ∀ E, ∃ h₀ > 0, ∃ c > 0,
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → Base k D E P S H →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier]
        (z : S.space.carrier) (r : ℝ), 0 < r → c * P.h < r → r ≤ rbar * √S.finish →
        CurvatureMemOn (S.metric S.finish) (Riemannian.ball (S.metric S.finish) z r)
          (Ici (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w' * r ^ 3) ≤ Riemannian.volumeMeasure (S.metric S.finish)
          (Riemannian.ball (S.metric S.finish) z r) →
        (∀ p ρ, θ * r ≤ ρ → ρ ≤ r / 4 →
          CurvatureMemOn (S.metric S.finish) (Riemannian.ball (S.metric S.finish) p ρ)
            (Ici (-(ρ ^ 2)⁻¹)) →
          ENNReal.ofReal (w₁ * ρ ^ 3) ≤ Riemannian.volumeMeasure (S.metric S.finish)
            (Riemannian.ball (S.metric S.finish) p ρ) →
          H.ScalLEBack (S.finish - τ₁ * ρ ^ 2) (fun _ => B₁ / ρ ^ 2) p) →
        ScalLEOnBall (8 * r) (K / r ^ 2) S S.finish z := by
  obtain ⟨w₀, hw₀, hfat⟩ := exists_fat_subball_of_compactSpace.{u}
  set w₁ := w₀ / (6 * Real.exp (2 * 2 ^ 2) * 2) ^ 3
  set w₂ := w₀ / (6 * Real.exp (2 * 1 ^ 2) * 1) ^ 3
  refine ⟨w₁, by positivity, fun w' hw' => ?_⟩
  obtain ⟨θ, hθ, hsub⟩ := hfat w' hw'
  refine ⟨θ, hθ, fun τ₁ hτ₁ B₁ hB₁ => ?_⟩
  -- the controlled ball has the radius `a ρ`
  set a := min 1 (min √τ₁ (1 / √B₁))
  have ha : 0 < a := lt_min one_pos (lt_min (Real.sqrt_pos.2 hτ₁) (by positivity))
  have haτ : a ^ 2 ≤ τ₁ :=
    (pow_le_pow_left₀ ha.le ((min_le_right _ _).trans (min_le_left _ _)) 2).trans_eq
      (Real.sq_sqrt hτ₁.le)
  have haB : a ^ 2 * B₁ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ha.le ((min_le_right _ _).trans (min_le_right _ _)) 2) hB₁.le).trans_eq ?_
    rw [div_pow, one_pow, Real.sq_sqrt hB₁.le, one_div_mul_cancel hB₁.ne']
  obtain ⟨rbar, K₂, hrbar, h5⟩ := hrel w₂ (9 / (a * θ)) (by positivity) (by positivity)
  refine ⟨max K₂ 0 / (a * θ) ^ 2 + 1, by positivity, rbar, hrbar, fun k D => ?_⟩
  obtain ⟨δ₀, hδ₀, h5'⟩ := h5 k D
  refine ⟨δ₀, hδ₀, fun E => ?_⟩
  obtain ⟨h₀, hh₀, θr, hθr, h5'⟩ := h5' E
  refine ⟨h₀, hh₀, 1 / (θr * a * θ), by positivity, fun P S H hδ hδle hh hhle hH hgood _ _ z r hr hrc hrb hK hvol hIH => ?_⟩
  set g := S.metric S.finish
  obtain ⟨z₀, ρ, hρl, hρr, hz₀, hv₀⟩ := hsub _ g z r hr hK hvol
  have hρ : 0 < ρ := (mul_pos hθ hr).trans_le hρl
  have haρ : 0 < a * ρ := mul_pos ha hρ
  have haρρ : a * ρ ≤ ρ := mul_le_of_le_one_left hρ.le (min_le_left _ _)
  -- the curvature on the balls inside
  have hsec : ∀ p c, Riemannian.ball g p c ⊆ Riemannian.ball g z r →
      CurvatureMemOn g (Riemannian.ball g p c) (Ici (-(ρ ^ 2)⁻¹)) :=
    fun p c hpc y hy e he hye u v huv => mem_Ici.2 <| le_trans
      (neg_le_neg (inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le (by linarith) 2)))
      (hK y (hpc hy) e he hye u v huv)
  have hback : ∀ p ∈ Riemannian.ball g z₀ (a * ρ),
      H.ScalLEBack (S.finish - (a * ρ) ^ 2) (fun _ => ((a * ρ) ^ 2)⁻¹) p := by
    intro p hp
    have hpz : Riemannian.ball g p (2 * ρ) ⊆ Riemannian.ball g z r := by
      refine (ball_subset_ball_add g (ball_subset_ball_add g hz₀ (by positivity) haρ.le hp)
        (by positivity) (by positivity)).trans (ball_subset_ball ?_)
      linarith
    have hz₀p : Riemannian.ball g z₀ ρ ⊆ Riemannian.ball g p (2 * ρ) :=
      (ball_subset_ball_add g ((mem_ball_comm g).1 hp) haρ.le hρ.le).trans
        (ball_subset_ball (by linarith))
    have hvp := ofReal_mul_pow_le_volume_ball (a := 2) hρ hρ (by linarith) le_rfl
      (hsec p (2 * ρ) hpz) hz₀p hv₀
    refine ((hIH p ρ hρl hρr (hsec p ρ ((ball_subset_ball (by linarith)).trans hpz)) hvp).mono_time
      ?_).mono fun _ _ => ?_
    · rw [mul_pow]
      linarith [mul_le_mul_of_nonneg_right haτ (sq_nonneg ρ)]
    · rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_pow, one_mul,
        ← mul_assoc, mul_comm B₁]
      exact mul_le_of_le_one_left (sq_nonneg _) haB
  have hvol₂ : w₂ * (a * ρ) ^ 3 ≤
      (Riemannian.volumeMeasure g).real (Riemannian.ball g z₀ (a * ρ)) := by
    have := isFiniteMeasure_volumeMeasure g
    rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact ofReal_mul_pow_le_volume_ball (a := 1) hρ haρ haρρ (one_mul ρ).ge
      (hsec z₀ ρ ((ball_subset_ball_add g hz₀ (by positivity) hρ.le).trans
        (ball_subset_ball (by linarith)))) subset_rfl hv₀
  have hrS : a * ρ ≤ rbar * √S.finish := by linarith
  have hscale : P.h < θr * (a * ρ) := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)] at hrc
    refine hrc.trans_le (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρl ha.le) hθr.le))
    ring
  intro y hy
  refine (h5' P S H hδ hδle hh hhle hH hgood z₀ (a * ρ) haρ hscale hrS hback hvol₂ y ?_).trans ?_
  · refine ball_subset_ball ?_
      (ball_subset_ball_add g ((mem_ball_comm g).1 hz₀) (by positivity) (by positivity) hy)
    rw [show 9 / (a * θ) * (a * ρ) = 9 * (ρ / θ) by field_simp]
    linarith [(le_div_iff₀' hθ).2 hρl]
  · calc K₂ / (a * ρ) ^ 2 ≤ max K₂ 0 / (a * ρ) ^ 2 :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max K₂ 0 / (a * (θ * r)) ^ 2 :=
          div_le_div_of_nonneg_left (le_max_right _ _) (by positivity)
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hρl ha.le) 2)
      _ = max K₂ 0 / (a * θ) ^ 2 / r ^ 2 := by rw [div_div]; ring
      _ ≤ (max K₂ 0 / (a * θ) ^ 2 + 1) / r ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)

variable (hBase : ∀ k D E P, History.IsTruncationStable (Base k D E P))
  (hTheta : ∀ k D E, ∃ Λ : ℝ, ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S),
    Base k D E P S H → Real.exp 4 ≤ P.Θ ∧ P.Θ ≤ Λ / P.h ^ 2)

include hBase hTheta

/-- **One volume ratio from the spatial bound.** For `w` there are a smaller ratio `w'` and
constants `τ₀`, `L`, `D` such that, where `R ≤ K r⁻²` on the balls of radius `8 r` about the centres
of balls of ratio `w'` for `c h < r`, the centres of balls of radius `r ≤ r̄ √t` and ratio `w` are
controlled back to `t - τ₀ r²`, or to a cap within `3 r` when `r < D h`; `r̄` does not depend on
`c`. -/
theorem exists_scalBack_le_of_spatial {w : ℝ} (hw₀ : 0 < w) :
    ∃ w' τ₀ L D : ℝ, 0 < w' ∧ 0 < τ₀ ∧ 0 < L ∧ 0 < D ∧
      ∀ K₀ > (0 : ℝ), ∃ rbar > 0, τ₀ * rbar ^ 2 ≤ 1 / 2 ∧ ∀ k Dk, ∃ δ₀ > 0, ∀ E (c : ℝ),
      ∃ h₀ > 0,
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → Base k Dk E P S H →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier]
        (x : S.space.carrier) (r : ℝ), 0 < r → r ≤ rbar * √S.finish →
        (c * P.h < r → ∀ {B : Stage.{u}} {H' : History B} [MeasurableSpace B.space.carrier]
            [BorelSpace B.space.carrier], H'.IsBubblingOff P → Base k Dk E P B H' →
          B.finish ∈ Icc (S.finish - τ₀ * r ^ 2) S.finish → ∀ z : B.space.carrier,
          CurvatureMemOn (B.metric B.finish) (Riemannian.ball (B.metric B.finish) z r)
            (Ici (-(r ^ 2)⁻¹)) →
          ENNReal.ofReal (w' * r ^ 3) ≤ Riemannian.volumeMeasure (B.metric B.finish)
            (Riemannian.ball (B.metric B.finish) z r) →
          ScalLEOnBall (8 * r) (K₀ / r ^ 2) B B.finish z) →
        CurvatureMemOn (S.metric S.finish) (Riemannian.ball (S.metric S.finish) x r)
          (Ici (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ Riemannian.volumeMeasure (S.metric S.finish)
          (Riemannian.ball (S.metric S.finish) x r) →
        ∃ s ∈ Ico (S.finish - τ₀ * r ^ 2) S.finish, H.IsUnscathed s x ∧
          (∀ u ∈ Ioc s S.finish, H.scalBack u x ≤ L / r ^ 2 + L / (u - s)) ∧
          (s = S.finish - τ₀ * r ^ 2 ∨
            r < D * P.h ∧ H.valueBack (fun B u z => u = B.start ∧ CapMeets P (3 * r) B z) s x) := by
  obtain ⟨w', τ₀, L, hw', hw, hτ₀, hL, hvolume⟩ :=
    exists_volume_scalBack_le_of_not_capMeets.{u} hw₀
  obtain ⟨D, hD, δd, hδd, hone⟩ := exists_scalBack_le_of_volume_ge.{u} hw'
  refine ⟨w', τ₀, L, D, hw', hτ₀, hL, hD, fun K₀ hK₀ => ?_⟩
  obtain ⟨rb₀, hrb₀, hone₀⟩ := hone K₀ hK₀
  obtain ⟨t₁, Ke, ht₁, hearly⟩ := exists_scalLEBack_zero_of_finish_le.{u}
  set X := min (1 / (2 * τ₀)) (L / (max Ke 1 * t₁))
  have hX : 0 < X := lt_min (by positivity) (by positivity)
  set rbar := min rb₀ √X
  have hrbar : 0 < rbar := lt_min hrb₀ (Real.sqrt_pos.2 hX)
  have hrX : rbar ^ 2 ≤ X :=
    (pow_le_pow_left₀ hrbar.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hX.le)
  have hrτ : τ₀ * rbar ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hrX.trans (min_le_left _ _)) hτ₀.le).trans_eq (by field_simp)
  refine ⟨rbar, hrbar, hrτ, fun k Dk => ?_⟩
  refine ⟨δd, hδd, fun E c => ?_⟩
  obtain ⟨Λ, hΛ⟩ := hTheta k Dk E
  set K₁ := max Λ 0 * c ^ 2 + 1
  obtain ⟨rb₁, hrb₁, hone₁⟩ := hone K₁ (by positivity)
  refine ⟨rb₁ * √t₁ / (|c| + 1), by positivity, ?_⟩
  intro P S H hδ hδle hh hhle hH hgood _ _ x r hr hrb hspatial hK hvolS
  have hhc := hhle
  have ht : 0 ≤ S.finish := hH.isValid.start_nonneg.trans S.start_lt_finish.le
  have hr2 : r ^ 2 ≤ rbar ^ 2 * S.finish := by
    have := pow_le_pow_left₀ hr.le hrb 2
    rwa [mul_pow, Real.sq_sqrt ht] at this
  have hτr : τ₀ * r ^ 2 ≤ S.finish / 2 := by
    refine (mul_le_mul_of_nonneg_left hr2 hτ₀.le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hrτ ht).trans_eq (by ring)
  rcases le_or_gt S.finish t₁ with htt | htt
  · -- early times
    have hb := hearly P S H hH (hΛ P S H hgood).1 htt x
    have hτr0 : 0 < τ₀ * r ^ 2 := by positivity
    refine ⟨_, ⟨le_rfl, by linarith⟩, hb.isUnscathed.mono (by linarith), fun u hu => ?_,
      Or.inl rfl⟩
    refine (hb.scalBack_le hH ⟨by linarith [hu.1], hu.2⟩).trans
      (le_add_of_le_of_nonneg ?_ (div_nonneg hL.le (sub_nonneg.2 hu.1.le)))
    rw [le_div_iff₀ (by positivity)]
    calc Ke * r ^ 2 ≤ max Ke 1 * (rbar ^ 2 * t₁) := mul_le_mul (le_max_left _ _)
          (hr2.trans (mul_le_mul_of_nonneg_left htt (sq_nonneg _))) (sq_nonneg _) (by positivity)
      _ ≤ max Ke 1 * (L / (max Ke 1 * t₁) * t₁) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hrX.trans (min_le_right _ _)) ht₁.le) (by positivity)
      _ = L := by field_simp
  rcases lt_or_ge (c * P.h) r with hcr | hcr
  · -- above the scale
    obtain ⟨s, hs, hu, -, hb, hcase⟩ := hone₀ hδ hδle hh (hBase k Dk E P) hw hτ₀
      (fun {_ _} [_] [_] hH' _ {_ _ _} hr' _ => hvolume hH' hr') hH hgood hr
      (hrb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))) hτr
      (hspatial hcr) hK hvolS
    exact ⟨s, hs, hu, hb, hcase⟩
  -- below it the threshold bounds the curvature
  have hrb' : r ≤ rb₁ * √S.finish := by
    rw [le_div_iff₀ (by positivity)] at hhc
    calc r ≤ (|c| + 1) * P.h := hcr.trans
          (mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) hh.le)
      _ ≤ rb₁ * √t₁ := by linarith
      _ ≤ rb₁ * √S.finish := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htt.le) hrb₁.le
  obtain ⟨s, hs, hu, -, hb, hcase⟩ := hone₁ hδ hδle hh (hBase k Dk E P) hw hτ₀
      (fun {_ _} [_] [_] hH' _ {_ _ _} hr' _ => hvolume hH' hr') hH hgood hr
    hrb' hτr (fun {B H'} _ _ hH' hgood' _ z _ _ y _ => by
      refine ((hH'.isValid.scal_le _ (right_mem_Icc.2 B.start_lt_finish.le) y).trans
        (hΛ P B H' hgood').2).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : r ^ 2 ≤ (c * P.h) ^ 2 := pow_le_pow_left₀ hr.le hcr 2
      calc Λ * r ^ 2 ≤ max Λ 0 * r ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ max Λ 0 * (c * P.h) ^ 2 := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
        _ ≤ K₁ * P.h ^ 2 := by
          simp only [K₁]
          rw [mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hK hvolS
  exact ⟨s, hs, hu, hb, hcase⟩

/-- **Parabolic control at all scales.** Let `hrel` bound the curvature relative to controlled
balls of radius above a multiple of `h`, without constants of the single solution.  For every
volume ratio `w` there are then universal `r̄`, `τ`, `L` and `A` such that, for small quality and
scale of the surgeries, the centre of a ball of radius `r ≤ r̄ √t` with curvature at least `-r⁻²`
and volume at least `w r³` exists back to a time `s ≥ t - τ r²` with `R ≤ L / r² + L / (u - s)`,
where `s = t - τ r²` unless `r < A h` and a cap core is within `3 r` of it at `s`. -/
theorem exists_parabolicControl
    (hrel : ∀ w A : ℝ, 0 < w → 0 < A → ∃ rbar K₂ : ℝ, 0 < rbar ∧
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
          Global.scal (S.metric S.finish) y ≤ K₂ / r ^ 2) :
    ∀ w : ℝ, 0 < w → ∃ rbar τ L A : ℝ, 0 < rbar ∧ 0 < τ ∧ 0 < L ∧ 0 < A ∧
      ∀ k D, ∃ δ₀ > 0, ∀ E, ∃ h₀ > 0,
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → Base k D E P S H →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier]
        (x : S.space.carrier) (r : ℝ), 0 < r → r ≤ rbar * √S.finish →
        CurvatureMemOn (S.metric S.finish) (Riemannian.ball (S.metric S.finish) x r)
          (Ici (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ Riemannian.volumeMeasure (S.metric S.finish)
          (Riemannian.ball (S.metric S.finish) x r) →
        ∃ s ∈ Ico (S.finish - τ * r ^ 2) S.finish, H.IsUnscathed s x ∧
          (∀ u ∈ Ioc s S.finish, H.scalBack u x ≤ L / r ^ 2 + L / (u - s)) ∧
          (s = S.finish - τ * r ^ 2 ∨
            r < A * P.h ∧ H.valueBack (fun B u z => u = B.start ∧ CapMeets P (3 * r) B z) s x) := by
  obtain ⟨w₁, hw₁, hsub⟩ := exists_scalLEOnBall_of_subball hrel
  -- the universal volume ratio
  obtain ⟨v₁, τ₁, L₁, D₁, hv₁, hτ₁, hL₁, hD₁, hctl₁⟩ :=
    exists_scalBack_le_of_spatial hBase hTheta hw₁
  set B₁ := L₁ * (1 + 2 / τ₁)
  obtain ⟨θ₁, hθ₁, hsub₁⟩ := hsub v₁ hv₁
  obtain ⟨K₀₁, hK₀₁, rs₁, hrs₁, hsub₁'⟩ :=
    hsub₁ (τ₁ / 2) (half_pos hτ₁) B₁ (by positivity)
  obtain ⟨rc₁, hrc₁, hrcτ₁, hctl₁'⟩ := hctl₁ K₀₁ hK₀₁
  set rb := min rc₁ (rs₁ / 2)
  have hrb : 0 < rb := lt_min hrc₁ (half_pos hrs₁)
  -- the times reached from a radius keep a part of the time
  have htimes : ∀ {τ q rbar r t t' : ℝ}, 0 < τ → τ * rbar ^ 2 ≤ 1 / 2 → 0 < r → rbar ≤ q →
      r ≤ rbar * √t → 0 ≤ t → t - τ * r ^ 2 ≤ t' → r ≤ 2 * q * √t' := by
    intro τ q rbar r t t' hτ hτb hr hq hrt ht htt
    have hrbar : 0 < rbar := pos_of_mul_pos_left (hr.trans_le hrt) (Real.sqrt_nonneg _)
    have h2 : r ^ 2 ≤ rbar ^ 2 * t := by
      have := pow_le_pow_left₀ hr.le hrt 2
      rwa [mul_pow, Real.sq_sqrt ht] at this
    have h3 : t / 2 ≤ t' := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hτ.le, mul_le_mul_of_nonneg_right hτb ht]
    calc r ≤ rbar * √t := hrt
      _ ≤ q * (2 * √t') := by
        refine mul_le_mul hq ?_ (Real.sqrt_nonneg _) (hrbar.le.trans hq)
        rw [show (2 : ℝ) = √(2 ^ 2) from (Real.sqrt_sq zero_le_two).symm,
          ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by linarith)
      _ = 2 * q * √t' := by ring
  have hrbτ : τ₁ * rb ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrb.le (min_le_left _ _) 2) hτ₁.le).trans hrcτ₁
  intro w hw
  obtain ⟨v, τ, L, A, hv, hτ, hL, hA, hctl⟩ :=
    exists_scalBack_le_of_spatial hBase hTheta hw
  obtain ⟨θ, hθ, hsubw⟩ := hsub v hv
  obtain ⟨K₀, hK₀, rs, hrs, hsub'⟩ := hsubw (τ₁ / 2) (half_pos hτ₁) B₁ (by positivity)
  obtain ⟨rc, hrc, hrcτ, hctl'⟩ := hctl K₀ hK₀
  set rbar := min rc (min (rs / 2) rb)
  have hrbar : 0 < rbar := lt_min hrc (lt_min (half_pos hrs) hrb)
  have hrbarτ : τ * rbar ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrbar.le (min_le_left _ _) 2) hτ.le).trans hrcτ
  refine ⟨rbar, τ, L, A, hrbar, hτ, hL, hA, fun k D => ?_⟩
  obtain ⟨δ₁, hδ₁, hctl₁''⟩ := hctl₁' k D
  obtain ⟨δ₂, hδ₂, hsub₁''⟩ := hsub₁' k D
  obtain ⟨δ₃, hδ₃, hctl''⟩ := hctl' k D
  obtain ⟨δ₄, hδ₄, hsub''⟩ := hsub' k D
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄), fun E => ?_⟩
  obtain ⟨h₂, hh₂, cs₁, hcs₁, hsub₁''⟩ := hsub₁'' E
  obtain ⟨h₁, hh₁, hctl₁''⟩ := hctl₁'' E (max (D₁ / θ₁) cs₁)
  obtain ⟨h₄, hh₄, cs, hcs, hsub''⟩ := hsub'' E
  obtain ⟨h₃, hh₃, hctl''⟩ := hctl'' E (max (D₁ / θ) cs)
  refine ⟨min (min h₁ h₂) (min h₃ h₄), lt_min (lt_min hh₁ hh₂) (lt_min hh₃ hh₄), ?_⟩
  intro P S H hδ hδle hh hhle hH hgood _ _ x r hr hrt hK hvolS
  simp only [le_min_iff] at hδle hhle
  obtain ⟨⟨hd₁, hd₂⟩, hd₃, hd₄⟩ := hδle
  obtain ⟨⟨hk₁, hk₂⟩, hk₃, hk₄⟩ := hhle
  -- the induction on the radius for the universal ratio
  have hind : ∀ (n : ℕ) {B : Stage.{u}} {H' : History B} [MeasurableSpace B.space.carrier]
      [BorelSpace B.space.carrier], H'.IsBubblingOff P → Base k D E P B H' →
      ∀ (z : B.space.carrier) (ρ : ℝ), 0 < ρ → D₁ * P.h ≤ ρ →
      ρ ≤ 2 ^ n * (max (D₁ / θ₁) cs₁ * P.h) →
      ρ ≤ rb * √B.finish →
      CurvatureMemOn (B.metric B.finish) (Riemannian.ball (B.metric B.finish) z ρ)
        (Ici (-(ρ ^ 2)⁻¹)) →
      ENNReal.ofReal (w₁ * ρ ^ 3) ≤ Riemannian.volumeMeasure (B.metric B.finish)
        (Riemannian.ball (B.metric B.finish) z ρ) →
      H'.ScalLEBack (B.finish - τ₁ / 2 * ρ ^ 2) (fun _ => B₁ / ρ ^ 2) z := by
    intro n
    induction n with
    | zero =>
      intro B H' _ _ hH' hgood' z ρ hρ hρh hρn hρt hK' hv'
      obtain ⟨s, -, hu, hb, rfl | ⟨hlt, -⟩⟩ := hctl₁'' P B H' hδ hd₁ hh hk₁ hH' hgood' z ρ hρ
        (hρt.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)))
        (fun hlt => absurd hρn (by rw [pow_zero, one_mul]; exact hlt.not_ge)) hK' hv'
      · exact scalLEBack_half hH' hτ₁ hL₁.le hρ hu hb
      · exact absurd hρh hlt.not_ge
    | succ n ih =>
      intro B H' _ _ hH' hgood' z ρ hρ hρh hρn hρt hK' hv'
      have ht : 0 ≤ B.finish := hH'.isValid.start_nonneg.trans B.start_lt_finish.le
      obtain ⟨s, -, hu, hb, rfl | ⟨hlt, -⟩⟩ := hctl₁'' P B H' hδ hd₁ hh hk₁ hH' hgood' z ρ hρ
        (hρt.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)))
        (fun hbig {A H''} _ _ hH'' hgood'' htA q hKq hvq => by
          refine hsub₁'' P A H'' hδ hd₂ hh hk₂ hH'' hgood'' q ρ hρ
            ((mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le).trans_lt hbig) ?_ hKq hvq
            fun p σ hσl hσu hKp hvp => ih hH'' hgood'' p σ ?_ ?_ ?_ ?_ hKp hvp
          · refine (htimes hτ₁ hrbτ hρ (min_le_right _ _) hρt ht htA.1).trans_eq ?_
            ring
          · exact (mul_pos hθ₁ hρ).trans_le hσl
          · refine le_trans ?_ hσl
            have h1 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le).trans_lt hbig
            rw [div_mul_eq_mul_div, div_lt_iff₀' hθ₁] at h1
            exact h1.le
          · rw [pow_succ] at hρn
            linarith
          · have := htimes hτ₁ hrbτ hρ le_rfl hρt ht htA.1
            linarith [mul_nonneg hrb.le (Real.sqrt_nonneg A.finish)]) hK' hv'
      · exact scalLEBack_half hH' hτ₁ hL₁.le hρ hu hb
      · exact absurd hρh hlt.not_ge
  have ht : 0 ≤ S.finish := hH.isValid.start_nonneg.trans S.start_lt_finish.le
  refine hctl'' P S H hδ hd₃ hh hk₃ hH hgood x r hr
    (hrt.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)))
    (fun hbig {B H'} _ _ hH' hgood' htB z hKz hvz => ?_) hK
    hvolS
  refine hsub'' P B H' hδ hd₄ hh hk₄ hH' hgood' z r hr
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le).trans_lt hbig) ?_ hKz hvz
    fun p ρ hρl hρu hKp hvp => ?_
  · refine (htimes hτ hrbarτ hr ((min_le_right _ _).trans (min_le_left _ _)) hrt ht htB.1).trans_eq
      ?_
    ring
  have hρ : 0 < ρ := (mul_pos hθ hr).trans_le hρl
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ρ / (max (D₁ / θ₁) cs₁ * P.h)) one_lt_two
  refine hind n hH' hgood' p ρ hρ (le_trans ?_ hρl) ((div_lt_iff₀ (by positivity)).1 hn).le ?_
    hKp hvp
  · have h1 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le).trans_lt hbig
    rw [div_mul_eq_mul_div, div_lt_iff₀' hθ] at h1
    exact h1.le
  · have := htimes hτ hrbarτ hr ((min_le_right _ _).trans (min_le_right _ _)) hrt ht htB.1
    linarith [mul_nonneg hrb.le (Real.sqrt_nonneg B.finish)]

end Riemannian.Surgery
