/-
Curvature control of a history from parabolic control of balls and the bound near young caps.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CurvatureControl
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.YoungCapControl
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BallBack
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.OneBall

/-!
# Curvature control from the control of one ball

A ball of radius `r` with curvature at least `-r⁻²` and volume at least `w r³` gives the same,
with another ratio, to the balls of radius `r / 2` about the points at distance less than `r / 3`
from its centre.  Let each of these be controlled back to the time `t - τ₀ (r / 2)²` or to a
surgery at a time `s` with a cap core within `3 r / 2`, and then `r < 2 D h`.  If `t - s` is at
least `θ₁ h²`, a multiple of `r²`, the bound at the centre holds backwards for a universal
multiple of `r²`; if it is less, the cap is young and the derivatives near it are bounded.

* `Riemannian.Surgery.exists_hasCurvatureControl`: the parabolic control that
  `Geometrisation.supply_of_estimates` asks for, with no cap for `h` small against `r`.
-/

open scoped Manifold ContDiff
open Set MeasureTheory
open Geometrisation (CurvatureMemOn)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

universe u

variable {Data Aux : Type*}

/-- The ball of radius `r / 2` about a point at distance less than `r / 3` from the centre of a
ball with curvature at least `-r⁻²` and volume at least `w r³` has the same properties for its own
radius and a smaller ratio. -/
private theorem half_ball {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coord.Space 3) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Coord.Space 3)
      (fun x : M => TangentSpace (𝓡 3) x)} {x z : M} {r w : ℝ} (hr : 0 < r)
    (hK : CurvatureMemOn g (Riemannian.ball g x r) (Ici (-(r ^ 2)⁻¹)))
    (hvol : w * r ^ 3 ≤ (Riemannian.volumeMeasure g).real (Riemannian.ball g x r))
    (hz : z ∈ Riemannian.ball g x (r / 3)) :
    CurvatureMemOn g (Riemannian.ball g z (r / 2)) (Ici (-((r / 2) ^ 2)⁻¹)) ∧
      ENNReal.ofReal (w / (6 * Real.exp 2) ^ 3 / 216 * (r / 2) ^ 3) ≤
        Riemannian.volumeMeasure g (Riemannian.ball g z (r / 2)) := by
  have := Riemannian.isFiniteMeasure_volumeMeasure g
  constructor
  · intro y hy e he hye u v huv
    have hy' : y ∈ Riemannian.ball g x r := ball_subset_ball (by linarith)
      (ball_subset_ball_add g hz (by linarith) (by linarith) hy)
    refine mem_Ici.2 (le_trans (neg_le_neg ?_) (mem_Ici.1 (hK y hy' e he hye u v huv)))
    gcongr
    linarith
  · have h := ofReal_mul_pow_le_volume_ball (a := 1) (c := r / 12) hr (by positivity) (by linarith)
      (one_mul r).ge hK subset_rfl
      ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 hvol)
    refine (le_of_eq ?_).trans (h.trans (measure_mono
      ((ball_subset_ball_add g ((mem_ball_comm g).1 hz) (by linarith) (by linarith)).trans
        (ball_subset_ball (by linarith)))))
    congr 1
    rw [one_pow, mul_one, mul_one]
    ring

/-- **Parabolic control.** Let balls with a lower bound of the curvature and of the volume be
controlled at the centre back to a definite time or to a surgery with a cap near and `r < D h`
(`hball`).  Then histories with the data `Base k D E`, small quality and scale of surgery have
curvature control with constants of `w` alone, and no cap alternative for `h < θ r`. -/
theorem exists_hasCurvatureControl
    (Base : ℕ → Data → Aux → SurgeryParams → ∀ S : Stage.{u}, History S → Prop)
    (Cd rd : Data → ℝ) (hCd : ∀ D, 0 < Cd D) (hrd : ∀ D, 0 < rd D)
    (hBase : ∀ k D E (P : SurgeryParams) (S : Stage.{u}) (H : History S), Base k D E P S H →
      0 ≤ P.C ∧ P.C ≤ Cd D ∧ rd D ≤ P.r ∧ H.CanonicalBefore P S.finish)
    (hball : ∀ w : ℝ, 0 < w → ∃ rbar τ L A : ℝ, 0 < rbar ∧ 0 < τ ∧ 0 < L ∧ 0 < A ∧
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
            r < A * P.h ∧ H.valueBack (fun B u z => u = B.start ∧ CapMeets P (3 * r) B z) s x)) :
    ∀ w : ℝ, 0 < w → ∃ rbar τ B θ : ℝ, 0 < rbar ∧ 0 < τ ∧ 0 < θ ∧ ∃ K : ℕ → ℝ,
      ∀ k D, ∃ δ₀ > 0, ∀ E, ∃ h₀ > 0,
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → Base k D E P S H →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
        H.HasCurvatureControl k w rbar τ B K ∧
        ∀ (x : S.space.carrier) (r : ℝ), 0 < r → P.h < θ * r → r ≤ rbar * √S.finish →
          CurvatureMemOn (S.metric S.finish) (Riemannian.ball (S.metric S.finish) x r)
            (Ici (-(r ^ 2)⁻¹)) →
          w * r ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
            (Riemannian.ball (S.metric S.finish) x r) →
          ∀ z ∈ Riemannian.ball (S.metric S.finish) x (r / 12),
            H.ScalLEBack (S.finish - τ * r ^ 2) (fun _ => B / r ^ 2) z := by
  intro w hw
  obtain ⟨θ₁, hθ₁, hyoung⟩ := History.exists_derivSq_le_of_young_cap.{u}
  obtain ⟨rbar, τ₀, L, A, hrbar, hτ₀, hL, hA, hball⟩ :=
    hball (w / (6 * Real.exp 2) ^ 3 / 216) (by positivity)
  obtain ⟨K, hK⟩ := hyoung (3 * A) (by positivity)
  choose δb hδb hb₀ hhb hball using hball
  set τ := min (τ₀ / 8) (θ₁ / (8 * A ^ 2)) with hτdef
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  refine ⟨rbar, τ, 4 * L + L / τ, 1 / (2 * A), hrbar, hτ, by positivity,
    fun m => max (K m) 0 * (2 * A) ^ (4 + 2 * m), fun k D => ?_⟩
  obtain ⟨δy, hδy, hy₀, hhy, hK⟩ := hK (Cd D) (hCd D) (rd D) (hrd D) k
  refine ⟨min (δb k D) δy, lt_min (hδb k D) hδy, fun E =>
    ⟨min (hb₀ k D E) hy₀, lt_min (hhb k D E) hhy, ?_⟩⟩
  intro P S H hδ hδle hh hhle hbo hb _ _
  obtain ⟨hC0, hC, hr₀, hcn⟩ := hBase k D E P S H hb
  set g := S.metric S.finish
  -- each point at distance less than `r / 3` from the centre
  have hpoint : ∀ (x : S.space.carrier) (r : ℝ), 0 < r → r ≤ rbar * √S.finish →
      CurvatureMemOn g (Riemannian.ball g x r) (Ici (-(r ^ 2)⁻¹)) →
      w * r ^ 3 ≤ (Riemannian.volumeMeasure g).real (Riemannian.ball g x r) →
      ∀ z ∈ Riemannian.ball g x (r / 3),
        H.ScalLEBack (S.finish - τ * r ^ 2) (fun _ => (4 * L + L / τ) / r ^ 2) z ∨
        r < 2 * A * P.h ∧ ∃ s, s < S.finish ∧ S.finish - s ≤ θ₁ * P.h ^ 2 ∧ H.IsUnscathed s z ∧
          H.valueBack (fun B u z => u = B.start ∧ CapMeets P (3 * A * P.h) B z) s z := by
    intro x r hr hrb hsec hvol z hz
    obtain ⟨hsec', hvol'⟩ := half_ball hr hsec hvol hz
    obtain ⟨s, hs, hu, hbound, hcase⟩ :=
      hball k D E P S H hδ (hδle.trans (min_le_left _ _)) hh (hhle.trans (min_le_left _ _)) hbo hb
        z (r / 2) (by positivity) (by linarith) hsec' hvol'
    -- where the bound at the centre reaches back far enough
    have hback : 2 * (τ * r ^ 2) ≤ S.finish - s →
        H.ScalLEBack (S.finish - τ * r ^ 2) (fun _ => (4 * L + L / τ) / r ^ 2) z := fun hgap => by
      have hτr : 0 < τ * r ^ 2 := by positivity
      refine History.scalLEBack_of_forall_scalBack_le hbo (hu.mono (by linarith)) fun u hu' => ?_
      refine (hbound u ⟨by linarith [hu'.1], hu'.2⟩).trans ?_
      rw [add_div, div_div, show L / (r / 2) ^ 2 = 4 * L / r ^ 2 by ring]
      gcongr
      linarith [hu'.1]
    rcases hcase with h | ⟨hrA, hcap⟩
    · exact .inl (hback (by
        rw [h]
        nlinarith [mul_le_mul_of_nonneg_right (min_le_left (τ₀ / 8) (θ₁ / (8 * A ^ 2)))
          (sq_nonneg r)]))
    rcases le_or_gt (S.finish - s) (θ₁ * P.h ^ 2) with hyg | hold
    · refine .inr ⟨by linarith, s, hs.2, hyg, hu,
        History.valueBack_mono (fun B u z h => ⟨h.1, h.2.mono (by linarith)⟩) hcap⟩
    · refine .inl (hback (le_trans ?_ hold.le))
      have h1 : r ^ 2 ≤ (2 * A * P.h) ^ 2 := pow_le_pow_left₀ hr.le (by linarith) 2
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (min_le_right _ _) h1 (sq_nonneg r)
        (by positivity)) zero_le_two).trans_eq ?_
      field_simp
      ring
  refine ⟨fun x r hr hrb hsec hvol y hy => ?_, fun x r hr hlarge hrb hsec hvol z hz => ?_⟩
  · by_cases hall : ∀ z ∈ Riemannian.ball g y (r / 12),
        H.ScalLEBack (S.finish - τ * r ^ 2) (fun _ => (4 * L + L / τ) / r ^ 2) z
    · exact .inl hall
    push Not at hall
    obtain ⟨z, hzy, hbad⟩ := hall
    obtain ⟨hrA, s, hs, hyg, hu, hcap⟩ := (hpoint x r hr hrb hsec hvol z (ball_subset_ball
      (by linarith) (ball_subset_ball_add g hy (by linarith) (by linarith) hzy))).resolve_left hbad
    refine .inr fun m hm => (hK hδ (hδle.trans (min_le_right _ _)) hh
      (hhle.trans (min_le_right _ _)) hC0 hC hr₀ hbo hcn hs hyg hu hcap y
      (ball_subset_ball (by nlinarith) ((mem_ball_comm g).1 hzy)) m hm).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_max_left _ 0) (by positivity)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
      ← mul_pow]
    exact pow_le_pow_left₀ hr.le (by linarith) _
  · refine (hpoint x r hr hrb hsec hvol z (ball_subset_ball (by linarith) hz)).resolve_right
      fun h => ?_
    have := h.1
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)] at hlarge
    linarith

end Riemannian.Surgery
