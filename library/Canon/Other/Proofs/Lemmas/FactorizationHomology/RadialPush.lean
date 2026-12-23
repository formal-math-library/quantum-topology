import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Mathlib.Analysis.Complex.Basic

/-!
# Pushing the punctured disc away from its centre

For `0 ≤ t ≤ 1` the radial map which sends the radius `r ≤ 3/4` to `3t/8 + r (1 - t/2)` and fixes
larger radii is an embedding of the punctured plane into itself, the identity at `t = 0`, whose
image at `t = 1` stays at distance more than `3/8` from the origin, and it preserves orientation.

## Main definitions

* `Canon.pushRadius`: the new radius.
* `Canon.radialPush`: the map of the punctured plane.
-/

open Filter Topology Set

noncomputable section

namespace Canon

/-- The radius after pushing for time `t`. -/
def pushRadius (t r : ℝ) : ℝ :=
  r + t * max 0 (3 / 8 - r / 2)

theorem pushRadius_of_le {t r : ℝ} (hr : r ≤ 3 / 4) :
    pushRadius t r = 3 * t / 8 + r * (1 - t / 2) := by
  rw [pushRadius, max_eq_right (by linarith)]
  ring

theorem pushRadius_of_ge {t r : ℝ} (hr : 3 / 4 ≤ r) : pushRadius t r = r := by
  rw [pushRadius, max_eq_left (by linarith), mul_zero, add_zero]

@[simp]
theorem pushRadius_zero (r : ℝ) : pushRadius 0 r = r := by
  simp [pushRadius]

theorem pushRadius_pos {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) : 0 < pushRadius t r :=
  hr.trans_le (le_add_of_nonneg_right (mul_nonneg ht (le_max_left _ _)))

theorem strictMono_pushRadius {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    StrictMono (pushRadius t) := fun a b hab => by
  rcases le_total a (3 / 4) with ha | ha
  · rcases le_total b (3 / 4) with hb | hb
    · rw [pushRadius_of_le ha, pushRadius_of_le hb]
      nlinarith
    · rw [pushRadius_of_le ha, pushRadius_of_ge hb]
      nlinarith
  · rwa [pushRadius_of_ge ha, pushRadius_of_ge (ha.trans hab.le)]

theorem lt_pushRadius_one {r : ℝ} (hr : 0 < r) : 3 / 8 < pushRadius 1 r := by
  rcases le_total r (3 / 4) with h | h
  · rw [pushRadius_of_le h]
    linarith
  · rw [pushRadius_of_ge h]
    linarith

/-- A point pushed away from the origin for time `t`. -/
def radialPush (t : ℝ) (z : ℂ) : ℂ :=
  ((pushRadius t ‖z‖ / ‖z‖ : ℝ) : ℂ) * z

@[simp]
theorem radialPush_zero (z : ℂ) : radialPush 0 z = z := by
  rcases eq_or_ne z 0 with rfl | h
  · simp [radialPush]
  · simp [radialPush, div_self (norm_ne_zero_iff.2 h)]

theorem radialPush_of_ge {t : ℝ} {z : ℂ} (hz : 3 / 4 ≤ ‖z‖) : radialPush t z = z := by
  rw [radialPush, pushRadius_of_ge hz, div_self (by linarith), Complex.ofReal_one, one_mul]

theorem norm_radialPush {t : ℝ} {z : ℂ} (ht : 0 ≤ t) (hz : z ≠ 0) :
    ‖radialPush t z‖ = pushRadius t ‖z‖ := by
  have h := norm_pos_iff.2 hz
  rw [radialPush, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (pushRadius_pos ht h) h), div_mul_cancel₀ _ h.ne']

theorem radialPush_ne_zero {t : ℝ} {z : ℂ} (ht : 0 ≤ t) (hz : z ≠ 0) : radialPush t z ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_radialPush ht hz]
  exact (pushRadius_pos ht (norm_pos_iff.2 hz)).ne'

theorem norm_radialPush_lt_one {t : ℝ} {z : ℂ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hz : ‖z‖ < 1) :
    ‖radialPush t z‖ < 1 := by
  rcases eq_or_ne z 0 with rfl | h
  · simp [radialPush]
  · rw [norm_radialPush ht₀ h]
    exact (strictMono_pushRadius ht₀ ht₁ hz).trans_eq (pushRadius_of_ge (by norm_num))

theorem injOn_radialPush {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    InjOn (radialPush t) {z | z ≠ 0} := fun z hz w hw h => by
  have hn : ‖z‖ = ‖w‖ := (strictMono_pushRadius ht₀ ht₁).injective
    (by rw [← norm_radialPush ht₀ hz, ← norm_radialPush ht₀ hw, h])
  have hp : (0 : ℝ) < pushRadius t ‖z‖ / ‖z‖ :=
    div_pos (pushRadius_pos ht₀ (norm_pos_iff.2 hz)) (norm_pos_iff.2 hz)
  simp only [radialPush, ← hn] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hp.ne') h

theorem continuousAt_radialPush (t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun p : ℝ × ℂ => radialPush p.1 p.2) (t, z) := by
  have h : ContinuousAt (fun p : ℝ × ℂ => pushRadius p.1 ‖p.2‖ / ‖p.2‖) (t, z) := by
    unfold pushRadius
    fun_prop (disch := exact norm_ne_zero_iff.2 hz)
  exact (Complex.continuous_ofReal.continuousAt.comp h).mul continuousAt_snd

theorem continuousOn_radialPush (t : ℝ) : ContinuousOn (radialPush t) {z | z ≠ 0} := fun z hz =>
  (ContinuousAt.comp (g := fun p : ℝ × ℂ => radialPush p.1 p.2) (f := fun w => (t, w)) (x := z)
    (continuousAt_radialPush t hz)
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

/-- The radial push preserves the orientation of the plane away from the origin. -/
theorem isPlaneOrientationPreservingAt_radialPush {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {p : ℂ}
    (hp : p ≠ 0) : IsPlaneOrientationPreservingAt (radialPush t) p := by
  have hε : 0 < ‖p‖ / 2 := by positivity
  set ε := ‖p‖ / 2
  let F : ℝ → ℂ → ℂ := fun s z =>
    ((pushRadius (s * t) (max ‖z‖ ε) / max ‖z‖ ε : ℝ) : ℂ) * z
  have hmax : ∀ z : ℂ, 0 < max ‖z‖ ε := fun z => hε.trans_le (le_max_right _ _)
  refine (isPlaneOrientationPreservingAt_of_isotopy F ?_ ?_ ?_ (f := F 1) rfl p).congr ?_
  · have : ∀ q : ℝ × ℂ, max ‖q.2‖ ε ≠ 0 := fun q => (hmax q.2).ne'
    simp only [F, pushRadius]
    fun_prop (disch := assumption)
  · intro s hs z w h
    have hs₀ : 0 ≤ s * t := mul_nonneg hs.1 ht₀
    have hs₁ : s * t ≤ 1 := mul_le_one₀ hs.2 ht₀ ht₁
    have hk : ∀ v : ℂ, 0 < pushRadius (s * t) (max ‖v‖ ε) / max ‖v‖ ε := fun v =>
      div_pos (pushRadius_pos hs₀ (hmax v)) (hmax v)
    have hnorm : ∀ v : ℂ, ‖F s v‖ = pushRadius (s * t) (max ‖v‖ ε) / max ‖v‖ ε * ‖v‖ := fun v => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hk v)]
    have hmono : StrictMonoOn
        (fun r : ℝ => pushRadius (s * t) (max r ε) / max r ε * r) (Ici 0) := by
      intro a ha b _ hab
      rcases le_total b ε with hb | hb
      · simp only [max_eq_right hb, max_eq_right (hab.le.trans hb)]
        exact mul_lt_mul_of_pos_left hab (div_pos (pushRadius_pos hs₀ hε) hε)
      · have hb' : 0 < b := hε.trans_le hb
        simp only [max_eq_left hb, div_mul_cancel₀ _ hb'.ne']
        rcases le_total a ε with ha' | ha'
        · simp only [max_eq_right ha']
          rcases eq_or_lt_of_le ha' with rfl | ha''
          · rw [div_mul_cancel₀ _ hε.ne']
            exact strictMono_pushRadius hs₀ hs₁ hab
          · refine lt_of_lt_of_le ?_ ((strictMono_pushRadius hs₀ hs₁).monotone hb)
            refine lt_of_lt_of_eq
              (mul_lt_mul_of_pos_left ha'' (div_pos (pushRadius_pos hs₀ hε) hε)) ?_
            exact div_mul_cancel₀ _ hε.ne'
        · simp only [max_eq_left ha', div_mul_cancel₀ _ (hε.trans_le ha').ne']
          exact strictMono_pushRadius hs₀ hs₁ hab
    have hn : ‖z‖ = ‖w‖ := hmono.injOn (norm_nonneg z) (norm_nonneg w)
      (by simp only [← hnorm, h])
    simp only [F, hn] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hk w).ne') h
  · funext z
    simp [F, div_self (Complex.ofReal_ne_zero.2 (hmax z).ne')]
  · have hev : ∀ᶠ z in 𝓝 p, ε < ‖z‖ :=
      continuous_norm.continuousAt.eventually
          (eventually_gt_nhds (show ε < ‖p‖ from half_lt_self (norm_pos_iff.2 hp)))
    filter_upwards [hev] with z hz
    simp [F, radialPush, max_eq_left hz.le]

end Canon

end
