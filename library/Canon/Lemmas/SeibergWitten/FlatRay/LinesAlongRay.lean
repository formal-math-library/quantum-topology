/-
Lines near a flat zero of the field are solutions along a ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.AlongRayStart
import Canon.Lemmas.SeibergWitten.FlatRay.FromLines

/-!
# Lines along a ray

Let the field vanish to third order along a line, and let the zeros of lines for large perturbations
tend to a ray in it.  In the coordinates of a small scale these lines are solutions which are near
the ray at each of its points.

## Main result

* `SeibergWitten.MovingField.exists_forall_isAlongRay`
-/

open Complex Filter Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.FlatRay SeibergWitten.VortexSurface SeibergWitten.ZeroLine
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingField

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {f : ℝ × ℂ → Y} {R a c : ℝ}
  (hf : IsFlatRegion e v m (ball 0 R) f) (hR : 0 < R) (hi : InjOn f (ball 0 R))
  (hw : IsFlatFrame v n 1 (imQ m) w) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ q ∈ ball 0 R, direction he u (f q) = n) (ha : 0 < a) (hc : 0 < c)
  {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {W : ℕ → ℝ → Y → Fin 3 → ℝ}
  (hW : ∀ i t, ∀ p ∈ ball 0 R, W i t (f p) = (r i * a) •
    ((c * p.1 ^ 3) • v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m)))
  {σ : ℝ → Y → ℍ[ℝ]} (hσ : ∀ η > 0, ∃ δ > 0, ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R,
    η ≤ ‖p.2‖ ∨ p.1 ≤ -η → δ ≤ ‖σ t (f p)‖)

include hf hR hi hw hu hn ha hc hr hW hσ

/-- **Lines are solutions along a ray** near a flat zero of the field. -/
theorem exists_forall_isAlongRay {E : ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : HasZeroLimitOver he u (f '' ball 0 R) E r W σ z) :
    ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∀ L, ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∀ᶠ i in atTop,
      IsAlongRay D L (l ^ 3 * (r i * a / 2)) {b | |b.im| ≤ 1} (fun t => c * l ^ 2 * t ^ 3)
        (zoomForm 0 l (coordinateForm v m f (z i)))
        (zoomSection 0 l (coordinatePart (r i * a / 2) n w f (z i)))
        (zoomSection 0 l (coordinatePart (r i * a / 2) n (-(imQ m * w)) f (z i))) := by
  obtain ⟨D₀, δ, -, hδ, h1⟩ := exists_isAlongRay
  refine ⟨D₀, fun D hD L => ?_⟩
  have hL := abs_nonneg L
  -- small scales
  have h2 : ∀ᶠ l in 𝓝 (0 : ℝ), 4 * l * (|L| + 13 + 4) < R ∧
      6 * (c * (2 * (4 * l)) ^ 2) * ((|L| + 13) / 2 + 3) ^ 3 < 1 / 100 ∧
      6 * (c * (4 * l) ^ 2) * (|L| + 13 + 1) ^ 3 < δ := by
    have h3 {φ : ℝ → ℝ} (hφ : Continuous φ) (h : φ 0 = 0) {x : ℝ} (hx : 0 < x) :
        ∀ᶠ l in 𝓝 0, φ l < x := (hφ.tendsto' 0 0 h).eventually_lt_const hx
    exact (h3 (by fun_prop) (by simp) hR).and
      ((h3 (by fun_prop) (by simp) (by norm_num)).and (h3 (by fun_prop) (by simp) hδ))
  obtain ⟨l₀, hl₀, h2⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨l₀ / 2, half_pos hl₀, fun l hl hl' => ?_⟩
  obtain ⟨h3, h4, h5⟩ := h2 (y := l) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hl]
    linarith)
  obtain ⟨D', h6⟩ := exists_eventually_isNearRay hf hi hw hu hn ha (l := 4 * l) (by positivity) hr
    hW hσ hz hc (L := |L| + 13) (by linarith) h3 h4.le
  obtain ⟨η, K, hη, h7⟩ := h1 (|L| + 13) D' (c * (4 * l) ^ 2) (by linarith) (by positivity)
  have h8 : ∀ᶠ i in atTop, K ≤ (4 * l) ^ 3 * (r i * a / 2) :=
    (((hr.atTop_mul_const ha).atTop_div_const two_pos).const_mul_atTop
      (by positivity)).eventually_ge_atTop K
  filter_upwards [h6 η hη, h8] with i h6 h8 b hb
  have h9 := h7 h8 (isFlatProfile_cube (by positivity) (by positivity) h5.le) (fun t ht _ => by
    rw [abs_mul, abs_of_pos (by positivity), abs_pow]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)) h6 b hb
  have h10 := (h9.mono hD).zoom_one (L' := L) (b := 0) (by
    rw [norm_zero]
    linarith [le_abs_self L])
  have h11 : zoomProfile 0 (1 / 4) (fun t => c * (4 * l) ^ 2 * t ^ 3) =
      fun t => c * l ^ 2 * t ^ 3 := funext fun t => by
    simp only [zoomProfile]
    ring
  rwa [zero_im, zoomProfile_zoomProfile, zoomForm_zoomForm, zoomSection_zoomSection _ zero_le_one,
    zoomSection_zoomSection _ zero_le_one, one_mul, zoomForm_zoomForm,
    zoomSection_zoomSection _ (by positivity), zoomSection_zoomSection _ (by positivity), h11,
    show 4 * l * (1 / 4) = l by ring,
    show (4 * l) ^ 3 * (r i * a / 2) / 64 = l ^ 3 * (r i * a / 2) by ring] at h10

end SeibergWitten.MovingField
