/-
The strip of a smoothing: wide flat ends and the diagonal coordinate.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcPlan

/-!
# The strip of a smoothing: wide flat ends and the diagonal coordinate

The strip `Skein.KauffmanSphere.smoothingStrip v v'` turns the rounded corner of a standard
smoothing from the half-axis of direction `v` to the perpendicular half-axis of direction `v'`.
When it is a piece of a strand which is glued from several pieces, two more facts are needed
besides those of `ArcPlan.lean`:

* the pieces are glued on windows which are wider than the band, so the two ends of the strip
  have to be flat a little beyond the width `|t| ≤ 1`;
* the plan of the core of the strand has to be injective.

Both are read off the formula of the strip.  In the coordinates `a = ⟨p, v⟩`, `b = ⟨p, v'⟩` of
the plane, the point of parameters `(T, t)` has the *diagonal coordinate*
`b - a = T + turnStep T * (1 / 4 + κ t / 4)`, with `κ = det (v, v')`.  Along the core this is
`Skein.KCF.arcDiag T = T + turnStep T / 4`, which increases strictly.

## Main statements

* `Skein.KCF.smoothingStrip_of_le_wide`, `Skein.KCF.smoothingStrip_of_ge_wide`: the two ends of
  the strip are flat on windows wider than the band.
* `Skein.KCF.smoothingStrip_diag`, `Skein.KCF.smoothingStrip_core_diag`: the diagonal coordinate
  of a point of the strip, and of a point of its core.
* `Skein.KCF.smoothingStrip_core_plan_inj`: the plan of the core is injective.
* `Skein.KCF.smoothingStrip_fderiv_plan_inj`: the plan of the strip is an immersion.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### The turning function and the diagonal coordinate of the core -/

/-- The turning function is `-1` on the left. -/
theorem turnStep_of_le_neg_one {T : ℝ} (h : T ≤ -1) : turnStep T = -1 := by
  rw [turnStep, Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

/-- The turning function is `1` on the right. -/
theorem turnStep_of_one_le {T : ℝ} (h : 1 ≤ T) : turnStep T = 1 := by
  rw [turnStep, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The diagonal coordinate `⟨p, v'⟩ - ⟨p, v⟩` of the point of parameter `T` of the core of a
strip of a smoothing: `T - 1 / 4` before the corner, `T + 1 / 4` after it. -/
def arcDiag (T : ℝ) : ℝ :=
  T + turnStep T / 4

theorem strictMono_arcDiag : StrictMono arcDiag := fun a b h => by
  have h1 : turnStep a ≤ turnStep b := by
    have := Real.smoothTransition.monotone (show (a + 1) / 2 ≤ (b + 1) / 2 by linarith)
    simp only [turnStep]
    linarith
  show a + turnStep a / 4 < b + turnStep b / 4
  linarith

/-! ### Perpendicular axes -/

/-- Two consecutive axis directions are orthonormal, with determinant `κ = ±1`. -/
private theorem axis_corner {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) :
    ∃ κ : ℝ, κ * κ = 1 ∧ (axis d).1 * (axis d').2 - (axis d).2 * (axis d').1 = κ ∧
      (axis d').1 = -κ * (axis d).2 ∧ (axis d').2 = κ * (axis d).1 ∧
      (axis d).1 * (axis d).1 + (axis d).2 * (axis d).2 = 1 := by
  rcases h with rfl | rfl
  · refine ⟨1, ?_⟩
    fin_cases d <;> simp [axis]
  · refine ⟨-1, ?_⟩
    fin_cases d <;> simp [axis]

/-- The first two coordinates of a point of the strip, as combinations of the two directions. -/
private theorem smoothingStrip_coord (v v' : ℝ × ℝ) (T t : ℝ) :
    smoothingStrip v v' (T, t) 0 =
        (smoothAbs (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4)) +
          -((v.1 * v'.2 - v.2 * v'.1) * t) / 2 -
          (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4))) / 2 * v.1 +
        (smoothAbs (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4)) +
          -((v.1 * v'.2 - v.2 * v'.1) * t) / 2 +
          (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4))) / 2 * v'.1 ∧
      smoothingStrip v v' (T, t) 1 =
        (smoothAbs (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4)) +
          -((v.1 * v'.2 - v.2 * v'.1) * t) / 2 -
          (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4))) / 2 * v.2 +
        (smoothAbs (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4)) +
          -((v.1 * v'.2 - v.2 * v'.1) * t) / 2 +
          (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4))) / 2 * v'.2 :=
  ⟨rfl, rfl⟩

/-! ### The diagonal coordinate -/

/-- **The diagonal coordinate of the strip.**  At the point of parameters `(T, t)` of the strip
which turns from the direction `v` to the direction `v'`, the coordinate along `v'` exceeds
the coordinate along `v` by `T + turnStep T * (1 / 4 + κ t / 4)`, `κ = det (v, v')`. -/
theorem smoothingStrip_diag {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) (T t : ℝ) :
    smoothingStrip (axis d) (axis d') (T, t) 0 * ((axis d').1 - (axis d).1) +
        smoothingStrip (axis d) (axis d') (T, t) 1 * ((axis d').2 - (axis d).2) =
      T + turnStep T * (1 / 4 +
        ((axis d).1 * (axis d').2 - (axis d).2 * (axis d').1) * t / 4) := by
  obtain ⟨κ, hκ, hdet, hfst, hsnd, hn⟩ := axis_corner h
  obtain ⟨h0, h1⟩ := smoothingStrip_coord (axis d) (axis d') T t
  rw [h0, h1, hdet, hfst, hsnd]
  generalize smoothAbs (T + turnStep T * (1 / 4 + κ * t / 4)) = S
  generalize T + turnStep T * (1 / 4 + κ * t / 4) = U
  linear_combination ((S + -(κ * t) / 2 + U) / 2 * (κ * κ) - (S + -(κ * t) / 2 - U) / 2) * hn +
    ((S + -(κ * t) / 2 + U) / 2) * hκ

/-- Along the core the diagonal coordinate is `arcDiag T`. -/
theorem smoothingStrip_core_diag {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) (T : ℝ) :
    smoothingStrip (axis d) (axis d') (T, 0) 0 * ((axis d').1 - (axis d).1) +
        smoothingStrip (axis d) (axis d') (T, 0) 1 * ((axis d').2 - (axis d).2) = arcDiag T := by
  rw [smoothingStrip_diag h, arcDiag]
  ring

/-- **The plan of the core is injective**: two parameters of the core over the same point of the
plane are equal, because the diagonal coordinate increases along the core. -/
theorem smoothingStrip_core_plan_inj {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {T₁ T₂ : ℝ}
    (h0 : smoothingStrip (axis d) (axis d') (T₁, 0) 0 =
      smoothingStrip (axis d) (axis d') (T₂, 0) 0)
    (h1 : smoothingStrip (axis d) (axis d') (T₁, 0) 1 =
      smoothingStrip (axis d) (axis d') (T₂, 0) 1) : T₁ = T₂ :=
  strictMono_arcDiag.injective (by
    rw [← smoothingStrip_core_diag h, ← smoothingStrip_core_diag h, h0, h1])

/-! ### The differential, seen in the plan -/

/-- **The plan of the strip is an immersion** on the closed strip `|t| ≤ 1`: a vector whose
image under the differential has no component in the plane is zero (the strip lies in the plane
`z = 0`). -/
theorem smoothingStrip_fderiv_plan_inj {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {T t : ℝ}
    (ht : |t| ≤ 1) {w : ℝ × ℝ}
    (h0 : fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, t) w 0 = 0)
    (h1 : fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, t) w 1 = 0) : w = 0 := by
  have hd : DifferentiableAt ℝ (smoothingStrip (axis d) (axis d')) (T, t) :=
    (contDiff_smoothingStrip _ _).differentiable (by simp) _
  have h2 : fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, t) w 2 = 0 := by
    have hc := (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp (T, t)
      hd.hasFDerivAt
    have hz : (⇑(EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)) ∘
        smoothingStrip (axis d) (axis d') = fun _ => (0 : ℝ) := rfl
    rw [hz] at hc
    have := hc.unique (hasFDerivAt_const (0 : ℝ) (T, t))
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) this
  exact (injective_iff_map_eq_zero _).1 (injective_fderiv_smoothingStrip h ht) w
    (ext3 h0 h1 h2)

/-! ### The flat ends, on wide windows -/

/-- The entry end of the strip is the flat strip along `v`, run through inwards, also beyond
the width of the band: for `|t| ≤ 1` from `T = -3/2` on, for `|t| ≤ 2` from `T = -7/4` on. -/
theorem smoothingStrip_of_le_wide {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {T t : ℝ}
    (hT : T + |t| / 4 ≤ -(5 / 4)) :
    smoothingStrip (axis d) (axis d') (T, t) = flatEnd (axis d) (1 / 4 - T) (-t) := by
  obtain ⟨κ, hκ, hdet, hfst, hsnd, hn⟩ := axis_corner h
  obtain ⟨h0, h1⟩ := smoothingStrip_coord (axis d) (axis d') T t
  have habs : |κ * t| = |t| := by
    rw [abs_mul]
    have : |κ| = 1 := by
      rcases mul_self_eq_one_iff.1 hκ with h' | h' <;> rw [h'] <;> simp
    rw [this, one_mul]
  have hκt := abs_le.1 (le_of_eq habs)
  have h0t : 0 ≤ |t| := abs_nonneg t
  have hts : turnStep T = -1 := turnStep_of_le_neg_one (by linarith)
  have hu : T + turnStep T * (1 / 4 + κ * t / 4) = T - (1 / 4 + κ * t / 4) := by
    rw [hts]
    ring
  have hu' : T - (1 / 4 + κ * t / 4) ≤ -(3 / 2) := by linarith [hκt.1]
  have hs : smoothAbs (T - (1 / 4 + κ * t / 4)) = -(T - (1 / 4 + κ * t / 4)) := by
    rw [smoothAbs_eq_abs_of_le (by rw [abs_of_nonpos (by linarith)]; linarith),
      abs_of_nonpos (by linarith)]
  rw [hdet, hu, hs] at h0 h1
  refine ext3 ?_ ?_ rfl
  · rw [h0, hfst]
    show _ = (1 / 4 - T) * (axis d).1 - -t / 4 * (axis d).2
    linear_combination (t / 4 * (axis d).2) * hκ
  · rw [h1, hsnd]
    show _ = (1 / 4 - T) * (axis d).2 + -t / 4 * (axis d).1
    linear_combination (-(t / 4) * (axis d).1) * hκ

/-- The exit end of the strip is the flat strip along `v'`, run through outwards, also beyond
the width of the band: for `|t| ≤ 1` from `T = 3/2` on, for `|t| ≤ 2` from `T = 7/4` on. -/
theorem smoothingStrip_of_ge_wide {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {T t : ℝ}
    (hT : 5 / 4 ≤ T - |t| / 4) :
    smoothingStrip (axis d) (axis d') (T, t) = flatEnd (axis d') (T + 1 / 4) t := by
  obtain ⟨κ, hκ, hdet, hfst, hsnd, hn⟩ := axis_corner h
  obtain ⟨h0, h1⟩ := smoothingStrip_coord (axis d) (axis d') T t
  have habs : |κ * t| = |t| := by
    rw [abs_mul]
    have : |κ| = 1 := by
      rcases mul_self_eq_one_iff.1 hκ with h' | h' <;> rw [h'] <;> simp
    rw [this, one_mul]
  have hκt := abs_le.1 (le_of_eq habs)
  have h0t : 0 ≤ |t| := abs_nonneg t
  have hts : turnStep T = 1 := turnStep_of_one_le (by linarith)
  have hu : T + turnStep T * (1 / 4 + κ * t / 4) = T + (1 / 4 + κ * t / 4) := by
    rw [hts]
    ring
  have hu' : 3 / 2 ≤ T + (1 / 4 + κ * t / 4) := by linarith [hκt.1]
  have hs : smoothAbs (T + (1 / 4 + κ * t / 4)) = T + (1 / 4 + κ * t / 4) := by
    rw [smoothAbs_eq_abs_of_le (by rw [abs_of_nonneg (by linarith)]; linarith),
      abs_of_nonneg (by linarith)]
  rw [hdet, hu, hs] at h0 h1
  refine ext3 ?_ ?_ rfl
  · rw [h0]
    show _ = (T + 1 / 4) * (axis d').1 - t / 4 * (axis d').2
    rw [hfst, hsnd]
    ring
  · rw [h1]
    show _ = (T + 1 / 4) * (axis d').2 + t / 4 * (axis d').1
    rw [hfst, hsnd]
    ring

end Skein.KCF
