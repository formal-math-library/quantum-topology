/-
The window in which the side at one sheet is changed.
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Path
import Mathlib.Analysis.Convex.PathConnected

/-!
# The window round a sheet

A diamond in the number plane, with paths in its two halves that avoid the origin: the edges,
half circles round the origin, and pieces of the axis.
-/

noncomputable section

open Set unitInterval

namespace SurfaceKnot

/-- The diamond of the window. -/
def diamond (δ β : ℝ) : Set (ℝ × ℝ) := {z | |z.1| / δ + |z.2| / β ≤ 1}

variable {δ β : ℝ}

/-- The diamond is convex. -/
theorem convex_diamond (hδ : 0 < δ) (hβ : 0 < β) : Convex ℝ (diamond δ β) := by
  intro z hz z' hz' r r' hr hr' hsum
  simp only [diamond, Set.mem_ofPred_eq] at hz hz' ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hab : ∀ x y : ℝ, |r * x + r' * y| ≤ r * |x| + r' * |y| := fun x y =>
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hr'])
  calc _ ≤ (r * |z.1| + r' * |z'.1|) / δ + (r * |z.2| + r' * |z'.2|) / β := by
        gcongr <;> exact hab _ _
    _ = r * (|z.1| / δ + |z.2| / β) + r' * (|z'.1| / δ + |z'.2| / β) := by ring
    _ ≤ r * 1 + r' * 1 := by gcongr
    _ = 1 := by linarith

/-- The part of the axis in the diamond. -/
theorem axis_mem_diamond (hδ : 0 < δ) {p : ℝ} (hp : |p| ≤ δ) : (p, (0 : ℝ)) ∈ diamond δ β := by
  simpa [diamond] using (div_le_one hδ).2 hp

/-- The ends of the two halves are in the diamond. -/
theorem tip_mem_diamond (hβ : 0 < β) {k : ℝ} (hk : |k| = 1) : ((0 : ℝ), k * β) ∈ diamond δ β := by
  simp [diamond, abs_mul, hk, abs_of_pos hβ, hβ.ne']

/-- A segment of the axis on one side of the origin. -/
theorem segment_axis_spec (hδ : 0 < δ) (hβ : 0 < β) {p₀ p₁ : ℝ} (hp₀ : |p₀| ≤ δ)
    (hp₁ : |p₁| ≤ δ) (hpp : 0 < p₀ * p₁) (s : I) :
    Path.segment (p₀, (0 : ℝ)) (p₁, 0) s ∈ diamond δ β ∧
      (Path.segment (p₀, (0 : ℝ)) (p₁, 0) s).2 = 0 ∧
      Path.segment (p₀, (0 : ℝ)) (p₁, 0) s ≠ 0 := by
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  refine ⟨convex_diamond hδ hβ (axis_mem_diamond hδ hp₀) (axis_mem_diamond hδ hp₁) (by linarith [s.2.2]) s.2.1 (by ring), by simp, fun h => ?_⟩
  have h1 : (1 - (s : ℝ)) * p₀ + (s : ℝ) * p₁ = 0 := by simpa using congrArg Prod.fst h
  have hp0 : 0 < p₀ * p₀ := mul_self_pos.2 fun h0 => by simp [h0] at hpp
  rcases s.2.1.eq_or_lt with hs | hs
  · rw [← hs] at h1; simp at h1; simp [h1] at hpp
  · nlinarith [mul_pos hs hpp, mul_nonneg (sub_nonneg.2 s.2.2) hp0.le,
      congrArg (p₀ * ·) h1]

/-- A path from the left corner over the upper half to a point of the axis. -/
def bulgePath (δ β ε : ℝ) : Path (-δ, (0 : ℝ)) (ε, 0) where
  toFun s := (1 - (s : ℝ) * (1 - s)) •
    ((1 - (s : ℝ)) • (-δ, (0 : ℝ)) + (s : ℝ) • (ε, (0 : ℝ))) +
      ((s : ℝ) * (1 - s)) • ((0 : ℝ), β)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The bulge stays in the upper half off the origin. -/
theorem bulgePath_spec (hδ : 0 < δ) (hβ : 0 < β) {εm : ℝ} (hεpos : 0 < εm) (hεδ : εm ≤ δ / 2)
    (s : I) : bulgePath δ β εm s ∈ diamond δ β ∧ 0 ≤ (1 : ℝ) * (bulgePath δ β εm s).2 ∧
      bulgePath δ β εm s ≠ 0 := by
  have h01 : 0 ≤ (s : ℝ) * (1 - s) ∧ (s : ℝ) * (1 - s) ≤ 1 := by
    constructor <;> nlinarith [s.2.1, s.2.2]
  have h2 : (bulgePath δ β εm s).2 = (s : ℝ) * (1 - s) * β := by simp [bulgePath]
  refine ⟨convex_diamond hδ hβ (convex_diamond hδ hβ (axis_mem_diamond hδ (by rw [abs_neg, abs_of_pos hδ]))
    (axis_mem_diamond hδ (by rw [abs_of_pos hεpos]; linarith)) (by linarith [s.2.2]) s.2.1 (by ring))
    (by simp [diamond, abs_of_pos hβ, hβ.ne']) (by linarith) h01.1 (by ring),
    by rw [one_mul, h2]; exact mul_nonneg h01.1 hβ.le, fun h => ?_⟩
  have hz := congrArg Prod.snd h
  rw [h2, Prod.snd_zero, mul_eq_zero, or_iff_left hβ.ne', mul_eq_zero] at hz
  have hz1 := congrArg Prod.fst h
  rcases hz with hz | hz
  · simp [bulgePath, hz, hδ.ne'] at hz1
  · simp [bulgePath, show (s : ℝ) = 1 by linarith, hεpos.ne'] at hz1

/-- The edges of the two halves between the corners. -/
def graphPath (δ β k : ℝ) : Path (-δ, (0 : ℝ)) (δ, 0) where
  toFun s := ((2 * (s : ℝ) - 1) * δ, k * (β * (1 - |2 * (s : ℝ) - 1|)))
  continuous_toFun := by fun_prop
  source' := by norm_num
  target' := by norm_num

/-- An edge stays in its half off the origin. -/
theorem graphPath_spec (hδ : 0 < δ) (hβ : 0 < β) {κ₀ : ℝ} (hκ₀ : |κ₀| = 1) (s : I) :
    graphPath δ β κ₀ s ∈ diamond δ β ∧ 0 ≤ κ₀ * (graphPath δ β κ₀ s).2 ∧
      graphPath δ β κ₀ s ≠ 0 := by
  have hs : |2 * (s : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  have hκ : κ₀ * κ₀ = 1 := by rw [← abs_mul_abs_self κ₀, hκ₀, one_mul]
  refine ⟨?_, ?_, fun h => ?_⟩
  · simp only [diamond, Set.mem_ofPred_eq, graphPath, Path.coe_mk_mk, abs_mul, hκ₀, one_mul,
      abs_of_pos hβ, abs_of_pos hδ, abs_of_nonneg (sub_nonneg.2 hs)]
    rw [mul_div_assoc, div_self hδ.ne', mul_div_cancel_left₀ _ hβ.ne']
    linarith
  · show 0 ≤ κ₀ * (κ₀ * (β * _))
    rw [← mul_assoc, hκ, one_mul]
    exact mul_nonneg hβ.le (sub_nonneg.2 hs)
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [graphPath, hδ.ne'] at h1 h2
    rcases h2 with h2 | h2 | h2
    · simp [h2] at hκ₀
    · exact hβ.ne' h2
    · rw [h1, abs_zero] at h2; norm_num at h2

/-- The half circles round the origin. -/
def arcPath (ε k : ℝ) : Path (k * ε, (0 : ℝ)) (-(k * ε), 0) where
  toFun s := (k * (ε * Real.cos (Real.pi * s)), k * (ε * Real.sin (Real.pi * s)))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- A half circle stays in its half off the origin. -/
theorem arcPath_spec (hδ : 0 < δ) (hβ : 0 < β) {εm : ℝ} (hεpos : 0 < εm) (hεδ : εm ≤ δ / 2)
    (hεβ : εm ≤ β / 2) {k : ℝ} (hk : |k| = 1) (s : I) :
    arcPath εm k s ∈ diamond δ β ∧ 0 ≤ k * (arcPath εm k s).2 ∧ arcPath εm k s ≠ 0 := by
  have hkk : k * k = 1 := by rw [← abs_mul_abs_self k, hk, one_mul]
  refine ⟨?_, ?_, fun h => ?_⟩
  · show |k * (εm * _)| / δ + |k * (εm * _)| / β ≤ 1
    rw [abs_mul, abs_mul, abs_mul, abs_mul, hk, one_mul, one_mul, abs_of_pos hεpos]
    have h1 : εm * |Real.cos (Real.pi * s)| ≤ δ / 2 :=
      (mul_le_of_le_one_right hεpos.le (Real.abs_cos_le_one _)).trans hεδ
    have h2 : εm * |Real.sin (Real.pi * s)| ≤ β / 2 :=
      (mul_le_of_le_one_right hεpos.le (Real.abs_sin_le_one _)).trans hεβ
    have h3 := (div_le_iff₀ hδ).2 (show εm * |Real.cos (Real.pi * s)| ≤ 1 / 2 * δ by linarith)
    have h4 := (div_le_iff₀ hβ).2 (show εm * |Real.sin (Real.pi * s)| ≤ 1 / 2 * β by linarith)
    linarith
  · show 0 ≤ k * (k * _)
    rw [← mul_assoc, hkk, one_mul]
    refine mul_nonneg hεpos.le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
    · exact mul_nonneg Real.pi_pos.le s.2.1
    · exact mul_le_of_le_one_right Real.pi_pos.le s.2.2
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hk0 : k ≠ 0 := fun h => by simp [h] at hk
    simp [arcPath, hk0, hεpos.ne'] at h1 h2
    have := Real.cos_sq_add_sin_sq (Real.pi * (s : ℝ))
    rw [h1, h2] at this
    norm_num at this

end SurfaceKnot
