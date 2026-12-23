/-
A chart of the three-sphere in which a handle is added to the upper hemisphere.
-/
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Manifold3.Stabilisation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A chart for one handle on the upper hemisphere

The point `(x, y, z)` of space goes to the direction of `(x, 2y, 2(x² + z² - 1), -z)`.  The chart
reads the hemispheres as half-spaces and has an inverse that is linear up to one scalar factor
`scale`, so on a vector of four-space the two functions of the model become `height` and `thick`,
and the stabilised upper hemisphere becomes the cone `InSide`.

## Main results

* `Manifold3.HemisphereTube.isStabilisation_hemispheres`: the stabilisation.
* `Manifold3.HemisphereTube.mem_fst_iff`: its first piece in closed form.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.HemisphereTube

/-- Three-dimensional Euclidean space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-dimensional Euclidean space. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-dimensional Euclidean space. -/
abbrev S3 : Type := sphere (0 : E4) 1

/-- The positive root expression that vanishes off the image of the chart. -/
def gap (V : E4) : ℝ := √(V 2 ^ 2 + 16 * (V 0 ^ 2 + V 3 ^ 2)) - V 2

/-- The factor by which the inverse chart scales. -/
def scale (V : E4) : ℝ := 4 / gap V

/-- The third coordinate of the inverse chart. -/
def height (V : E4) : ℝ := -(scale V * V 3)

/-- The tube function in the inverse chart. -/
def thick (V : E4) : ℝ := scale V ^ 2 * (V 1 ^ 2 + V 2 ^ 2) / 4 - 1 / 16

/-- The function that bounds the rounded handle. -/
def level (χ : ℝ → ℝ) (V : E4) : ℝ := height V * thick V - χ (height V + thick V)

/-- The cone over the stabilised upper hemisphere. -/
def InSide (χ : ℝ → ℝ) (V : E4) : Prop := 0 ≤ V 3 ∨ (0 < gap V ∧ level χ V ≤ 0)

/-- The vector of a point of the chart. -/
def chartVec (p : E3) : E4 := !₂[p 0, 2 * p 1, 2 * (p 0 ^ 2 + p 2 ^ 2 - 1), -p 2]

/-- The gap is nonnegative. -/
theorem gap_nonneg (V : E4) : 0 ≤ gap V := by
  have : |V 2| ≤ √(V 2 ^ 2 + 16 * (V 0 ^ 2 + V 3 ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (V 0), sq_nonneg (V 3)])
  linarith [le_abs_self (V 2), show gap V = √(V 2 ^ 2 + 16 * (V 0 ^ 2 + V 3 ^ 2)) - V 2 from rfl]

/-- The gap is positive off the arc where the first and last coordinates vanish. -/
theorem gap_pos {V : E4} (h : V 0 ≠ 0 ∨ V 3 ≠ 0) : 0 < gap V := by
  have h' : 0 < V 0 ^ 2 + V 3 ^ 2 := by
    rcases h with h | h <;> nlinarith [sq_nonneg (V 0), sq_nonneg (V 3), mul_self_pos.2 h]
  have : |V 2| < √(V 2 ^ 2 + 16 * (V 0 ^ 2 + V 3 ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  exact sub_pos.2 ((le_abs_self _).trans_lt this)

/-- Under a positive gap the root is not zero. -/
theorem radicand_pos {V : E4} (h : 0 < gap V) :
    0 < V 2 ^ 2 + 16 * (V 0 ^ 2 + V 3 ^ 2) := by
  by_contra hn
  push Not at hn
  have h2 : V 2 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 2), sq_nonneg (V 3)]
  rw [gap, Real.sqrt_eq_zero'.2 hn, h2] at h
  simp at h

/-- The quadratic equation of the scale. -/
theorem scale_spec {V : E4} (h : 0 < gap V) :
    2 * scale V ^ 2 * (V 0 ^ 2 + V 3 ^ 2) = 2 + scale V * V 2 := by
  have hs := Real.sq_sqrt (radicand_pos h).le
  simp only [scale, gap] at h ⊢
  set S := √(V 2 ^ 2 + 16 * (V 0 ^ 2 + V 3 ^ 2))
  have : S - V 2 ≠ 0 := h.ne'
  field_simp
  linear_combination -2 * hs

/-- The gap is homogeneous. -/
theorem gap_smul {t : ℝ} (ht : 0 ≤ t) (V : E4) : gap (t • V) = t * gap V := by
  simp only [gap, PiLp.smul_apply, smul_eq_mul]
  rw [show (t * V 2) ^ 2 + 16 * ((t * V 0) ^ 2 + (t * V 3) ^ 2) =
      t ^ 2 * (V 2 ^ 2 + 16 * (V 0 ^ 2 + V 3 ^ 2)) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  ring

/-- The scale has degree minus one. -/
theorem scale_smul {t : ℝ} (ht : 0 ≤ t) (V : E4) : scale (t • V) = scale V / t := by
  rw [scale, scale, gap_smul ht, div_div, mul_comm t]

/-- The functions of the model are homogeneous of degree zero. -/
theorem height_thick_smul {t : ℝ} (ht : 0 < t) (V : E4) :
    height (t • V) = height V ∧ thick (t • V) = thick V := by
  have := ht.ne'
  simp only [height, thick, scale_smul ht.le, PiLp.smul_apply, smul_eq_mul]
  constructor <;> field_simp

/-- The cone is a cone. -/
theorem inSide_smul {χ : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (V : E4) :
    InSide χ (t • V) ↔ InSide χ V := by
  simp only [InSide, level, height_thick_smul ht, gap_smul ht.le, PiLp.smul_apply, smul_eq_mul,
    mul_pos_iff_of_pos_left ht, mul_nonneg_iff_of_pos_left ht]

/-- The chart vector has gap four and so scale one. -/
theorem gap_chartVec (p : E3) : gap (chartVec p) = 4 := by
  simp only [gap, chartVec]
  simp
  rw [show (2 * (p 0 ^ 2 + p 2 ^ 2 - 1)) ^ 2 + 16 * (p 0 ^ 2 + p 2 ^ 2) =
    (2 * (p 0 ^ 2 + p 2 ^ 2 + 1)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  ring

/-- The chart vector is not zero. -/
theorem chartVec_ne_zero (p : E3) : chartVec p ≠ 0 := fun h => by
  have := gap_chartVec p
  rw [h] at this
  simp [gap] at this

/-- The chart. -/
def place (p : E3) : S3 :=
  ⟨‖chartVec p‖⁻¹ • chartVec p, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (chartVec_ne_zero p))]⟩

/-- The inverse chart. -/
def unplace (x : S3) : E3 :=
  !₂[scale x.1 * x.1 0, scale x.1 * x.1 1 / 2, height x.1]

/-- On the image the inverse chart has the model's functions as coordinate and tube function. -/
theorem unplace_spec {x : S3} (h : 0 < gap x.1) :
    unplace x 2 = height x.1 ∧ stabilisationTube (unplace x) = thick x.1 := by
  refine ⟨by simp [unplace], ?_⟩
  have := scale_spec h
  simp only [stabilisationTube, thick, unplace, height]
  simp
  linear_combination ((scale x.1 * x.1 2 + 2 * scale x.1 ^ 2 * (x.1 0 ^ 2 + x.1 3 ^ 2) - 2) / 4) *
    this

/-- The inverse chart undoes the chart. -/
theorem unplace_place (p : E3) : unplace (place p) = p := by
  have hn : 0 < ‖chartVec p‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (chartVec_ne_zero p))
  have hs : scale (place p).1 = ‖chartVec p‖ := by
    show scale (‖chartVec p‖⁻¹ • chartVec p) = _
    rw [scale_smul hn.le, scale, gap_chartVec]
    simp
  ext i
  have h1 : ∀ j, ‖chartVec p‖ * (place p).1 j = chartVec p j := fun j => by
    show ‖chartVec p‖ * (‖chartVec p‖⁻¹ • chartVec p) j = _
    rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (inv_pos.1 hn).ne', one_mul]
  have a0 := h1 0
  have a1 := h1 1
  have a3 := h1 3
  simp only [chartVec] at a0 a1 a3
  simp at a0 a1 a3
  fin_cases i <;> simp [unplace, height, hs, chartVec] <;> linarith

/-- The chart lands where the gap is positive. -/
theorem gap_place (p : E3) : 0 < gap (place p).1 := by
  show 0 < gap (‖chartVec p‖⁻¹ • chartVec p)
  rw [gap_smul (by positivity), gap_chartVec]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 (chartVec_ne_zero p))) (by norm_num)

/-- The chart undoes the inverse chart. -/
theorem place_unplace {x : S3} (h : 0 < gap x.1) : place (unplace x) = x := by
  have hs : 0 < scale x.1 := div_pos (by norm_num) h
  have hv : chartVec (unplace x) = scale x.1 • x.1 := by
    ext i
    fin_cases i <;> simp [chartVec, unplace, height]
    · ring
    · linear_combination scale_spec h
  refine Subtype.ext ?_
  show ‖chartVec (unplace x)‖⁻¹ • chartVec (unplace x) = x.1
  rw [hv, norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg hs.le, smul_smul,
    inv_mul_cancel₀ hs.ne', one_smul]

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := Manifold.fact_finrank_euclideanSpace_succ 3

/-- The gap is continuous. -/
theorem continuous_gap : Continuous gap := by unfold gap; fun_prop

/-- The scale is smooth where the gap is positive. -/
theorem contDiffAt_scale {V : E4} (h : 0 < gap V) : ContDiffAt ℝ ∞ scale V := by
  have h2 : ContDiffAt ℝ ∞ (fun V : E4 => V 2 ^ 2 + 16 * (V 0 ^ 2 + V 3 ^ 2)) V := by fun_prop
  exact contDiffAt_const.div ((h2.sqrt (radicand_pos h).ne').sub (by fun_prop)) h.ne'

/-- The chart as a diffeomorphism onto the set of positive gap. -/
def placeDiffeomorph : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 S3 ∞ where
  toFun := place
  invFun := unplace
  source := univ
  target := {x | 0 < gap x.1}
  map_source' p _ := gap_place p
  map_target' _ _ := mem_univ _
  left_inv' p _ := unplace_place p
  right_inv' _ h := place_unplace h
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (continuous_gap.comp continuous_subtype_val)
  contMDiffOn_toFun := by
    refine (ContMDiff.codRestrict_sphere (f := fun p => ‖chartVec p‖⁻¹ • chartVec p) ?_
      fun p => (place p).2).contMDiffOn
    have h : ContDiff ℝ ∞ chartVec :=
      PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)
    exact (((h.norm ℝ fun p => chartVec_ne_zero p).inv fun p =>
      norm_ne_zero_iff.2 (chartVec_ne_zero p)).smul h).contMDiff
  contMDiffOn_invFun := by
    intro x (hx : 0 < gap x.1)
    have hs := contDiffAt_scale hx
    have h : ContDiffAt ℝ ∞
        (fun V : E4 => (!₂[scale V * V 0, scale V * V 1 / 2, height V] : E3)) x.1 := by
      unfold height
      refine (PiLp.contDiff_toLp (𝕜 := ℝ)).contDiffAt.comp x.1 (contDiffAt_pi.2 fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    exact (h.contMDiffAt.comp x contMDiff_coe_sphere.contMDiffAt).contMDiffWithinAt

variable {χ : ℝ → ℝ}

/-- The first piece of the stabilisation. -/
def fstPiece (χ : ℝ → ℝ) : Set S3 := {x | 0 ≤ x.1 3} ∪ place '' stabilisationModel χ

/-- The first piece in closed form. -/
theorem mem_fst_iff (ha : Antitone χ) (hχ : ∀ s, 1 / 16 ≤ s → χ s = 0) {x : S3} :
    x ∈ fstPiece χ ↔ InSide χ x.1 := by
  have hnn : ∀ s, 0 ≤ χ s := fun s => by
    rw [← hχ (max s (1 / 16)) (le_max_right _ _)]
    exact ha (le_max_left _ _)
  constructor
  · rintro (h | ⟨p, hp, rfl⟩)
    · exact Or.inl h
    · obtain ⟨h2, ht⟩ := unplace_spec (gap_place p)
      rw [unplace_place] at h2 ht
      by_cases h3 : 0 ≤ (place p).1 3
      · exact Or.inl h3
      have hh : 0 < height (place p).1 :=
        neg_pos.2 (mul_neg_of_pos_of_neg (div_pos (by norm_num) (gap_place p)) (not_le.1 h3))
      refine Or.inr ⟨gap_place p, ?_⟩
      rw [level, sub_nonpos]
      rcases hp with hp | hp | hp
      · linarith
      · exact (mul_nonpos_of_nonneg_of_nonpos hh.le (ht ▸ hp)).trans (hnn _)
      · rwa [h2, ht] at hp
  · rintro (h | ⟨hg, hl⟩)
    · exact Or.inl h
    · obtain ⟨h2, ht⟩ := unplace_spec hg
      refine Or.inr ⟨unplace x, Or.inr (Or.inr ?_), place_unplace hg⟩
      rw [h2, ht]
      exact sub_nonpos.1 hl

/-- The handle makes a stabilisation of the pair of hemispheres. -/
theorem isStabilisation_hemispheres (hs : ContDiff ℝ ∞ χ) (ha : Antitone χ) (h0 : 0 < χ 0)
    (hχ : ∀ s, 1 / 16 ≤ s → χ s = 0) :
    IsStabilisation {x : S3 | 0 ≤ x.1 3} {x | x.1 3 ≤ 0} (fstPiece χ) (closure (fstPiece χ)ᶜ) := by
  have key : ∀ p : E3, (place p).1 3 = -(‖chartVec p‖⁻¹ * p 2) := fun p => by
    simp [place, chartVec]
  have hpos : ∀ p : E3, 0 < ‖chartVec p‖⁻¹ := fun p =>
    inv_pos.2 (norm_pos_iff.2 (chartVec_ne_zero p))
  refine ⟨place, χ, hs, ha, h0, hχ, fun p => ⟨placeDiffeomorph, mem_univ p, fun _ _ => rfl⟩,
    Function.LeftInverse.injective unplace_place, ?_, ?_, rfl, rfl⟩ <;> ext p <;>
    simp only [mem_preimage, mem_ofPred_eq, key]
  · exact ⟨fun h => by nlinarith [hpos p], fun h => by nlinarith [hpos p]⟩
  · rw [neg_nonpos]
    exact mul_nonneg_iff_of_pos_left (hpos p)

end Manifold3.HemisphereTube
