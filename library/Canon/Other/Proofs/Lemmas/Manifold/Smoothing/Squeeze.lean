import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Squeezing a bounded homeomorphism

Let `P` be a continuous linear map to a normed space. The shrinking `x ↦ x / √(1 + ‖P x‖²)` takes
the whole space onto the slab `‖P x‖ < 1`. A homeomorphism `g` that moves every point a bounded
distance and fixes every point that is far out of proportion to `√(1 + ‖P x‖²)` becomes, conjugated
by the shrinking, a homeomorphism of compact support. With `P` the identity this squeezes a bounded
homeomorphism into the unit ball; with `P` a projection it squeezes one that is the identity at the
ends of a slab, leaving the kernel of `P` fixed.

## Main definitions

* `Canon.Smoothing.shrink`, `Canon.Smoothing.expand`: the shrinking and its inverse.
* `Canon.Smoothing.squeeze`: the squeezed homeomorphism.
-/

noncomputable section

open Metric Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] (P : V →L[ℝ] Y)

/-- The factor `√(1 + ‖P x‖²)` of the shrinking. -/
def shrinkFactor (x : V) : ℝ :=
  √(1 + ‖P x‖ ^ 2)

/-- The shrinking `x ↦ x / √(1 + ‖P x‖²)`. -/
def shrink (x : V) : V :=
  (shrinkFactor P x)⁻¹ • x

/-- The inverse `z ↦ z / √(1 - ‖P z‖²)` of the shrinking on the slab `‖P z‖ < 1`. -/
def expand (z : V) : V :=
  (√(1 - ‖P z‖ ^ 2))⁻¹ • z

/-- The slab that is the image of the shrinking. -/
def slab : Set V :=
  {z | ‖P z‖ < 1}

theorem isOpen_slab : IsOpen (slab P) :=
  isOpen_lt (continuous_norm.comp P.continuous) continuous_const

theorem one_le_shrinkFactor (x : V) : 1 ≤ shrinkFactor P x :=
  Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))

theorem shrinkFactor_pos (x : V) : 0 < shrinkFactor P x :=
  one_pos.trans_le (one_le_shrinkFactor P x)

theorem sq_shrinkFactor (x : V) : shrinkFactor P x ^ 2 = 1 + ‖P x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem norm_map_le_shrinkFactor (x : V) : ‖P x‖ ≤ shrinkFactor P x :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

theorem one_sub_sq_norm_map_shrink (x : V) :
    1 - ‖P (shrink P x)‖ ^ 2 = (shrinkFactor P x ^ 2)⁻¹ := by
  have h := shrinkFactor_pos P x
  rw [shrink, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h), mul_pow, inv_pow]
  field_simp
  linarith [sq_shrinkFactor P x]

theorem shrink_mem_slab (x : V) : shrink P x ∈ slab P := by
  have h := one_sub_sq_norm_map_shrink P x
  have h' : 0 < (shrinkFactor P x ^ 2)⁻¹ := inv_pos.2 (pow_pos (shrinkFactor_pos P x) 2)
  change ‖P (shrink P x)‖ < 1
  nlinarith [norm_nonneg (P (shrink P x))]

@[simp]
theorem expand_shrink (x : V) : expand P (shrink P x) = x := by
  rw [expand, one_sub_sq_norm_map_shrink, Real.sqrt_inv,
    Real.sqrt_sq (shrinkFactor_pos P x).le, inv_inv, shrink, smul_smul,
    mul_inv_cancel₀ (shrinkFactor_pos P x).ne', one_smul]

theorem shrink_expand {z : V} (hz : z ∈ slab P) : shrink P (expand P z) = z := by
  have hlt : 0 < 1 - ‖P z‖ ^ 2 := by
    have : ‖P z‖ < 1 := hz
    nlinarith [norm_nonneg (P z)]
  have hr := Real.sqrt_pos.2 hlt
  have hs : shrinkFactor P (expand P z) = (√(1 - ‖P z‖ ^ 2))⁻¹ := by
    rw [shrinkFactor, expand, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr), mul_pow, inv_pow, Real.sq_sqrt hlt.le, ← Real.sqrt_inv]
    congr 1
    field_simp
    ring
  rw [shrink, hs, inv_inv, expand, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

theorem continuous_shrink : Continuous (shrink P) :=
  ((Real.continuous_sqrt.comp (by fun_prop : Continuous fun x => 1 + ‖P x‖ ^ 2)).inv₀
    fun x => (shrinkFactor_pos P x).ne').smul continuous_id

theorem continuousOn_expand : ContinuousOn (expand P) (slab P) := by
  refine (ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun z hz => ?_).smul
    continuousOn_id
  have : ‖P z‖ < 1 := hz
  exact (Real.sqrt_pos.2 (by nlinarith [norm_nonneg (P z)])).ne'

/-- The shrinking of two points differs by their distance divided by the factor at the second
one, up to a constant that needs the first to be in proportion to its factor. -/
theorem norm_shrink_sub_le {R : ℝ} {a : V} (ha : ‖a‖ ≤ R * shrinkFactor P a) (b : V) :
    ‖shrink P a - shrink P b‖ ≤ (1 + R * ‖P‖) * ‖a - b‖ / shrinkFactor P b := by
  set s := shrinkFactor P
  have hb := shrinkFactor_pos P b
  have hA := shrinkFactor_pos P a
  have hlip : |s b - s a| ≤ ‖P‖ * ‖a - b‖ := by
    have key : (s b - s a) * (s b + s a) = (‖P b‖ - ‖P a‖) * (‖P b‖ + ‖P a‖) := by
      nlinarith [sq_shrinkFactor P a, sq_shrinkFactor P b]
    have h1 := norm_map_le_shrinkFactor P a
    have h2 := norm_map_le_shrinkFactor P b
    have h3 : |‖P b‖ - ‖P a‖| ≤ ‖P‖ * ‖a - b‖ :=
      (abs_norm_sub_norm_le _ _).trans (by rw [← map_sub, norm_sub_rev a]; exact P.le_opNorm _)
    have h := congrArg abs key
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < s b + s a),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖P b‖ + ‖P a‖)] at h
    nlinarith [abs_nonneg (‖P b‖ - ‖P a‖)]
  have hR : 0 ≤ R := nonneg_of_mul_nonneg_left ((norm_nonneg a).trans ha) hA
  have e : shrink P a - shrink P b = (s b)⁻¹ • (a - b) + ((s a)⁻¹ - (s b)⁻¹) • a := by
    simp only [shrink, s, smul_sub, sub_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb),
    inv_sub_inv hA.ne' hb.ne', abs_div, abs_of_pos (mul_pos hA hb)]
  have h2 : |s b - s a| / (s a * s b) * ‖a‖ ≤ R * ‖P‖ * ‖a - b‖ / s b := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hA hb) hb]
    calc |s b - s a| * ‖a‖ * s b ≤ ‖P‖ * ‖a - b‖ * (R * s a) * s b :=
          mul_le_mul_of_nonneg_right (mul_le_mul hlip ha (norm_nonneg _) (by positivity)) hb.le
      _ = R * ‖P‖ * ‖a - b‖ * (s a * s b) := by ring
  calc (s b)⁻¹ * ‖a - b‖ + |s b - s a| / (s a * s b) * ‖a‖
      ≤ (s b)⁻¹ * ‖a - b‖ + R * ‖P‖ * ‖a - b‖ / s b := add_le_add le_rfl h2
    _ = (1 + R * ‖P‖) * ‖a - b‖ / s b := by field_simp

/-- A map conjugated by the shrinking and extended by the identity outside the slab. -/
def squeezeFun (g : V → V) (z : V) : V :=
  open Classical in if z ∈ slab P then shrink P (g (expand P z)) else z

theorem squeezeFun_shrink (g : V → V) (x : V) :
    squeezeFun P g (shrink P x) = shrink P (g x) := by
  rw [squeezeFun, if_pos (shrink_mem_slab P x), expand_shrink]

theorem squeezeFun_of_notMem (g : V → V) {z : V} (hz : z ∉ slab P) : squeezeFun P g z = z :=
  if_neg hz

theorem squeezeFun_of_fixed {g : V → V} {z : V} (hz : g (expand P z) = expand P z) :
    squeezeFun P g z = z := by
  by_cases h : z ∈ slab P
  · rw [squeezeFun, if_pos h, hz, shrink_expand P h]
  · exact squeezeFun_of_notMem P g h

theorem squeezeFun_squeezeFun {g g' : V → V} (h : ∀ x, g (g' x) = x) (z : V) :
    squeezeFun P g (squeezeFun P g' z) = z := by
  by_cases hz : z ∈ slab P
  · rw [← shrink_expand P hz, squeezeFun_shrink, squeezeFun_shrink, h]
  · rw [squeezeFun_of_notMem P g' hz, squeezeFun_of_notMem P g hz]

theorem continuous_squeezeFun {g : V → V} (hg : Continuous g) {C R : ℝ}
    (hC : ∀ x, ‖g x - x‖ ≤ C) (hR : ∀ x, g x ≠ x → ‖g x‖ ≤ R * shrinkFactor P (g x)) :
    Continuous (squeezeFun P g) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  by_cases hz₀ : z₀ ∈ slab P
  · refine (continuousAt_congr ?_).2 ((continuous_shrink P).continuousAt.comp
      (hg.continuousAt.comp ((continuousOn_expand P).continuousAt
        ((isOpen_slab P).mem_nhds hz₀))))
    filter_upwards [(isOpen_slab P).mem_nhds hz₀] with z hz using if_pos hz
  · set R' := max R 0
    have hbound : ∀ z, ‖squeezeFun P g z - z‖ ≤ (1 + R' * ‖P‖) * C * √(1 - ‖P z‖ ^ 2) := by
      intro z
      have h0 : 0 ≤ (1 + R' * ‖P‖) * C * √(1 - ‖P z‖ ^ 2) := by positivity
      by_cases hz : z ∈ slab P
      · obtain ⟨x, rfl⟩ : ∃ x, shrink P x = z := ⟨_, shrink_expand P hz⟩
        rw [squeezeFun_shrink]
        by_cases hx : g x = x
        · simpa [hx] using h0
        · have hs := shrinkFactor_pos P x
          rw [one_sub_sq_norm_map_shrink, Real.sqrt_inv, Real.sqrt_sq hs.le, ← div_eq_mul_inv]
          refine (norm_shrink_sub_le P ((hR x hx).trans (mul_le_mul_of_nonneg_right
            (le_max_left R 0) (shrinkFactor_pos P _).le)) x).trans ?_
          gcongr
          exact hC x
      · simpa [squeezeFun_of_notMem P g hz] using h0
    have h0 : √(1 - ‖P z₀‖ ^ 2) = 0 := by
      refine Real.sqrt_eq_zero_of_nonpos ?_
      have : 1 ≤ ‖P z₀‖ := not_lt.1 hz₀
      nlinarith
    have hlim : Tendsto (fun z => squeezeFun P g z - z) (𝓝 z₀) (𝓝 0) := by
      refine squeeze_zero_norm hbound ?_
      have hc : Continuous fun z : V => (1 + R' * ‖P‖) * C * √(1 - ‖P z‖ ^ 2) := by fun_prop
      simpa [h0] using hc.tendsto z₀
    have h := hlim.add (continuous_id.tendsto z₀)
    rw [ContinuousAt, squeezeFun_of_notMem P g hz₀]
    simpa using h

/-- A homeomorphism that moves points a bounded distance, each moved point being in proportion to
its factor, conjugated by the shrinking: a homeomorphism that is the identity off the slab. -/
def squeeze (g : V ≃ₜ V) {C R : ℝ} (hC : ∀ x, ‖g x - x‖ ≤ C)
    (hR : ∀ x, g x ≠ x → ‖x‖ ≤ R * shrinkFactor P x) : V ≃ₜ V where
  toFun := squeezeFun P g
  invFun := squeezeFun P g.symm
  left_inv := squeezeFun_squeezeFun P g.symm_apply_apply
  right_inv := squeezeFun_squeezeFun P g.apply_symm_apply
  continuous_toFun := continuous_squeezeFun P g.continuous hC (R := R) fun x hx =>
    hR (g x) fun h => hx (g.injective h)
  continuous_invFun := continuous_squeezeFun P g.symm.continuous (C := C)
    (fun x => by rw [norm_sub_rev]; simpa using hC (g.symm x))
    (R := R) fun x hx => hR _ fun h => hx (by rw [g.apply_symm_apply] at h; exact h.symm)

@[simp]
theorem squeeze_shrink (g : V ≃ₜ V) {C R : ℝ} (hC : ∀ x, ‖g x - x‖ ≤ C)
    (hR : ∀ x, g x ≠ x → ‖x‖ ≤ R * shrinkFactor P x) (x : V) :
    squeeze P g hC hR (shrink P x) = shrink P (g x) :=
  squeezeFun_shrink P g x

/-- The squeezed homeomorphism is the identity outside a ball, whenever the moved points are in
proportion to their factors. -/
theorem squeeze_of_lt_norm (g : V ≃ₜ V) {C R : ℝ} (hC : ∀ x, ‖g x - x‖ ≤ C)
    (hR : ∀ x, g x ≠ x → ‖x‖ ≤ R * shrinkFactor P x) {z : V} (hz : R < ‖z‖) :
    squeeze P g hC hR z = z := by
  by_cases hs : z ∈ slab P
  swap
  · exact squeezeFun_of_notMem P g hs
  refine squeezeFun_of_fixed P ?_
  by_contra h
  have hle := hR _ h
  have hpos := shrinkFactor_pos P (expand P z)
  conv_rhs at hz => rw [← shrink_expand P hs, shrink, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hpos)]
  rw [inv_mul_eq_div, lt_div_iff₀ hpos] at hz
  exact absurd hle hz.not_ge

section Smooth

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Q : V →L[ℝ] W)

theorem contDiff_shrink : ContDiff ℝ ∞ (shrink Q) := by
  have h : ContDiff ℝ ∞ fun x => shrinkFactor Q x :=
    (contDiff_const.add (Q.contDiff.norm_sq ℝ)).sqrt fun x => by positivity
  exact (h.inv fun x => (shrinkFactor_pos Q x).ne').smul contDiff_id

theorem contDiffOn_expand : ContDiffOn ℝ ∞ (expand Q) (slab Q) := by
  intro z hz
  have hlt : 0 < 1 - ‖Q z‖ ^ 2 := by
    have : ‖Q z‖ < 1 := hz
    nlinarith [norm_nonneg (Q z)]
  have h : ContDiffAt ℝ ∞ (fun z => √(1 - ‖Q z‖ ^ 2)) z :=
    (contDiffAt_const.sub (Q.contDiff.contDiffAt.norm_sq ℝ)).sqrt hlt.ne'
  exact ((h.inv (Real.sqrt_pos.2 hlt).ne').smul contDiffAt_id).contDiffWithinAt

/-- The shrinking as a diffeomorphism onto the slab. -/
def shrinkPartialDiffeomorph : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) V V ∞ where
  toFun := shrink Q
  invFun := expand Q
  source := univ
  target := slab Q
  map_source' x _ := shrink_mem_slab Q x
  map_target' _ _ := mem_univ _
  left_inv' x _ := expand_shrink Q x
  right_inv' _ hz := shrink_expand Q hz
  open_source := isOpen_univ
  open_target := isOpen_slab Q
  contMDiffOn_toFun := (contDiff_shrink Q).contMDiff.contMDiffOn
  contMDiffOn_invFun := (contDiffOn_expand Q).contMDiffOn

theorem isLocalDiffeomorphAt_shrink (x : V) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (shrink Q) x :=
  ⟨shrinkPartialDiffeomorph Q, mem_univ _, fun _ _ => rfl⟩

theorem isLocalDiffeomorphAt_expand {z : V} (hz : z ∈ slab Q) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (expand Q) z :=
  ⟨(shrinkPartialDiffeomorph Q).symm, hz, fun _ _ => rfl⟩

end Smooth

end Canon.Smoothing
