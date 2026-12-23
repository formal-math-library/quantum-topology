/-
An increasing function of the line which is differentiable and not smooth.
-/
import Canon.Lemmas.Manifold3.MappingTorus.Smooth
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# A map to the mapping torus of the shift that is not smooth

Composed with `(n, t) ↦ t - n`, the increasing bijection `s ↦ 2 s + s |s|` of the line gives a
map `ℤ × ℝ → ℝ` that has the fibres of the mapping torus of the shift and preserves orientation,
but is continuously differentiable only once.

## Main results

* `Manifold3.IntegerModel.exists_homeomorph_and_preserves_twoMulAddMulAbs`: this map is the
  quotient map of the mapping torus followed by a homeomorphism, and it preserves orientation.
-/

open scoped Manifold ContDiff Topology
open Module

namespace Manifold3.IntegerModel

attribute [local instance] IntegerModel.chartedSpace IntegerModel.isManifold

/-- The increasing function `s ↦ 2 s + s |s|` has derivative `2 + 2 |s|`. -/
theorem hasDerivAt_two_mul_add_mul_abs (s : ℝ) :
    HasDerivAt (fun s : ℝ => 2 * s + s * |s|) (2 + 2 * |s|) s := by
  have h : HasDerivAt (fun s : ℝ => s * |s|) (2 * |s|) s := by
    rcases lt_trichotomy s 0 with h | rfl | h
    · have h1 : (fun s : ℝ => s * |s|) =ᶠ[𝓝 s] fun s => -(s * s) := by
        filter_upwards [Iio_mem_nhds h] with x hx
        rw [abs_of_neg hx]
        ring
      have h2 : HasDerivAt (fun x : ℝ => -(x * x)) (-(1 * s + s * 1)) s :=
        ((hasDerivAt_id s).mul (hasDerivAt_id s)).neg
      refine (h2.congr_of_eventuallyEq h1).congr_deriv ?_
      rw [abs_of_neg h]
      ring
    · rw [hasDerivAt_iff_tendsto_slope]
      have h0 : Filter.Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simp only [abs_zero, mul_zero]
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [slope, sub_zero, vsub_eq_sub, abs_zero, mul_zero, smul_eq_mul]
      field_simp [show x ≠ 0 from hx]
    · have h1 : (fun s : ℝ => s * |s|) =ᶠ[𝓝 s] fun s => s * s := by
        filter_upwards [Ioi_mem_nhds h] with x hx
        rw [abs_of_pos hx]
      refine (((hasDerivAt_id s).mul (hasDerivAt_id s)).congr_of_eventuallyEq h1).congr_deriv ?_
      rw [abs_of_pos h]
      simp only [id_eq, one_mul, mul_one]
      ring
  have h' := ((hasDerivAt_id s).const_mul (2 : ℝ)).add h
  rw [mul_one] at h'
  exact h'

/-- The map `(n, t) ↦ φ (t - n)`, `φ s = 2 s + s |s|`, is the quotient map of the mapping torus of
the shift followed by a homeomorphism, and it preserves orientation. -/
theorem exists_homeomorph_and_preserves_twoMulAddMulAbs
    (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    (∃ e : MappingTorusB IntegerModel.shift.toHomeomorph ≃ₜ ℝ,
        (fun a : ℤ × ℝ => 2 * (a.2 - a.1) + (a.2 - a.1) * |a.2 - (a.1 : ℝ)|) =
          e ∘ MappingTorusB.mk IntegerModel.shift.toHomeomorph) ∧
      (IntegerModel.orientation.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) o)).Preserves
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) o)
        (fun a : ℤ × ℝ => 2 * (a.2 - a.1) + (a.2 - a.1) * |a.2 - (a.1 : ℝ)|) := by
  constructor
  · have hmono : StrictMono fun s : ℝ => 2 * s + s * |s| :=
      strictMono_of_deriv_pos fun s => by
        rw [(hasDerivAt_two_mul_add_mul_abs s).deriv]; positivity
    have hcont : Continuous fun s : ℝ => 2 * s + s * |s| := by fun_prop
    have hsurj : Function.Surjective fun s : ℝ => 2 * s + s * |s| := by
      refine hcont.surjective ?_ ?_
      · refine Filter.tendsto_atTop_mono' _ ?_ Filter.tendsto_id
        filter_upwards [Filter.eventually_ge_atTop 0] with x hx
        simp only [id_eq]
        nlinarith [abs_nonneg x, mul_nonneg hx (abs_nonneg x)]
      · refine Filter.tendsto_atBot_mono' _ ?_ Filter.tendsto_id
        filter_upwards [Filter.eventually_le_atBot 0] with x hx
        simp only [id_eq]
        nlinarith [abs_nonneg x, mul_nonpos_of_nonpos_of_nonneg hx (abs_nonneg x)]
    obtain ⟨e, he⟩ := exists_homeomorph_affine (u := 1) one_ne_zero
    refine ⟨e.trans (StrictMono.orderIsoOfSurjective _ hmono hsurj).toHomeomorph, ?_⟩
    funext a
    have h1 : e (MappingTorusB.mk IntegerModel.shift.toHomeomorph a) = a.2 - a.1 := by
      have := congrFun he a
      simp only [affine, Function.comp_apply] at this
      linarith
    show _ = _
    simp [h1]
  · intro a
    have h1 : (IntegerModel.orientation.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) o)).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) o) Prod.snd a :=
      Manifold.Orientation.preservesAt_snd_of_unique _ _ a rfl
    have hd := (hasDerivAt_two_mul_add_mul_abs (a.2 - a.1)).comp a.2
      ((hasDerivAt_id a.2).sub_const (a.1 : ℝ))
    rw [mul_one] at hd
    have h2 := Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd (by positivity)
      o
    refine (h2.comp h1 hd.differentiableAt.mdifferentiableAt
      mdifferentiableAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_discrete {a.1}).preimage continuous_fst).mem_nhds
      (show a ∈ Prod.fst ⁻¹' {a.1} from rfl)] with b hb
    have hb' : b.1 = a.1 := hb
    simp [hb']

end Manifold3.IntegerModel
