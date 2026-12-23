import Canon.Lemmas.Manifold3.SeifertFibred.TubeEnd
import Canon.Lemmas.Torus.Automorphism
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Coordinates of a fibred solid torus off its core

Off the core a fibred solid torus is a product of the space of its fibres and a circle. The product
is given by norms and by an integral matrix of determinant one on the angles, and is smooth.

## Main results

* `Manifold3.contMDiffAt_dir`: the direction of a complex number is smooth.
* `Manifold3.exists_tubeCoordinate`: the coordinates.
-/

open Set Function Filter Topology Complex
open Jordan (dir)
open scoped Manifold ContDiff

namespace Manifold3

/-- The direction of a complex number that is not zero is smooth. -/
theorem contMDiffAt_dir {z : ℂ} (hz : z ≠ 0) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ dir z := by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => (log (w / z)).im) z := by
    refine imCLM.contDiff.contDiffAt.comp z (ContDiffAt.comp z (g := log) ?_
      (contDiff_id.div_const z).contDiffAt)
    rw [id_eq, div_self hz]
    exact (contDiffAt_log one_mem_slitPlane).restrict_scalars ℝ
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun w : ℂ => dir z * Circle.exp (log (w / z)).im) z :=
    contMDiffAt_const.mul (contMDiff_circleExp.contMDiffAt.comp z h1.contMDiffAt)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  refine Circle.ext ?_
  have h3 := norm_mul_exp_arg_mul_I (w / z)
  have h4 : (‖w / z‖ : ℂ) ≠ 0 := by simpa using div_ne_zero hw hz
  rw [Circle.coe_mul, Jordan.coe_dir hw, Jordan.coe_dir hz, Circle.coe_exp, log_im,
    ← mul_right_inj' h4, mul_left_comm, h3, norm_div, ofReal_div]
  have h5 : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  have h6 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  field_simp

/-- The map of `ℂ × S¹` given on the norms by `r` and on the directions by a matrix. -/
private noncomputable def polar (r : ℝ → ℝ) (a b c d : ℤ) (x : ℂ × Circle) : ℂ × Circle :=
  ((r ‖x.1‖ : ℂ) * (Torus.linMap a b c d (dir x.1, x.2)).1, (Torus.linMap a b c d (dir x.1, x.2)).2)

private theorem polar_polar {r r' : ℝ → ℝ} {a b c d a' b' c' d' : ℤ} {x : ℂ × Circle}
    (hr : 0 < r' ‖x.1‖) (hx : x.1 ≠ 0) (hrr : r (r' ‖x.1‖) = ‖x.1‖)
    (h : a * a' + b * c' = 1 ∧ a * b' + b * d' = 0 ∧ c * a' + d * c' = 0 ∧ c * b' + d * d' = 1) :
    polar r a b c d (polar r' a' b' c' d' x) = x := by
  simp only [polar, Jordan.dir_ofReal_mul hr, norm_mul, Circle.norm_coe, mul_one, norm_real,
    Real.norm_of_nonneg hr.le, hrr, Prod.mk.eta, Torus.linMap_comp, h.1, h.2.1, h.2.2.1, h.2.2.2,
    Torus.linMap_one, id_eq, Jordan.norm_mul_dir hx]

private theorem contMDiffAt_polar {r : ℝ → ℝ} {a b c d : ℤ} {x : ℂ × Circle} (hx : x.1 ≠ 0)
    (hr : ContDiffAt ℝ ∞ r ‖x.1‖) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ (polar r a b c d) x := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h1 := (Torus.contMDiff_linMap a b c d).contMDiffAt.comp x
    (((contMDiffAt_dir hx).comp x (contMDiffAt_fst (I := 𝓘(ℝ, ℂ)) (J := 𝓡 1))).prodMk
      contMDiffAt_snd)
  have h2 : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (fun y : ℂ × Circle => (r ‖y.1‖ : ℂ)) x :=
    (ofRealCLM.contDiff.contDiffAt.comp x.1 (hr.comp x.1 (contDiffAt_norm ℝ hx))).contMDiffAt.comp x
      contMDiffAt_fst
  have h3 := (contMDiff_coe_sphere (E := ℂ) (n := 1)).contMDiffAt.comp x (contMDiffAt_fst.comp _ h1)
  exact ((contDiff_mul (𝔸 := ℂ) (𝕜 := ℝ)).contMDiff.contMDiffAt.comp x (h2.prodMk_space h3)).prodMk
    (contMDiffAt_snd.comp _ h1)

/-- **Coordinates of a tube off its core**: the projection to the space of fibres and a
complementary angle. -/
theorem exists_tubeCoordinate {p : ℤ} {q : ℕ} (hpq : IsCoprime p q) (hq : q ≠ 0) :
    ∃ T : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod (𝓡 1)) (ℂ × Circle) (ℂ × Circle) ∞,
      T.source = {a | a.1 ≠ 0} ∧ T.target = {a | a.1 ≠ 0} ∧ ∀ a, (T a).1 = tubeProj p q a := by
  obtain ⟨α, β, h⟩ := hpq
  have hopen : IsOpen {a : ℂ × Circle | a.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have hr : ∀ a : ℂ × Circle, a.1 ≠ 0 → 0 < ‖a.1‖ := fun a ha => norm_pos_iff.2 ha
  have hrq : ∀ a : ℂ × Circle, a.1 ≠ 0 → 0 < ‖a.1‖ ^ (q : ℝ)⁻¹ := fun a ha => by
    have := hr a ha
    positivity
  let T : PartialEquiv (ℂ × Circle) (ℂ × Circle) :=
    { toFun := polar (· ^ q) q (-p) α β
      invFun := polar (· ^ (q : ℝ)⁻¹) β p (-α) q
      source := {a | a.1 ≠ 0}
      target := {a | a.1 ≠ 0}
      map_source' := fun a ha => mul_ne_zero (ofReal_ne_zero.2 (pow_pos (hr a ha) q).ne')
        (Circle.coe_ne_zero _)
      map_target' := fun a ha => mul_ne_zero (ofReal_ne_zero.2 (hrq a ha).ne')
        (Circle.coe_ne_zero _)
      left_inv' := fun a ha => polar_polar (r' := (· ^ q)) (pow_pos (hr a ha) q) ha
        (Real.pow_rpow_inv_natCast (norm_nonneg _) hq)
        ⟨by linear_combination h, by ring, by ring, by linear_combination h⟩
      right_inv' := fun a ha => polar_polar (r' := (· ^ (q : ℝ)⁻¹)) (hrq a ha) ha
        (Real.rpow_inv_natCast_pow (norm_nonneg _) hq)
        ⟨by linear_combination h, by ring, by ring, by linear_combination h⟩ }
  refine ⟨⟨T, hopen, hopen, fun a ha => ContMDiffAt.contMDiffWithinAt ?_,
    fun a ha => ContMDiffAt.contMDiffWithinAt ?_⟩, rfl, rfl, fun a => ?_⟩
  · exact contMDiffAt_polar ha (contDiffAt_id.pow q)
  · exact contMDiffAt_polar ha (Real.contDiffAt_rpow_const_of_ne (hr a ha).ne')
  · by_cases ha : a.1 = 0
    · rw [(tubeProj_eq_zero_iff hq).2 ha]
      simp [T, polar, ha, hq]
    · show (((‖a.1‖ ^ q : ℝ) : ℂ) * (dir a.1 ^ (q : ℤ) * a.2 ^ (-p) : Circle)) = a.1 ^ q * _
      conv_rhs => rw [← Jordan.norm_mul_dir ha]
      rw [mul_pow, zpow_natCast, Circle.coe_mul, Circle.coe_pow, ofReal_pow, mul_assoc]

end Manifold3
