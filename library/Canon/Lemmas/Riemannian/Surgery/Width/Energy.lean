/-
Energy densities of maps of the plane, and their change under changes of variable.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Energy and Hopf density of maps of the plane

For a map `u` of the plane into `E` and a field `G` of symmetric positive semidefinite forms on
`E`, the energy density is `a = (G(u_x, u_x) + G(u_y, u_y)) / 2` and the Hopf density is
`φ = (G(u_x, u_x) - G(u_y, u_y)) / 2 + i G(u_x, u_y)`.  After a change of variable with Beltrami
coefficient `μ` the energy density becomes `(a (1 + |μ|²) - 2 Re (φ μ̄)) / (1 - |μ|²)`.

## Main definitions

* `Riemannian.Width.meanDensity`, `hopfDensity`, `energy`.
* `Riemannian.Width.twist`: the energy density after a change of variable.

## Main results

* `Riemannian.Width.meanDensity_mul_det`: the energy density after a change of variable.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff
open StableMappingClass.Moduli

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (G : E → E →L[ℝ] E →L[ℝ] ℝ)

/-- The energy density `(G(u_x, u_x) + G(u_y, u_y)) / 2`. -/
def meanDensity (u : ℂ → E) (z : ℂ) : ℝ :=
  (G (u z) (fderiv ℝ u z 1) (fderiv ℝ u z 1) + G (u z) (fderiv ℝ u z I) (fderiv ℝ u z I)) / 2

/-- The Hopf density `(G(u_x, u_x) - G(u_y, u_y)) / 2 + i G(u_x, u_y)`. -/
def hopfDensity (u : ℂ → E) (z : ℂ) : ℂ :=
  ⟨(G (u z) (fderiv ℝ u z 1) (fderiv ℝ u z 1) - G (u z) (fderiv ℝ u z I) (fderiv ℝ u z I)) / 2,
    G (u z) (fderiv ℝ u z 1) (fderiv ℝ u z I)⟩

/-- The energy of a map of the plane. -/
def energy (u : ℂ → E) : ℝ :=
  ∫ z, meanDensity G u z

variable {G}

/-- A positive semidefinite symmetric form satisfies the Cauchy–Schwarz inequality. -/
theorem apply_sq_le {b : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ v w, b v w = b w v) (hp : ∀ v, 0 ≤ b v v)
    (v w : E) : b v w ^ 2 ≤ b v v * b w w := by
  have h := discrim_le_zero (a := b w w) (b := 2 * b v w) (c := b v v) fun t => by
    have h := hp (v + t • w)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs w v] at h
    nlinarith
  rw [discrim] at h
  nlinarith

/-- The energy density is non-negative. -/
theorem meanDensity_nonneg (hp : ∀ x v, 0 ≤ G x v v) (u : ℂ → E) (z : ℂ) :
    0 ≤ meanDensity G u z :=
  div_nonneg (add_nonneg (hp _ _) (hp _ _)) zero_le_two

/-- The energy density after a change of variable with Beltrami coefficient `μ`. -/
def twist (a : ℝ) (φ μ : ℂ) : ℝ :=
  (a * (1 + normSq μ) - 2 * (φ * conj μ).re) / (1 - normSq μ)

/-- Without change of variable nothing changes. -/
@[simp] theorem twist_zero (a : ℝ) (φ : ℂ) : twist a φ 0 = a := by
  simp [twist]

/-- **The change of variable at a point.**  If `e` has derivative `v ↦ p v + r v̄` at `z` with
`|r| < |p|`, the energy density of `u` at `e z` times the Jacobian is the twisted density of
`u ∘ e` at `z`. -/
theorem meanDensity_mul_det (hs : ∀ x v w, G x v w = G x w v) {u : ℂ → E} {e : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u (e z)) (he : DifferentiableAt ℝ e z)
    (hpos : normSq (wirtingerBar e z) < normSq (wirtinger e z)) :
    meanDensity G u (e z) * (fderiv ℝ e z).det =
      twist (meanDensity G (u ∘ e) z) (hopfDensity G (u ∘ e) z)
        (wirtingerBar e z / wirtinger e z) := by
  set p := wirtinger e z with hp
  set r := wirtingerBar e z with hr
  set U := fderiv ℝ u (e z) with hU
  have hc : ∀ v, fderiv ℝ (u ∘ e) z v =
      (fderiv ℝ e z v).re • U 1 + (fderiv ℝ e z v).im • U I := fun v => by
    rw [fderiv_comp z hu he, ContinuousLinearMap.comp_apply, ← hU, ← map_smul, ← map_smul,
      ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have hp0 : 0 < normSq p := (normSq_nonneg r).trans_lt hpos
  have hd0 : normSq p - normSq r ≠ 0 := by linarith
  have hre : (hopfDensity G (u ∘ e) z * conj (r / p)).re =
      (hopfDensity G (u ∘ e) z * (conj r * p)).re / normSq p := by
    rw [map_div₀, div_eq_mul_inv, inv_def, conj_conj, normSq_conj, ← div_ofReal_re]
    congr 1
    push_cast
    ring
  rw [det_fderiv, ← hp, ← hr, twist, normSq_div, hre,
    show (meanDensity G (u ∘ e) z * (1 + normSq r / normSq p) -
        2 * ((hopfDensity G (u ∘ e) z * (conj r * p)).re / normSq p)) / (1 - normSq r / normSq p) =
      (meanDensity G (u ∘ e) z * (normSq p + normSq r) -
        2 * (hopfDensity G (u ∘ e) z * (conj r * p)).re) / (normSq p - normSq r) by field_simp,
    eq_div_iff hd0]
  simp only [meanDensity, hopfDensity, Function.comp_apply, hc, fderiv_apply_one_eq,
    fderiv_apply_I_eq, ← hp, ← hr, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    hs (u (e z)) (U I) (U 1), mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im,
    I_re, I_im, normSq_apply, ← hU]
  ring

end Riemannian.Width
