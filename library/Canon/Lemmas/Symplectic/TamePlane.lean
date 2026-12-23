/-
A tame almost complex structure of the complex plane `ℂ²` that is not compatible.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.Symplectic.FloerModels
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Tame structures that are not compatible

In real dimension two every tame almost complex structure is compatible.  On `ℂ²` the structure
`v ↦ (i v₀ + a v̄₁, i v₁)` is tame for `|a| ≤ 1`, and it is compatible only for `a = 0`.

* `EmbeddedKahler.Models.twist a`: this structure.
* `EmbeddedKahler.Models.isAlmostComplexPath_twist`, `EmbeddedKahler.Models.inducedForm_twist_pos`,
  `EmbeddedKahler.Models.exists_inducedForm_twist_ne`: with a bump function for `a` it is a smooth
  path of tame structures, complex outside a compact set, that is not compatible.
-/

open Set Manifold HeegaardFloer
open scoped ContDiff InnerProductSpace

noncomputable section

namespace EmbeddedKahler.Models

/-- The almost complex structure `v ↦ (i v₀ + a v̄₁, i v₁)` of `ℂ²`. -/
def twist (a : ℝ) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi ![
    (Complex.I • (ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ)).restrictScalars ℝ +
      a • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj 1),
    (Complex.I • (ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ)).restrictScalars ℝ]

theorem twist_apply_zero (a : ℝ) (v : Fin 2 → ℂ) :
    twist a v 0 = Complex.I * v 0 + a * (starRingEnd ℂ) (v 1) := by
  simp [twist]

theorem twist_apply_one (a : ℝ) (v : Fin 2 → ℂ) : twist a v 1 = Complex.I * v 1 := by
  simp [twist]

theorem twist_twist (a : ℝ) (v : Fin 2 → ℂ) : twist a (twist a v) = -v := by
  funext j
  fin_cases j
  · simp only [Fin.zero_eta, twist_apply_zero, twist_apply_one, map_mul, Complex.conj_I,
      Pi.neg_apply]
    linear_combination v 0 * Complex.I_sq
  · simp only [Fin.mk_one, twist_apply_one, Pi.neg_apply]
    linear_combination v 1 * Complex.I_sq

theorem twist_zero (v : Fin 2 → ℂ) : twist 0 v = Complex.I • v := by
  funext j
  fin_cases j <;> simp [twist_apply_zero, twist_apply_one]

/-- The bump function at the origin of `ℂ²` that is one on the unit ball and has its support in
the ball of radius two. -/
def spaceBump : ContDiffBump (0 : Fin 2 → ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

theorem isAlmostComplexPath_twist :
    IsAlmostComplexPath 𝓘(ℝ, Fin 2 → ℂ) (X := Fin 2 → ℂ) fun _ p => twist (spaceBump p) := by
  refine ⟨fun _ _ p v => twist_twist (spaceBump p) v, ContMDiff.contMDiffOn fun a => ?_⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 2 → ℂ).tangent) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) => a.2.proj) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin 2 → ℂ))).comp contMDiff_snd
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 2 → ℂ).tangent) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) => (a.2.2 : Fin 2 → ℂ)) :=
    (contMDiff_snd_tangentBundle_modelSpace (Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)).comp contMDiff_snd
  have hf : ContDiff ℝ ∞ fun q : (Fin 2 → ℂ) × (Fin 2 → ℂ) => twist (spaceBump q.1) q.2 := by
    have hb : ContDiff ℝ ∞ fun q : (Fin 2 → ℂ) × (Fin 2 → ℂ) => spaceBump q.1 :=
      spaceBump.contDiff.comp contDiff_fst
    refine contDiff_pi.2 fun j => ?_
    fin_cases j
    · simp only [Fin.zero_eta, twist_apply_zero]
      have h0 : ContDiff ℝ ∞ fun q : (Fin 2 → ℂ) × (Fin 2 → ℂ) => q.2 0 := by fun_prop
      have h1 : ContDiff ℝ ∞ fun q : (Fin 2 → ℂ) × (Fin 2 → ℂ) => (starRingEnd ℂ) (q.2 1) :=
        Complex.conjCLE.contDiff.comp (by fun_prop)
      exact (contDiff_const.mul h0).add ((Complex.ofRealCLM.contDiff.comp hb).mul h1)
    · simp only [Fin.mk_one, twist_apply_one]
      exact contDiff_const.mul (by fun_prop)
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨h1.contMDiffAt, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact (hf.contMDiff.comp (h1.prodMk_space h3)).contMDiffAt

theorem inducedForm_flatEmb_two (p v w : Fin 2 → ℂ) :
    inducedForm (d := 2) ⇑(flatEmb 2) p v w =
      ((starRingEnd ℂ) (v 0) * w 0 + (starRingEnd ℂ) (v 1) * w 1).im := by
  simp only [inducedForm, differentialAt, mfderiv_flatEmb, symplecticForm, PiLp.inner_apply,
    Fin.sum_univ_two, flatEmb_apply, RCLike.inner_apply]
  rw [mul_comm (w 0), mul_comm (w 1)]

theorem inducedForm_twist_pos {a : ℝ} (ha : |a| ≤ 1) (p : Fin 2 → ℂ) {v : Fin 2 → ℂ}
    (hv : v ≠ 0) : 0 < inducedForm (d := 2) ⇑(flatEmb 2) p v (twist a v) := by
  rw [inducedForm_flatEmb_two, twist_apply_zero, twist_apply_one]
  have h : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    by_contra h
    refine hv (funext fun j => norm_eq_zero.1 ?_)
    fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  have h1 : |((starRingEnd ℂ) (v 0) * (a * (starRingEnd ℂ) (v 1))).im| ≤ ‖v 0‖ * ‖v 1‖ := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs]
    nlinarith [mul_nonneg (norm_nonneg (v 0)) (norm_nonneg (v 1))]
  have h2 : ∀ z : ℂ, ((starRingEnd ℂ) z * (Complex.I * z)).im = ‖z‖ ^ 2 := fun z => by
    rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.I_mul_im,
      Complex.ofReal_re]
  rw [mul_add, Complex.add_im, Complex.add_im, h2, h2]
  nlinarith [neg_abs_le ((starRingEnd ℂ) (v 0) * (a * (starRingEnd ℂ) (v 1))).im,
    sq_nonneg (‖v 0‖ - ‖v 1‖)]

theorem exists_inducedForm_twist_ne {a : ℝ} (ha : a ≠ 0) (p : Fin 2 → ℂ) :
    ∃ v w : Fin 2 → ℂ, inducedForm (d := 2) ⇑(flatEmb 2) p (twist a v) (twist a w) ≠
      inducedForm (d := 2) ⇑(flatEmb 2) p v w := by
  refine ⟨![1, 0], ![0, 1], ?_⟩
  simp only [inducedForm_flatEmb_two, twist_apply_zero, twist_apply_one]
  simpa using ha

end EmbeddedKahler.Models

end
