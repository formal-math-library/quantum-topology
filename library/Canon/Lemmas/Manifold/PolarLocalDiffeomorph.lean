/-
Local diffeomorphisms of normed spaces: the inverse function theorem, polar coordinates and
holomorphic functions.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Local diffeomorphisms of normed spaces

A smooth map of finite-dimensional normed spaces with bijective derivative at a point is a local
diffeomorphism there.  So are polar coordinates away from radius zero and holomorphic functions
at the points where the derivative is not zero.

## Main results

* `Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective`.
* `Manifold.isLocalDiffeomorphAt_of_analyticAt`.
* `Manifold.hasFDerivAt_polar`, `Manifold.bijective_fderiv_polar`.
-/

open Filter Topology Complex Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A smooth map with bijective derivative at a point is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_hasFDerivAt_bijective {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hd : HasFDerivAt f f' x) (hb : Bijective f') :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x :=
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (hf.mono fun _ h => h.contMDiffAt) (by rw [mfderiv_eq_fderiv, hd.fderiv]; exact hb)

/-- An analytic function with nonzero derivative is a local diffeomorphism of the plane. -/
theorem isLocalDiffeomorphAt_of_analyticAt {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hd : deriv f z ≠ 0) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z := by
  refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (hf.eventually_analyticAt.mono fun y hy => (hy.contDiffAt (n := ∞)).restrict_scalars ℝ)
    hf.differentiableAt.hasDerivAt.complexToReal_fderiv ?_
  exact ⟨fun a b h => mul_left_cancel₀ hd h, fun b => ⟨b / deriv f z, by
    show deriv f z * (b / deriv f z) = b
    exact mul_div_cancel₀ b hd⟩⟩

/-- Polar coordinates with angular speed `c`. -/
def polar (c : ℝ) (p : ℝ × ℝ) : ℂ := p.1 * Complex.exp ((c * p.2 : ℝ) * Complex.I)

theorem contDiff_polar (c : ℝ) : ContDiff ℝ ∞ (polar c) := by
  unfold polar
  exact (ofRealCLM.contDiff.comp contDiff_fst).mul
    ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const).cexp

/-- The derivative of polar coordinates. -/
def polarFDeriv (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  Complex.exp ((c * p.2 : ℝ) * Complex.I) •
    (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      ((c * p.1 : ℝ) * Complex.I) • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem hasFDerivAt_polar (c : ℝ) (p : ℝ × ℝ) : HasFDerivAt (polar c) (polarFDeriv c p) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 : ℂ))
      (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => ((c * q.2 : ℝ) : ℂ) * Complex.I)
      (((c : ℂ) * Complex.I) • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have h := (ofRealCLM.hasFDerivAt.comp p hasFDerivAt_snd).const_mul ((c : ℂ) * Complex.I)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    simp only [comp_apply, ofRealCLM_apply, ofReal_mul]
    ring
  refine (h1.mul h2.cexp).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [polarFDeriv, add_apply, smul_apply,
    smul_eq_mul, ContinuousLinearMap.comp_apply, ofRealCLM_apply, ofReal_mul]
  ring

/-- The derivative of polar coordinates is bijective away from radius zero. -/
theorem bijective_polarFDeriv {c : ℝ} {p : ℝ × ℝ} (hc : c ≠ 0) (hp : p.1 ≠ 0) :
    Bijective (polarFDeriv c p) := by
  have hcp : c * p.1 ≠ 0 := mul_ne_zero hc hp
  have key : ∀ v, polarFDeriv c p v =
      Complex.exp ((c * p.2 : ℝ) * Complex.I) * ⟨v.1, c * p.1 * v.2⟩ := fun v => by
    simp only [polarFDeriv, smul_apply, add_apply,
      smul_eq_mul, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
    congr 1
    apply Complex.ext <;> simp
  refine ⟨fun a b h => ?_, fun w => ?_⟩
  · rw [key, key] at h
    have h' := mul_left_cancel₀ (Complex.exp_ne_zero _) h
    exact Prod.ext (congrArg Complex.re h') (mul_left_cancel₀ hcp (congrArg Complex.im h'))
  · refine ⟨((w / Complex.exp ((c * p.2 : ℝ) * Complex.I)).re,
      (w / Complex.exp ((c * p.2 : ℝ) * Complex.I)).im / (c * p.1)), ?_⟩
    rw [key, mul_div_cancel₀ _ hcp, Complex.eta, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

theorem norm_polar (c : ℝ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : ‖polar c p‖ = p.1 := by
  rw [polar, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_of_nonneg hp, mul_one]

/-- Two values of polar coordinates of positive radius agree exactly if the radii agree and the
angles differ by full turns. -/
theorem polar_eq_iff {c : ℝ} {p q : ℝ × ℝ} (hp : 0 < p.1) (hq : 0 < q.1) :
    polar c p = polar c q ↔ p.1 = q.1 ∧ ∃ n : ℤ, c * p.2 = c * q.2 + n * (2 * Real.pi) := by
  constructor
  · intro h
    have h1 : p.1 = q.1 := by rw [← norm_polar c hp.le, h, norm_polar c hq.le]
    rw [polar, polar, h1] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (ofReal_ne_zero.2 hq.ne') h)
    refine ⟨h1, n, ?_⟩
    have := congrArg Complex.im hn
    simpa using this
  · rintro ⟨h1, n, hn⟩
    rw [polar, polar, h1]
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    rw [hn]
    push_cast
    ring

end Manifold

end
