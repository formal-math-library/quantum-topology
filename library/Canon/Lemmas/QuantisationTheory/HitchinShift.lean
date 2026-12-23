/-
Hitchin's formula on the affine chart of the projective line and the shift of the level.
-/
import Canon.QuantumRep.SUn.Prequantum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The shift of the level on the projective line

On the chart `ℂ` of the projective line the line bundle of degree one has, in a unitary frame, the
connection form `β = -(x dy - y dx) / (1 + |z|²)` with `dβ = -2 (1 + |z|²)⁻² dx dy`.  The
Fubini–Study metric is Kähler–Einstein and the anticanonical bundle is the square of the line
bundle.  With the deformation `J' v = -(1 + |z|²)⁻² v̄` the bivector of Hitchin is constant, and his
formula at zero Ricci potential is a multiple of `∇∇ - 2 a ∇ - 2 k a²`, `a = z̄ / (1 + |z|²)`.
Normalised with the shift `l` it has the second order symbol of Hitchin's operators at `k + l`,
and it solves the equation of deformation exactly for `l = 1`, half the index of the anticanonical
bundle.

## Main results

* `QuantisationTheory.HitchinShift.sphereOperator_sq`: the symbol at the shift `l`.
* `QuantisationTheory.HitchinShift.sphereOperator_equation_iff`: the equation holds exactly for the
  shift one.
-/

noncomputable section

namespace QuantisationTheory.HitchinShift

open QuantumRep.SUn
open scoped Manifold ContDiff ComplexConjugate

/-- The number `1 + |z|²`. -/
def denom (z : ℂ) : ℝ :=
  1 + (z.re * z.re + z.im * z.im)

theorem denom_pos (z : ℂ) : 0 < denom z := by
  have := mul_self_nonneg z.re
  have := mul_self_nonneg z.im
  unfold denom
  linarith

/-- The connection form of the line bundle of degree one in a unitary frame on the chart. -/
def sphereForm : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ := fun z =>
  (-(denom z)⁻¹) • (z.re • Complex.imCLM - z.im • Complex.reCLM)

/-- The curvature `2 (1 + |z|²)⁻² dx dy` of that connection. -/
def sphereCurvature (z A B : ℂ) : ℝ :=
  2 / denom z ^ 2 * (A.re * B.im - A.im * B.re)

/-- The deformation `J' v = -(1 + |z|²)⁻² v̄` of the complex structure. -/
def sphereVariation (z v : ℂ) : ℂ :=
  -((denom z ^ 2)⁻¹ : ℝ) * conj v

/-- The function `a = z̄ / (1 + |z|²)`, minus the `(1, 0)` part of the connection. -/
def slope (z : ℂ) : ℂ :=
  conj z * ((denom z)⁻¹ : ℝ)

/-- The unit of the holomorphic frame, in the unitary frame. -/
def sphereSection (k : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((-(k : ℝ) / 2 * Real.log (denom z) : ℝ) : ℂ)

/-- The covariant derivative along `∂/∂z`. -/
def sphereDz (k : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (covDeriv 𝓘(ℝ, ℂ) sphereForm k f z (1 : ℂ) -
    Complex.I * covDeriv 𝓘(ℝ, ℂ) sphereForm k f z Complex.I) / 2

/-- Hitchin's formula at zero Ricci potential, normalised with the shift `l`. -/
def sphereOperator (k l : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -Complex.I / (4 * ((k : ℂ) + l)) *
    (sphereDz k (sphereDz k f) z - 2 * slope z * sphereDz k f z - 2 * k * slope z ^ 2 * f z)

theorem sphereForm_apply (z v : ℂ) :
    (sphereForm z v : ℝ) = -(denom z)⁻¹ * (z.re * v.im - z.im * v.re) := rfl

theorem covDeriv_of_hasFDerivAt (k : ℕ) {f : ℂ → ℂ} {f' : ℂ →L[ℝ] ℂ} {z : ℂ}
    (h : HasFDerivAt f f' z) (v : ℂ) :
    covDeriv 𝓘(ℝ, ℂ) sphereForm k f z v =
      f' v + ((k : ℝ) * (-(denom z)⁻¹ * (z.re * v.im - z.im * v.re)) : ℝ) * Complex.I * f z := by
  rw [covDeriv, mfderiv_eq_fderiv, h.fderiv, sphereForm_apply]
  rfl

theorem hasFDerivAt_denom (z : ℂ) :
    HasFDerivAt denom ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
  have h := ((Complex.reCLM.hasFDerivAt (x := z)).mul (Complex.reCLM.hasFDerivAt (x := z))).add
    ((Complex.imCLM.hasFDerivAt (x := z)).mul (Complex.imCLM.hasFDerivAt (x := z)))
  refine (h.const_add 1).congr_fderiv ?_
  ext v
  simp
  ring

/-- **The curvature** of the form is `2 (1 + |z|²)⁻² dx dy`: `dβ = -` that. -/
theorem sphereForm_curvature (z : ℂ) :
    deriv (fun x : ℝ => (sphereForm (z + x) Complex.I : ℝ)) 0 -
      deriv (fun y : ℝ => (sphereForm (z + y * Complex.I) (1 : ℂ) : ℝ)) 0 =
        -sphereCurvature z 1 Complex.I := by
  have hd := (denom_pos z).ne'
  have hx : HasDerivAt (fun x : ℝ => -(denom (z + x))⁻¹ * (z.re + x))
      (-(-(2 * z.re) / denom z ^ 2) * z.re + -(denom z)⁻¹ * 1) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => z + (x : ℂ)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add z
    have h2 : HasDerivAt (fun x : ℝ => denom (z + x)) (2 * z.re) 0 := by
      simpa [Function.comp_def] using
        (hasFDerivAt_denom z).comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    exact ((h2.inv (by simpa using hd)).neg.mul
      ((hasDerivAt_id (0 : ℝ)).const_add z.re)).congr_deriv (by simp)
  have hy : HasDerivAt (fun y : ℝ => (denom (z + y * Complex.I))⁻¹ * (z.im + y))
      (-(2 * z.im) / denom z ^ 2 * z.im + (denom z)⁻¹ * 1) 0 := by
    have h1 : HasDerivAt (fun y : ℝ => z + (y : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).const_add z
    have h2 : HasDerivAt (fun y : ℝ => denom (z + y * Complex.I)) (2 * z.im) 0 := by
      simpa [Function.comp_def] using
        (hasFDerivAt_denom z).comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    exact ((h2.inv (by simpa using hd)).mul
      ((hasDerivAt_id (0 : ℝ)).const_add z.im)).congr_deriv (by simp)
  have e1 : (fun x : ℝ => (sphereForm (z + x) Complex.I : ℝ)) =
      fun x : ℝ => -(denom (z + x))⁻¹ * (z.re + x) := funext fun x => by rw [sphereForm_apply]; simp
  have e2 : (fun y : ℝ => (sphereForm (z + y * Complex.I) (1 : ℂ) : ℝ)) =
      fun y : ℝ => (denom (z + y * Complex.I))⁻¹ * (z.im + y) := funext fun y => by
    rw [sphereForm_apply]; simp; ring
  rw [e1, e2, hx.deriv, hy.deriv]
  simp only [sphereCurvature, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  field_simp
  rw [denom]
  ring

theorem hasFDerivAt_slope (z : ℂ) : ∃ a' : ℂ →L[ℝ] ℂ, HasFDerivAt slope a' z ∧
    (a' 1 - Complex.I * a' Complex.I) / 2 = -slope z ^ 2 ∧
    a' 1 + Complex.I * a' Complex.I = 2 * ((denom z ^ 2)⁻¹ : ℝ) := by
  have hi := (hasDerivAt_inv (denom_pos z).ne').comp_hasFDerivAt z (hasFDerivAt_denom z)
  have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := z)).mul
    (Complex.ofRealCLM.hasFDerivAt.comp z hi)
  refine ⟨_, h, ?_, ?_⟩
  · simp only [slope]
    simp
    field_simp [Complex.ofReal_ne_zero.2 (denom_pos z).ne']
    apply Complex.ext <;> simp [sq] <;> ring
  · simp
    field_simp [Complex.ofReal_ne_zero.2 (denom_pos z).ne']
    apply Complex.ext <;> simp [denom] <;> ring

theorem hasFDerivAt_sphereSection (k : ℕ) (z : ℂ) : ∃ s' : ℂ →L[ℝ] ℂ,
    HasFDerivAt (sphereSection k) s' z ∧ ∀ v : ℂ,
      s' v = sphereSection k z *
        ((-(k : ℝ) * (z.re * v.re + z.im * v.im) * (denom z)⁻¹ : ℝ) : ℂ) := by
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp z
    (((hasFDerivAt_denom z).log (denom_pos z).ne').const_mul (-(k : ℝ) / 2)))).cexp
  refine ⟨_, h, fun v => ?_⟩
  simp [sphereSection]
  ring

/-- **The frame is holomorphic**: `∇ s = -k a s dz`. -/
theorem covDeriv_sphereSection (k : ℕ) (z v : ℂ) :
    covDeriv 𝓘(ℝ, ℂ) sphereForm k (sphereSection k) z v =
      -(k : ℂ) * slope z * sphereSection k z * v := by
  obtain ⟨s', hs, e⟩ := hasFDerivAt_sphereSection k z
  rw [covDeriv_of_hasFDerivAt k hs, e, slope]
  have hz : conj z * v = ((z.re * v.re + z.im * v.im : ℝ) : ℂ) +
      ((z.re * v.im - z.im * v.re : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
    ring
  push_cast at hz ⊢
  linear_combination ((k : ℂ) * ((denom z : ℝ) : ℂ)⁻¹ * sphereSection k z) * hz

theorem sphereDz_sphereSection (k : ℕ) :
    sphereDz k (sphereSection k) = fun z => -(k : ℂ) * slope z * sphereSection k z := by
  funext z
  rw [sphereDz, covDeriv_sphereSection, covDeriv_sphereSection]
  linear_combination (-((k : ℂ) * slope z * sphereSection k z) / 2) * Complex.I_mul_I * (-1)

/-- The covariant derivative of a function times a section. -/
theorem covDeriv_mul (k : ℕ) {g s : ℂ → ℂ} {g' s' : ℂ →L[ℝ] ℂ} {z : ℂ} (hg : HasFDerivAt g g' z)
    (hs : HasFDerivAt s s' z) (v : ℂ) :
    covDeriv 𝓘(ℝ, ℂ) sphereForm k (fun q => g q * s q) z v =
      g' v * s z + g z * covDeriv 𝓘(ℝ, ℂ) sphereForm k s z v := by
  have h : HasFDerivAt (fun q => g q * s q) (g z • s' + s z • g') z := hg.mul hs
  rw [covDeriv_of_hasFDerivAt k h, covDeriv_of_hasFDerivAt k hs]
  simp
  ring

theorem sphereDz_mul (k : ℕ) {g s : ℂ → ℂ} {g' s' : ℂ →L[ℝ] ℂ} {z : ℂ} (hg : HasFDerivAt g g' z)
    (hs : HasFDerivAt s s' z) :
    sphereDz k (fun q => g q * s q) z =
      (g' 1 - Complex.I * g' Complex.I) / 2 * s z + g z * sphereDz k s z := by
  simp only [sphereDz, covDeriv_mul k hg hs]
  ring

theorem sphereDz_sphereDz_sphereSection (k : ℕ) (z : ℂ) :
    sphereDz k (sphereDz k (sphereSection k)) z =
      (k : ℂ) * (k + 1) * slope z ^ 2 * sphereSection k z := by
  obtain ⟨a', ha, hdz, -⟩ := hasFDerivAt_slope z
  obtain ⟨s', hs, -⟩ := hasFDerivAt_sphereSection k z
  rw [sphereDz_sphereSection]
  have h := sphereDz_mul k (ha.const_mul (-(k : ℂ))) hs
  rw [show sphereDz k (sphereSection k) z = _ from congrFun (sphereDz_sphereSection k) z] at h
  rw [h]
  simp only [smul_apply, smul_eq_mul]
  linear_combination (-(k : ℂ) * sphereSection k z) * hdz

/-- The value of the formula on the frame. -/
theorem sphereOperator_sphereSection (k l : ℕ) :
    sphereOperator k l (sphereSection k) = fun z =>
      -Complex.I / (4 * ((k : ℂ) + l)) * ((k : ℂ) * (k + 1)) * slope z ^ 2 * sphereSection k z := by
  funext z
  rw [sphereOperator, sphereDz_sphereDz_sphereSection, congrFun (sphereDz_sphereSection k) z]
  ring

/-- **The symbol**: on `f² s` at a zero of `f` the formula with shift `l` takes the value of
Hitchin's symbol at `k + l`, read through the `X` with `F(X, ·) = df`. -/
theorem sphereOperator_sq (k l : ℕ) {s : ℂ → ℂ} (hs : ContDiff ℝ ∞ s) {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (p X : ℂ) (hfp : f p = 0)
    (hX : ∀ Y, sphereCurvature p X Y = fderiv ℝ f p Y) :
    sphereOperator k l (fun q => ((f q ^ 2 : ℝ) : ℂ) * s q) p =
      -(((sphereCurvature p (sphereVariation p X) X : ℂ) + Complex.I *
          sphereCurvature p (sphereVariation p X) (Complex.I * X)) / 2) /
        (2 * ((k : ℂ) + l)) * s p := by
  let F : ℂ → ℂ := fun q => (f q : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hf
  have dF : ∀ q, HasFDerivAt F (fderiv ℝ F q) q := fun q =>
    (hF.differentiable (by simp) q).hasFDerivAt
  have ds : ∀ q, HasFDerivAt s (fderiv ℝ s q) q := fun q =>
    (hs.differentiable (by simp) q).hasFDerivAt
  let dz : ℂ → ℂ := fun q => (fderiv ℝ F q 1 - Complex.I * fderiv ℝ F q Complex.I) / 2
  have e0 : (fun q => ((f q ^ 2 : ℝ) : ℂ) * s q) = fun q => F q * (F q * s q) := by
    funext q
    simp [F]
    ring
  have e1 : sphereDz k (fun q => F q * (F q * s q)) =
      fun q => F q * (2 * dz q * s q + F q * sphereDz k s q) := by
    funext q
    have hm : HasFDerivAt (fun x => F x * s x) (F q • fderiv ℝ s q + s q • fderiv ℝ F q) q :=
      (dF q).mul (ds q)
    rw [sphereDz_mul k (dF q) hm, sphereDz_mul k (dF q) (ds q)]
    ring
  have hd : Differentiable ℝ fun q => 2 * dz q * s q + F q * sphereDz k s q := by
    have h1 : ContDiff ℝ ∞ fun q => fderiv ℝ F q := hF.fderiv_right le_rfl
    have h2 : ContDiff ℝ ∞ dz :=
      ((h1.clm_apply contDiff_const).sub
        (contDiff_const.mul (h1.clm_apply contDiff_const))).div_const _
    have h3 : ∀ v : ℂ, ContDiff ℝ ∞ fun q => covDeriv 𝓘(ℝ, ℂ) sphereForm k s q v := fun v => by
      have e : (fun q => covDeriv 𝓘(ℝ, ℂ) sphereForm k s q v) = fun q => fderiv ℝ s q v +
          ((k : ℝ) * (-(denom q)⁻¹ * (q.re * v.im - q.im * v.re)) : ℝ) * Complex.I * s q :=
        funext fun q => covDeriv_of_hasFDerivAt k (ds q) v
      have hre : ContDiff ℝ ∞ fun q : ℂ => q.re := Complex.reCLM.contDiff
      have him : ContDiff ℝ ∞ fun q : ℂ => q.im := Complex.imCLM.contDiff
      have hden : ContDiff ℝ ∞ denom := contDiff_const.add ((hre.mul hre).add (him.mul him))
      rw [e]
      exact ((hs.fderiv_right le_rfl).clm_apply contDiff_const).add
        (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
          ((hden.inv fun q => (denom_pos q).ne').neg.mul
            ((hre.mul contDiff_const).sub (him.mul contDiff_const))))).mul contDiff_const).mul hs)
    have h4 : ContDiff ℝ ∞ (sphereDz k s) :=
      ((h3 1).sub (contDiff_const.mul (h3 Complex.I))).div_const _
    exact (((contDiff_const.mul h2).mul hs).add (hF.mul h4)).differentiable (by simp)
  have hFp : F p = 0 := by simp [F, hfp]
  rw [sphereOperator, e0, e1, sphereDz_mul k (dF p) (hd p).hasFDerivAt]
  simp only [hFp, hfp, zero_pow two_ne_zero, Complex.ofReal_zero, zero_mul, mul_zero, add_zero,
    sub_zero]
  have hdz : dz p = ((fderiv ℝ f p 1 : ℝ) - Complex.I * (fderiv ℝ f p Complex.I : ℝ)) / 2 := by
    have h : HasFDerivAt F _ p :=
      Complex.ofRealCLM.hasFDerivAt.comp p (hf.differentiable (by simp) p).hasFDerivAt
    simp [dz, h.fderiv]
  change -Complex.I / (4 * ((k : ℂ) + l)) * (dz p * (2 * dz p * s p)) = _
  rw [hdz, ← hX, ← hX]
  simp only [sphereCurvature, sphereVariation]
  simp
  generalize (k : ℂ) + l = W
  have := Complex.ofReal_ne_zero.2 (denom_pos p).ne'
  field_simp
  ring_nf
  simp [Complex.I_sq, ← Complex.ofReal_pow]
  ring

/-- **The shift is one**: at every point but the centre the formula with shift `l` solves the
equation of deformation on the holomorphic frame exactly for `l = 1`.  So `k + n` with `n ≥ 2` in
place of `k + 1` fails where the anticanonical bundle is the square of the line bundle. -/
theorem sphereOperator_equation_iff (k l : ℕ) (hk : k ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    (∀ w w' w'' : ℂ, w' = Complex.I * w → w'' = sphereVariation z w →
      covDeriv 𝓘(ℝ, ℂ) sphereForm k (sphereSection k) z w'' +
        covDeriv 𝓘(ℝ, ℂ) sphereForm k (sphereOperator k l (sphereSection k)) z w' -
          Complex.I * covDeriv 𝓘(ℝ, ℂ) sphereForm k (sphereOperator k l (sphereSection k)) z w
        = 0) ↔ l = 1 := by
  obtain ⟨a', ha, -, hbar⟩ := hasFDerivAt_slope z
  obtain ⟨s', hs, -⟩ := hasFDerivAt_sphereSection k z
  set C : ℂ := -Complex.I / (4 * ((k : ℂ) + l)) * ((k : ℂ) * (k + 1)) with hC
  have hu : sphereOperator k l (sphereSection k) =
      fun q => C * (slope q * slope q) * sphereSection k q := by
    rw [sphereOperator_sphereSection]
    funext q
    simp only [hC]
    ring
  have hlin : ∀ w, a' w = (w.re : ℂ) * a' 1 + (w.im : ℂ) * a' Complex.I := fun w => by
    have e : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    have h := congrArg a' e
    rw [map_add, map_smul, map_smul] at h
    simpa [Complex.real_smul] using h
  have hg : HasFDerivAt (fun q => C * (slope q * slope q))
      (C • (slope z • a' + slope z • a')) z := (ha.mul ha).const_mul C
  have key : ∀ w : ℂ,
      covDeriv 𝓘(ℝ, ℂ) sphereForm k (sphereSection k) z (sphereVariation z w) +
        covDeriv 𝓘(ℝ, ℂ) sphereForm k (sphereOperator k l (sphereSection k)) z (Complex.I * w) -
          Complex.I * covDeriv 𝓘(ℝ, ℂ) sphereForm k (sphereOperator k l (sphereSection k)) z w =
      ((k : ℂ) - 4 * Complex.I * C) * slope z * sphereSection k z *
        ((denom z ^ 2)⁻¹ : ℝ) * conj w := by
    intro w
    rw [hu]
    simp only [covDeriv_mul k hg hs, covDeriv_sphereSection, smul_apply, add_apply, smul_eq_mul,
      sphereVariation]
    rw [hlin w, hlin (Complex.I * w)]
    have hc : conj w = (w.re : ℂ) - (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hw : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, hc]
    push_cast
    have hb := hbar
    push_cast at hb
    linear_combination (2 * C * slope z * sphereSection k z *
      (-Complex.I * (w.re : ℂ) - (w.im : ℂ))) * hb +
      (2 * C * slope z * sphereSection k z * (w.re : ℂ) * a' Complex.I -
        4 * C * slope z * sphereSection k z * ((denom z : ℂ) ^ 2)⁻¹ * (w.im : ℂ)) * Complex.I_mul_I
  have hkl : (k : ℂ) + l ≠ 0 := by
    exact_mod_cast (by omega : k + l ≠ 0)
  have hne : slope z * sphereSection k z * (((denom z ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hz)
      (Complex.ofReal_ne_zero.2 (inv_ne_zero (denom_pos z).ne'))) (Complex.exp_ne_zero _))
      (Complex.ofReal_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 (denom_pos z).ne')))
  have hval : (k : ℂ) - 4 * Complex.I * C = (k : ℂ) * ((l : ℂ) - 1) / ((k : ℂ) + l) := by
    simp only [hC]
    field_simp
    linear_combination ((k : ℂ) + 1) * Complex.I_mul_I
  constructor
  · intro h
    have h1 := (key 1).symm.trans (h 1 _ _ rfl rfl)
    rw [map_one, mul_one, mul_assoc, mul_assoc, ← mul_assoc (slope z)] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_right hne
    rw [hval, div_eq_zero_iff] at h2
    have h3 := ((mul_eq_zero.1 (h2.resolve_right hkl)).resolve_left (Nat.cast_ne_zero.2 hk))
    exact_mod_cast sub_eq_zero.1 h3
  · rintro rfl w w' w'' rfl rfl
    rw [key, hval]
    simp

end QuantisationTheory.HitchinShift

end
