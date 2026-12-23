/-
The lines of an ellipsoid on the three-sphere.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Sphere
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TorusMap

/-!
# The lines of ellipsoids

Off the short orbit the lines of the ellipsoid are coordinates of the three-sphere, in which the
contact form does not depend on the length `T` of the long orbit.

## Main results

* `SeibergWitten.HeegaardPlug.isLocalDiffeomorphAt_sphereLine`: the lines are coordinates.
* `SeibergWitten.HeegaardPlug.pullback_toricForm`: the contact form in these coordinates.
* `SeibergWitten.HeegaardPlug.sphereLine_eq_iff`: points on one line.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {T : ℝ} {p : ℂ × ℝ}

/-- The point of `ℝ⁴` with the complex coordinates `z` and `w`. -/
def pairPoint : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap ∘L
    .pi ![reCLM ∘L .fst ℝ ℂ ℂ, imCLM ∘L .fst ℝ ℂ ℂ, reCLM ∘L .snd ℝ ℂ ℂ, imCLM ∘L .snd ℝ ℂ ℂ]

theorem pairPoint_apply (z w : ℂ) : pairPoint (z, w) = !₂[z.re, z.im, w.re, w.im] := by
  ext i
  fin_cases i <;> rfl

theorem pairPoint_injective : Function.Injective pairPoint := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  rw [pairPoint_apply, pairPoint_apply] at h
  have h1 (i : Fin 4) := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x i) h
  exact Prod.ext (Complex.ext (h1 0) (h1 1)) (Complex.ext (h1 2) (h1 3))

theorem pairPoint_surjective : Function.Surjective pairPoint := fun x => by
  refine ⟨(⟨x 0, x 1⟩, ⟨x 2, x 3⟩), ?_⟩
  rw [pairPoint_apply]
  ext i
  fin_cases i <;> rfl

theorem norm_exp_two_pi_mul (t : ℝ) : ‖exp (2 * π * t * I)‖ = 1 := by
  have h := norm_exp_ofReal_mul_I (2 * π * t)
  push_cast at h
  exact h

/-- The complex coordinates of the points of a line. -/
def linePair (T : ℝ) (p : ℂ × ℝ) : ℂ × ℂ :=
  (exp (2 * π * p.2 * I) * (p.1 / 2), exp (2 * π * (p.2 / T) * I) * √(1 - ‖p.1‖ ^ 2 / 4))

theorem coe_sphereLine (hp : ‖p.1‖ ≤ 2) : (sphereLine T p).1 = pairPoint (linePair T p) := by
  rw [linePair, pairPoint_apply]
  simp only [sphereLine, max_eq_left hp]
  rfl

private theorem contDiffAt_sqrt_one_sub {q : ℂ} (hq : ‖q‖ < 2) :
    ContDiffAt ℝ ∞ (fun q : ℂ => √(1 - ‖q‖ ^ 2 / 4)) q :=
  (contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.div_const 4)).sqrt
    (by nlinarith [norm_nonneg q])

private theorem contDiffAt_linePair (T : ℝ) (hp : ‖p.1‖ < 2) : ContDiffAt ℝ ∞ (linePair T) p := by
  have h2 := (contDiffAt_sqrt_one_sub hp).comp p contDiff_fst.contDiffAt
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℝ => (p.2 : ℂ) := ofRealCLM.contDiff.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ fun p : ℂ × ℝ => exp (2 * π * p.2 * I) := by fun_prop
  have h5 : ContDiff ℝ ∞ fun p : ℂ × ℝ => exp (2 * π * (p.2 / T) * I) := by fun_prop
  exact ((h4.mul (contDiff_fst.div_const 2)).contDiffAt).prodMk
    (h5.contDiffAt.mul (ofRealCLM.contDiff.contDiffAt.comp p h2))

/-- The derivative of the complex coordinates. -/
private theorem exists_fderiv_linePair (T : ℝ) (hp : ‖p.1‖ < 2) : ∃ ρ : ℂ → ℝ, ∀ v : ℂ × ℝ,
    fderiv ℝ (linePair T) p v = (exp (2 * π * p.2 * I) * (π * v.2 * I * p.1 + v.1 / 2),
      exp (2 * π * (p.2 / T) * I) * (2 * π * (v.2 / T) * I * √(1 - ‖p.1‖ ^ 2 / 4) + ρ v.1)) := by
  have h1 := ((contDiffAt_sqrt_one_sub hp).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℂ × ℝ => (p.2 : ℂ)) (ofRealCLM ∘L .snd ℝ ℂ ℝ) p :=
    (ofRealCLM ∘L .snd ℝ ℂ ℝ).hasFDerivAt
  have h3 := ((h2.const_mul (2 * π : ℂ)).mul_const I).cexp.mul
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul_const (2⁻¹ : ℂ))
  have h4 := (((h2.mul_const (T⁻¹ : ℂ)).const_mul (2 * π : ℂ)).mul_const I).cexp.mul
    (ofRealCLM.hasFDerivAt.comp p (h1.comp p hasFDerivAt_fst))
  refine ⟨fderiv ℝ (fun q : ℂ => √(1 - ‖q‖ ^ 2 / 4)) p.1, fun v => ?_⟩
  have h5 := (h3.prodMk h4).fderiv
  refine (DFunLike.congr_fun h5 v).trans (Prod.ext ?_ ?_)
  · simp
    ring
  · simp [div_eq_mul_inv]
    ring

private theorem fderiv_coe_sphereLine (T : ℝ) (hp : ‖p.1‖ < 2) (v : ℂ × ℝ) :
    fderiv ℝ (fun p => (sphereLine T p).1) p v = pairPoint (fderiv ℝ (linePair T) p v) := by
  have h1 : (fun p => (sphereLine T p).1) =ᶠ[𝓝 p] pairPoint ∘ linePair T := by
    filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds hp] with p' hp'
      using coe_sphereLine (le_of_lt hp')
  rw [h1.fderiv_eq, fderiv_comp p pairPoint.differentiableAt
    ((contDiffAt_linePair T hp).differentiableAt (by simp)), pairPoint.fderiv]
  rfl

private theorem contMDiffAt_sphereLine (T : ℝ) (hp : ‖p.1‖ < 2) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (sphereLine T) p := by
  have h0 : pairPoint (linePair T p) ≠ 0 := by
    rw [← coe_sphereLine hp.le]
    exact ne_zero_of_mem_unit_sphere _
  have h1 := (Manifold.contMDiffAt_sphereRetraction h0).comp p
    (pairPoint.contDiff.contDiffAt.comp p (contDiffAt_linePair T hp)).contMDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds hp] with p' hp'
  rw [Function.comp_apply, Function.comp_apply, ← coe_sphereLine (le_of_lt hp'),
    Schoenflies.sphereRetraction_coe]

private theorem mvfderiv_coe_sphereLine (T : ℝ) (hp : ‖p.1‖ < 2) (v : ℂ × ℝ) :
    mvfderiv (𝓡 3) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      (sphereLine T p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (sphereLine T) p v) =
        pairPoint (fderiv ℝ (linePair T) p v) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [← fderiv_coe_sphereLine T hp, ← mfderiv_eq_fderiv]
  exact (DFunLike.congr_fun (mfderiv_comp p
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) _)
      ((contMDiffAt_sphereLine T hp).mdifferentiableAt (by simp))) v).symm

/-- **The lines** of the ellipsoid off the short orbit are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_sphereLine {T : ℝ} (hT : 0 < T) {p : ℂ × ℝ} (hp : ‖p.1‖ < 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (sphereLine T) p := by
  have h0 : 0 < √(1 - ‖p.1‖ ^ 2 / 4) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg p.1])
  let A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (sphereLine T) p
  have h1 : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨ρ, hρ⟩ := exists_fderiv_linePair T hp
    have h2 := mvfderiv_coe_sphereLine T hp v
    rw [show mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (sphereLine T) p v = 0 from hv, map_zero] at h2
    have h3 : fderiv ℝ (linePair T) p v = 0 := pairPoint_injective (h2.symm.trans (map_zero _).symm)
    rw [hρ, Prod.mk_eq_zero, mul_eq_zero_iff_left (exp_ne_zero _),
      mul_eq_zero_iff_left (exp_ne_zero _)] at h3
    have h4 : v.2 = 0 := by
      have h4 := congrArg im h3.2
      simpa [hT.ne', h0.ne'] using h4
    refine Prod.ext ?_ h4
    simpa [h4] using h3.1
  have h2 : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_
    ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) h2).1 h1⟩
  filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds hp] with p' hp'
    using contMDiffAt_sphereLine T hp'

/-- The contact form in the complex coordinates of the ambient space. -/
theorem toricForm_apply (T : ℝ) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {z w : ℂ}
    (hx : x.1 = pairPoint (z, w)) {v : TangentSpace (𝓡 3) x} {a b : ℂ}
    (hv : mvfderiv (𝓡 3)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v =
        pairPoint (a, b)) :
    toricForm T x ![v] = ((conj z * a).im + T * (conj w * b).im) / (2 * π) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h0 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) _
  let d (i : Fin 4) : ℝ := differential (𝓡 3)
    (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 i) x ![v]
  have h1 (i : Fin 4) : d i = pairPoint (a, b) i := by
    have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ)
        (EuclideanSpace.proj (𝕜 := ℝ) i) x.1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).mdifferentiableAt
    refine (differential_apply (h2.comp x h0) v).trans ?_
    refine (DFunLike.congr_fun (mfderiv_comp x h2 h0) v).trans ?_
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, ← hv]
    rfl
  have h2 : toricForm T x ![v] = (2 * π)⁻¹ * ((x.1 0 * d 1 - x.1 1 * d 0) +
    T * (x.1 2 * d 3 - x.1 3 * d 2)) := rfl
  simp only [h2, h1, hx, pairPoint_apply, Matrix.cons_val, mul_im, conj_re, conj_im]
  ring

private theorem conj_exp_mul (t : ℝ) (z w : ℂ) :
    conj (exp (t * I) * z) * (exp (t * I) * w) = conj z * w := by
  have h := norm_exp_ofReal_mul_I t
  rw [map_mul, mul_mul_mul_comm, Complex.conj_mul', h]
  simp

/-- In the coordinates of the lines the contact form does not depend on `T`. -/
theorem pullback_toricForm {T : ℝ} (hT : 0 < T) {p : ℂ × ℝ} (hp : ‖p.1‖ < 2) :
    pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (sphereLine T) (toricForm T) p = flatForm p := by
  ext v
  obtain ⟨v, rfl⟩ : ∃ v' : ℂ × ℝ, v = ![v'] := ⟨v 0, by funext i; fin_cases i; rfl⟩
  obtain ⟨ρ, hρ⟩ := exists_fderiv_linePair T hp
  have h1 : pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (sphereLine T) (toricForm T) p ![v] = toricForm T
      (sphereLine T p) ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (sphereLine T) p v] := by
    rw [pullback_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  have h2 := mvfderiv_coe_sphereLine T hp v
  rw [hρ] at h2
  have h3 := conj_exp_mul (2 * π * p.2)
  have h4 := conj_exp_mul (2 * π * (p.2 / T))
  push_cast at h3 h4
  refine h1.trans ((toricForm_apply T (coe_sphereLine hp.le) h2).trans
    (Eq.trans ?_ (flatForm_apply p v).symm))
  rw [h3, h4]
  have h5 : √(1 - ‖p.1‖ ^ 2 / 4) ^ 2 = 1 - ‖p.1‖ ^ 2 / 4 :=
    Real.sq_sqrt (by nlinarith [norm_nonneg p.1])
  have h6 : (conj (p.1 / 2) * (π * v.2 * I * p.1 + v.1 / 2)).im =
      2 * π * v.2 * (‖p.1‖ ^ 2 / 4) + (conj p.1 * v.1).im / 4 := by
    rw [Complex.sq_norm, normSq_apply, map_div₀, map_ofNat]
    simp
    ring
  have h7 : (conj (√(1 - ‖p.1‖ ^ 2 / 4) : ℂ) *
      (2 * π * (v.2 / T) * I * √(1 - ‖p.1‖ ^ 2 / 4) + ρ v.1)).im =
      2 * π * (v.2 / T) * √(1 - ‖p.1‖ ^ 2 / 4) ^ 2 := by
    simp
    ring
  rw [h6, h7, h5]
  field_simp
  ring

/-- Two points on lines are equal if one arises from the other by some returns to the page. -/
theorem sphereLine_eq_iff {T : ℝ} (hT : 0 < T) {p q : ℂ × ℝ} (hp : ‖p.1‖ < 2) (hq : ‖q.1‖ < 2) :
    sphereLine T p = sphereLine T q ↔
      ∃ k : ℤ, q = (exp (-(2 * π * k * T * I)) * p.1, p.2 + k * T) := by
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  rw [← Subtype.coe_inj, coe_sphereLine hp.le, coe_sphereLine hq.le, pairPoint_injective.eq_iff,
    linePair, linePair, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ‖p.1‖ = ‖q.1‖ := by
      have h := congrArg norm h1
      rw [norm_mul, norm_mul, norm_exp_two_pi_mul, norm_exp_two_pi_mul, norm_div, norm_div] at h
      simpa using h
    have h4 : (√(1 - ‖q.1‖ ^ 2 / 4) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_pos.2 (by nlinarith [norm_nonneg q.1])).ne'
    rw [h3] at h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_right_cancel₀ h4 h2)
    have h5 : (q.2 : ℂ) = p.2 - n * T := by
      have h : (p.2 / T : ℂ) = q.2 / T + n := by
        refine mul_left_cancel₀ two_pi_I_ne_zero ?_
        linear_combination hn
      field_simp at h
      linear_combination -h
    refine ⟨-n, Prod.ext ?_ (by simpa [sub_eq_add_neg] using congrArg re h5)⟩
    have h6 : exp (2 * π * p.2 * I) = exp (2 * π * q.2 * I) * exp (2 * π * n * T * I) := by
      rw [← Complex.exp_add, h5]
      ring_nf
    rw [h6, mul_assoc] at h1
    have h7 := mul_left_cancel₀ (exp_ne_zero _) h1
    push_cast
    rw [show (-(2 * π * -n * T * I) : ℂ) = 2 * π * n * T * I by ring]
    linear_combination -2 * h7
  · rintro ⟨k, rfl⟩
    have h1 : ‖exp (-(2 * π * k * T * I)) * p.1‖ = ‖p.1‖ := by
      have h := norm_exp_two_pi_mul (-(k * T))
      push_cast at h
      rw [norm_mul, show (-(2 * π * k * T * I) : ℂ) = 2 * π * -(k * T) * I by ring, h, one_mul]
    rw [h1]
    constructor
    · push_cast
      rw [mul_div_assoc, ← mul_assoc, ← Complex.exp_add]
      ring_nf
    · congr 1
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
      push_cast
      field_simp
      ring

theorem exists_eq_pairPoint (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ z w, x.1 = pairPoint (z, w) ∧ ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
  obtain ⟨⟨z, w⟩, h⟩ := pairPoint_surjective x.1
  refine ⟨z, w, h.symm, ?_⟩
  have h1 := EuclideanSpace.norm_sq_eq (pairPoint (z, w))
  rw [h, mem_sphere_zero_iff_norm.1 x.2, ← h, pairPoint_apply, Fin.sum_univ_four] at h1
  simp only [Complex.sq_norm, normSq_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val] at h1 ⊢
  linarith

/-- Every point lies on a line. -/
theorem exists_sphereLine_eq (hT : 0 < T) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {z w : ℂ}
    (hx : x.1 = pairPoint (z, w)) : ∃ p, ‖p.1‖ = 2 * ‖z‖ ∧ sphereLine T p = x := by
  obtain ⟨z', w', h1, h2⟩ := exists_eq_pairPoint x
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ pairPoint_injective (h1.symm.trans hx)
  let t : ℝ := T * (arg w' / (2 * π))
  have h3 : ‖2 * exp (2 * π * (-t : ℝ) * I) * z'‖ = 2 * ‖z'‖ := by
    rw [norm_mul, norm_mul, norm_exp_two_pi_mul]
    simp
  refine ⟨(2 * exp (2 * π * (-t : ℝ) * I) * z', t), h3, Subtype.ext ((coe_sphereLine
    (h3.trans_le (by nlinarith [norm_nonneg z', sq_nonneg ‖w'‖]))).trans ?_)⟩
  rw [h1, linePair, h3, show 1 - (2 * ‖z'‖) ^ 2 / 4 = ‖w'‖ ^ 2 by linarith,
    Real.sqrt_sq (norm_nonneg _)]
  congr 2
  · refine Eq.trans ?_ (one_mul z')
    rw [← Complex.exp_zero, ← add_neg_cancel (2 * π * t * I : ℂ), Complex.exp_add]
    push_cast
    ring_nf
  · refine Eq.trans ?_ (norm_mul_exp_arg_mul_I w')
    rw [mul_comm]
    congr 2
    have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
    simp only [t]
    push_cast
    field_simp

/-- The tube about the long orbit does not depend on `T`. -/
theorem mem_image_sphereLine_iff (hT : 0 < T) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {z w : ℂ} (hx : x.1 = pairPoint (z, w)) :
    x ∈ sphereLine T '' (ball 0 1 ×ˢ univ) ↔ ‖z‖ < 1 / 2 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp1 : ‖p.1‖ < 1 := mem_ball_zero_iff.1 hp.1
    rw [coe_sphereLine (by linarith), pairPoint_injective.eq_iff, linePair, Prod.mk.injEq] at hx
    rw [← hx.1, norm_mul, norm_exp_two_pi_mul, norm_div]
    simpa using by linarith
  · intro hz
    obtain ⟨p, hp, hpx⟩ := exists_sphereLine_eq hT hx
    exact ⟨p, ⟨mem_ball_zero_iff.2 (by linarith), trivial⟩, hpx⟩

end SeibergWitten.HeegaardPlug
