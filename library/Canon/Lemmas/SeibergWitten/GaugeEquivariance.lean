/-
Smooth gauge transformations of a three-manifold with a frame act on configurations by the
product rule.
-/
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Canon.SeibergWitten.Gauge
import Canon.Lemmas.SeibergWitten.Spinor
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.Manifold.TorusComplexProduct

/-!
# Smooth gauge transformations on a three-manifold with a frame

On a Hausdorff, σ-compact three-manifold without boundary with a smooth frame, let `γ` be a
smooth function of modulus one and let the direction of the vector field `u` be smooth.  If `γ`
carries the configuration `c = (ψ, a)` of class `L²_1` to `c'`, for the spin-c structure of `u`,
then the weak derivatives of `c'` are those of `(γ⁻¹ ψ, a + 2 γ⁻¹ dγ)` given by the product
rule, and the one-form `γ⁻¹ dγ / i` is closed.

## Main results

* `SeibergWitten.re_conj_mul_frameDeriv`, `SeibergWitten.frameDeriv_eq_I_mul_im_mul`: the
  derivatives of a function of modulus one.
* `SeibergWitten.frameDeriv_im_conj_mul_frameDeriv_sub`: the one-form `γ⁻¹ dγ / i` is closed.
* `SeibergWitten.IsGaugeImage.exists_ae_jet_of_contMDiff`: the weak derivatives of the image of
  a configuration under a smooth gauge transformation.
-/

open Set Quaternion Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal ComplexConjugate

noncomputable section

namespace SeibergWitten

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

/-- The derivative along a vector field of a function `γ` of modulus one: `conj γ · e i γ` is
purely imaginary. -/
theorem re_conj_mul_frameDeriv {γ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ)
    (hγ1 : ∀ x, ‖γ x‖ = 1) (i : ι) (x : M) :
    (conj (γ x) * frameDeriv e i γ x).re = 0 := by
  have hd : MDifferentiableAt I 𝓘(ℝ, ℂ) γ x := hγ.mdifferentiableAt (by simp)
  have hdc : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => conj (γ y)) x :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ).mdifferentiableAt (by simp)
  have h1 : (fun y => conj (γ y) * γ y) = fun _ => (1 : ℂ) := by
    funext y
    rw [Complex.conj_mul', hγ1 y]
    norm_num
  have hc : frameDeriv e i (fun y => conj (γ y)) x = conj (frameDeriv e i γ x) :=
    frameDeriv_clm_apply e i (Complex.conjCLE : ℂ →L[ℝ] ℂ) hd
  have h2 := frameDeriv_fun_mul e i hdc hd
  rw [h1, frameDeriv_fun_const, hc] at h2
  have h3 := congrArg Complex.re h2
  simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    at h3 ⊢
  linarith

/-- The derivative along a vector field of a function `γ` of modulus one is `i θ γ` with the
real number `θ = Im (conj γ · e i γ)`. -/
theorem frameDeriv_eq_I_mul_im_mul {γ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ)
    (hγ1 : ∀ x, ‖γ x‖ = 1) (i : ι) (x : M) :
    frameDeriv e i γ x = Complex.I * ((conj (γ x) * frameDeriv e i γ x).im : ℂ) * γ x := by
  have hre := re_conj_mul_frameDeriv (e := e) hγ hγ1 i x
  have key : ∀ w : ℂ, w.re = 0 → γ x * w = Complex.I * (w.im : ℂ) * γ x := by
    intro w hw0
    have hw : w = Complex.I * (w.im : ℂ) := by
      apply Complex.ext
      · rw [hw0]
        simp
      · simp
    conv_lhs => rw [hw]
    ring
  have hgg : γ x * conj (γ x) = 1 := by
    rw [Complex.mul_conj', hγ1 x]
    norm_num
  rw [← key _ hre, ← mul_assoc, hgg, one_mul]

/-- The derivative along a vector field of the quaternion valued function
`Re z - Im z • N`, for a complex valued function `z` and a quaternion valued function `N`. -/
theorem frameDeriv_re_sub_im_smul {z : M → ℂ} {N : M → ℍ[ℝ]} {x : M}
    (hz : MDifferentiableAt I 𝓘(ℝ, ℂ) z x) (hN : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) N x) (i : ι) :
    frameDeriv e i (fun y => ((z y).re : ℍ[ℝ]) - (z y).im • N y) x =
      ((frameDeriv e i z x).re : ℍ[ℝ]) - (frameDeriv e i z x).im • N x
        - (z x).im • frameDeriv e i N x := by
  have hre : MDifferentiableAt I 𝓘(ℝ) (fun y => (z y).re) x :=
    Complex.reCLM.contMDiff.mdifferentiableAt (n := 1) one_ne_zero |>.comp x hz
  have him : MDifferentiableAt I 𝓘(ℝ) (fun y => -(z y).im) x :=
    (-Complex.imCLM).contMDiff.mdifferentiableAt (n := 1) one_ne_zero |>.comp x hz
  have hone : ∀ r : ℝ, (r : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) := fun r => by
    rw [← Quaternion.coe_mul_eq_smul, mul_one]
  have e1 : (fun y => ((z y).re : ℍ[ℝ]) - (z y).im • N y) =
      fun y => (z y).re • (1 : ℍ[ℝ]) + (-(z y).im) • N y := by
    funext y
    rw [hone, neg_smul, sub_eq_add_neg]
  have h1 : frameDeriv e i (fun y => (z y).re) x = (frameDeriv e i z x).re :=
    frameDeriv_clm_apply e i Complex.reCLM hz
  have h2 : frameDeriv e i (fun y => -(z y).im) x = -(frameDeriv e i z x).im :=
    frameDeriv_clm_apply e i (-Complex.imCLM) hz
  rw [e1, frameDeriv_fun_add e i (f := fun y => (z y).re • (1 : ℍ[ℝ]))
      (g := fun y => (-(z y).im) • N y) (hre.smul mdifferentiableAt_const) (him.smul hN),
    frameDeriv_fun_smul e i hre mdifferentiableAt_const, frameDeriv_fun_smul e i him hN,
    frameDeriv_fun_const, h1, h2, smul_zero, zero_add, hone]
  simp only [neg_smul]
  abel

end Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **The one-form `γ⁻¹ dγ / i` of a smooth function of modulus one is closed.**  On a manifold
without boundary with a smooth frame `e`, the real functions `θ k = Im (conj γ · e k γ)` satisfy
`e i (θ j) - e j (θ i) = ∑ k, c i j k * θ k` with the structure functions of the frame, which
says that the exterior derivative of the one-form with components `θ` vanishes on `e i, e j`. -/
theorem frameDeriv_im_conj_mul_frameDeriv_sub (he : IsLocalFrameOn I E ∞ e univ) {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1) (i j : Fin 3) (x : M) :
    frameDeriv e i (fun y => (conj (γ y) * frameDeriv e j γ y).im) x
        - frameDeriv e j (fun y => (conj (γ y) * frameDeriv e i γ y).im) x =
      ∑ k, structureFunction he i j k x * (conj (γ x) * frameDeriv e k γ x).im := by
  have hd : MDifferentiableAt I 𝓘(ℝ, ℂ) γ x := hγ.mdifferentiableAt (by simp)
  have hdc : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => conj (γ y)) x :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ).mdifferentiableAt (by simp)
  have hc : ∀ a, frameDeriv e a (fun y => conj (γ y)) x = conj (frameDeriv e a γ x) := fun a =>
    frameDeriv_clm_apply e a (Complex.conjCLE : ℂ →L[ℝ] ℂ) hd
  have hdd : ∀ b, MDifferentiableAt I 𝓘(ℝ, ℂ) (frameDeriv e b γ) x := fun b =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he b) hγ).mdifferentiableAt
      (by simp)
  -- the derivative of one component
  have key : ∀ a b, frameDeriv e a (fun y => (conj (γ y) * frameDeriv e b γ y).im) x =
      (conj (γ x) * frameDeriv e a (frameDeriv e b γ) x).im := by
    intro a b
    have h1 : frameDeriv e a (fun y => (conj (γ y) * frameDeriv e b γ y).im) x =
        (frameDeriv e a (fun y => conj (γ y) * frameDeriv e b γ y) x).im :=
      frameDeriv_clm_apply e a Complex.imCLM (hdc.mul (hdd b))
    rw [h1, frameDeriv_fun_mul e a hdc (hdd b), hc a, Complex.add_im]
    have h2 : (conj (frameDeriv e a γ x) * frameDeriv e b γ x).im = 0 := by
      rw [frameDeriv_eq_I_mul_im_mul (e := e) hγ hγ1 a x,
        frameDeriv_eq_I_mul_im_mul (e := e) hγ hγ1 b x]
      have hgg : conj (γ x) * γ x = 1 := by
        rw [Complex.conj_mul', hγ1 x]
        norm_num
      have h3 : conj (Complex.I * ((conj (γ x) * frameDeriv e a γ x).im : ℂ) * γ x)
          * (Complex.I * ((conj (γ x) * frameDeriv e b γ x).im : ℂ) * γ x) =
          (((conj (γ x) * frameDeriv e a γ x).im * (conj (γ x) * frameDeriv e b γ x).im : ℝ) : ℂ)
            * (conj (γ x) * γ x) := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [h3, hgg, mul_one, Complex.ofReal_im]
    rw [h2, add_zero]
  rw [key, key, ← Complex.sub_im, ← mul_sub, frameDeriv_frameDeriv_sub he i j hγ x,
    Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.real_smul, mul_left_comm, Complex.im_ofReal_mul]


/-- **The weak derivatives of the image of a configuration under a smooth gauge
transformation.**  On a Hausdorff, σ-compact three-manifold without boundary with a smooth
frame `e`, let the direction `n` of the vector field `u` be smooth and let `γ` be a smooth
function of modulus one which carries the configuration `c = (ψ, a)` of class `L²_1` to `c'`,
for the spin-c structure of `u`.  Then there are a real one-form `θ`, which is `γ⁻¹ dγ / i`,
and the derivatives `dθ` of its components, with
`dθ i j - dθ j i = ∑ k, c i j k * θ k` for the structure functions of the frame, such that
almost everywhere `c'`, with its weak derivatives, is `(conj γ ψ, a + 2 θ)` with the derivatives
`(-i θ j conj γ) ψ + (conj γ dψ j - Im (conj γ) ψ (e j n))` and `da j + 2 dθ j`: the weak
derivatives of `c'` are given by the product rule. -/
theorem IsGaugeImage.exists_ae_jet_of_contMDiff [T2Space M] [SigmaCompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1) {c c' : Configuration he}
    (h : IsGaugeImage he u γ c c') :
    ∃ (θ : M → Fin 3 → ℝ) (dθ : M → Fin 3 → Fin 3 → ℝ),
      (∀ x i j, dθ x i j - dθ x j i = ∑ k, structureFunction he i j k x * θ x k) ∧
      ∀ᵐ x ∂frameVolume e,
        c'.1 x = ((spinorSMul (direction he u x) (conj (γ x)) (c.1 x).1.1,
              (c.1 x).1.2 + (2 : ℝ) • θ x),
            fun j => (spinorSMul (direction he u x) (-Complex.I * θ x j * conj (γ x))
                  (c.1 x).1.1
                + (spinorSMul (direction he u x) (conj (γ x)) ((c.1 x).2 j).1
                  - (conj (γ x)).im • ((c.1 x).1.1 * frameDeriv e j
                      (fun y => imQ (direction he u y)) x)),
              ((c.1 x).2 j).2 + (2 : ℝ) • dθ x j)) := by
  have hμ := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨dγ, hd, hcar⟩ := h
  have hei : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M) :=
    fun i => contMDiff_totalSpace_of_isLocalFrameOn he i
  have hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => conj (γ x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ
  have hdγs : ∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (frameDeriv e i γ) := fun i =>
    contMDiff_frameDeriv (hei i) hγ
  have hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun x i => (conj (γ x) * frameDeriv e i γ x).im :=
    contMDiff_pi_space.2 fun i =>
      Complex.imCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hz (hdγs i))
  -- the field of directions as a field of imaginary quaternions
  obtain ⟨L, hL⟩ : ∃ L : (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ], ∀ v, L v = imQ v :=
    ⟨LinearMap.toContinuousLinearMap (IsLinearMap.mk' imQ ⟨imQ_add, imQ_smul⟩), fun v => rfl⟩
  have hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => imQ (direction he u x)) := by
    have h1 : (fun x => imQ (direction he u x)) = fun x => L (direction he u x) := by
      funext x
      rw [hL]
    rw [h1]
    exact L.contMDiff.comp hdir
  have hone : ∀ r : ℝ, (r : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) := fun r => by
    rw [← Quaternion.coe_mul_eq_smul, mul_one]
  have hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun x => ((conj (γ x)).re : ℍ[ℝ]) - (conj (γ x)).im • imQ (direction he u x)) := by
    have h1 : (fun x => ((conj (γ x)).re : ℍ[ℝ]) - (conj (γ x)).im • imQ (direction he u x)) =
        fun x => (conj (γ x)).re • (1 : ℍ[ℝ]) - (conj (γ x)).im • imQ (direction he u x) := by
      funext x
      rw [hone]
    rw [h1]
    exact ((Complex.reCLM.contMDiff.comp hz).smul contMDiff_const).sub
      ((Complex.imCLM.contMDiff.comp hz).smul hN)
  refine ⟨fun x i => (conj (γ x) * frameDeriv e i γ x).im,
    fun x j => frameDeriv e j (fun y i => (conj (γ y) * frameDeriv e i γ y).im) x,
    fun x i j => ?_, ?_⟩
  · -- the one-form is closed
    have hp : ∀ a b, frameDeriv e a (fun y i => (conj (γ y) * frameDeriv e i γ y).im) x b =
        frameDeriv e a (fun y => (conj (γ y) * frameDeriv e b γ y).im) x := fun a b =>
      (frameDeriv_clm_apply e a (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b)
        (hθ.mdifferentiableAt (by simp))).symm
    beta_reduce
    rw [hp, hp]
    exact frameDeriv_im_conj_mul_frameDeriv_sub he hγ hγ1 i j x
  · -- the weak derivatives of `γ` are the classical ones
    have hW1 : ∀ᵐ x ∂frameVolume e, ∀ i, dγ i x = frameDeriv e i γ x := by
      rw [ae_all_iff]
      exact fun i => (hd i).ae_eq (isWeakFrameDeriv_frameDeriv he i (hγ.of_le (by simp)))
    have hW2 : (fun x => (c'.1 x).1) =ᵐ[frameVolume e] fun x =>
        (spinorSMul (direction he u x) (conj (γ x)) (c.1 x).1.1,
          (c.1 x).1.2 + (2 : ℝ) • fun i => (conj (γ x) * frameDeriv e i γ x).im) := by
      filter_upwards [hcar, hW1] with x hx h1
      have hinv : (γ x)⁻¹ = conj (γ x) := Complex.inv_eq_conj (hγ1 x)
      refine Prod.ext ?_ (funext fun i => ?_)
      · show (c'.1 x).1.1 = _
        rw [hx.1, hinv]
      · show (c'.1 x).1.2 i = _
        rw [hx.2 i, hinv, h1 i]
        simp
    -- the weak derivatives of the configuration
    have hwψ : ∀ j, IsWeakFrameDeriv he j (fun x => (c.1 x).1.1) (fun x => ((c.1 x).2 j).1) :=
      fun j => (c.2 j).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
    have hwa : ∀ j, IsWeakFrameDeriv he j (fun x => (c.1 x).1.2) (fun x => ((c.1 x).2 j).2) :=
      fun j => (c.2 j).clm_comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
    have hFL : MemLp (fun x => c.1 x) 2 (frameVolume e) := Lp.memLp c.1
    have hψloc : LocallyIntegrable (fun x => (c.1 x).1.1) (frameVolume e) :=
      hFL.fst.fst.locallyIntegrable one_le_two
    -- the spinor, by the product rule
    have hS : ∀ j, IsWeakFrameDeriv he j
        (fun x => spinorSMul (direction he u x) (conj (γ x)) (c.1 x).1.1)
        (fun x => spinorSMul (direction he u x)
              (-Complex.I * ((conj (γ x) * frameDeriv e j γ x).im : ℂ) * conj (γ x))
              (c.1 x).1.1
            + (spinorSMul (direction he u x) (conj (γ x)) ((c.1 x).2 j).1
              - (conj (γ x)).im • ((c.1 x).1.1 * frameDeriv e j
                  (fun y => imQ (direction he u y)) x))) := fun j => by
      have h1 := (hwψ j).bilin_left (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip hq hψloc
      refine h1.congr (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · simp only [spinorSMul, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
      · have hd1 : MDifferentiableAt I 𝓘(ℝ, ℂ) γ x := hγ.mdifferentiableAt (by simp)
        have hdz : frameDeriv e j (fun y => conj (γ y)) x =
            -Complex.I * ((conj (γ x) * frameDeriv e j γ x).im : ℂ) * conj (γ x) := by
          have h2 : frameDeriv e j (fun y => conj (γ y)) x = conj (frameDeriv e j γ x) :=
            frameDeriv_clm_apply e j (Complex.conjCLE : ℂ →L[ℝ] ℂ) hd1
          rw [h2]
          conv_lhs => rw [frameDeriv_eq_I_mul_im_mul (e := e) hγ hγ1 j x]
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        have h3 := frameDeriv_re_sub_im_smul (e := e) (z := fun y => conj (γ y))
          (N := fun y => imQ (direction he u y)) (x := x) (hz.mdifferentiableAt (by simp))
          (hN.mdifferentiableAt (by simp)) j
        simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
        rw [h3, hdz]
        simp only [spinorSMul, mul_sub, mul_smul_comm]
        abel
    -- the one-form
    have hθw : ∀ j, IsWeakFrameDeriv he j
        (fun x => (c.1 x).1.2 + (2 : ℝ) • fun i => (conj (γ x) * frameDeriv e i γ x).im)
        (fun x => ((c.1 x).2 j).2
          + (2 : ℝ) • frameDeriv e j (fun y i => (conj (γ y) * frameDeriv e i γ y).im) x) :=
      fun j => (hwa j).add ((isWeakFrameDeriv_frameDeriv he j (hθ.of_le (by simp))).const_smul 2)
    have hW4 : ∀ᵐ x ∂frameVolume e, ∀ j, (c'.1 x).2 j =
        (spinorSMul (direction he u x)
              (-Complex.I * ((conj (γ x) * frameDeriv e j γ x).im : ℂ) * conj (γ x))
              (c.1 x).1.1
            + (spinorSMul (direction he u x) (conj (γ x)) ((c.1 x).2 j).1
              - (conj (γ x)).im • ((c.1 x).1.1 * frameDeriv e j
                  (fun y => imQ (direction he u y)) x)),
          ((c.1 x).2 j).2
            + (2 : ℝ) • frameDeriv e j (fun y i => (conj (γ y) * frameDeriv e i γ y).im) x) := by
      rw [ae_all_iff]
      intro j
      exact (c'.2 j).ae_eq (((hS j).prodMk (hθw j)).congr hW2.symm (ae_eq_refl _))
    filter_upwards [hW2, hW4] with x h2 h4
    exact Prod.ext h2 (funext h4)

end SeibergWitten
