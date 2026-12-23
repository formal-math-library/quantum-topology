/-
The action of a complex function on triples for a field of complex structures, and on `L²_1`.
-/
import Canon.Lemmas.SeibergWitten.GaugeEquivariance
import Canon.Lemmas.SeibergWitten.TorusGaugeRotation
import Canon.Lemmas.SeibergWitten.CubeLinearization
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rotation of triples by a complex function, for a field of directions

A complex number `w` acts on triples `(φ, b, f)` of a spinor, a one-form and a function by
multiplying the spinor for the complex structure of a unit vector `n`
(`SeibergWitten.gaugeRotation`).  Here `n` is a field of unit vectors, as for the spin-c
structure of a vector field which is not a frame field: the action of a complex function on
classes of triples, its inverse, the square integrable classes, and on a compact manifold the
action of a smooth function on the Sobolev space `L²_1`, with the product rule.

## Main definitions and results

* `SeibergWitten.norm_gaugeRotation`: for a unit vector, a complex number of modulus one acts
  on triples by an isometry.
* `SeibergWitten.germRotationField μ n z`, `SeibergWitten.germRotationFieldEquiv`: the action of
  the complex function `z` on classes of triples, for the field of directions `n`.
* `SeibergWitten.memLp_gaugeRotation_field`: a function of modulus one preserves square
  integrability.
* `SeibergWitten.exists_frameSobolevJets_gaugeRotation_of_contMDiff`: on a compact manifold a smooth
  function acts on `L²_1`, with the product rule for the weak derivatives.
-/

open scoped Manifold ContDiff ENNReal ComplexConjugate
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

section Pointwise

/-- For a unit vector `n`, multiplication of a spinor by a complex number of modulus one, for
the complex structure of `n`, preserves the norm. -/
theorem norm_spinorSMul {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {z : ℂ}
    (hz : ‖z‖ = 1) (ψ : ℍ[ℝ]) : ‖spinorSMul n z ψ‖ = ‖ψ‖ := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have hq : ‖((z.re : ℍ[ℝ]) - z.im • imQ n)‖ = 1 := by
    have h2 : ‖((z.re : ℍ[ℝ]) - z.im • imQ n)‖ * ‖((z.re : ℍ[ℝ]) - z.im • imQ n)‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      linear_combination h1 + z.im ^ 2 * hn
    nlinarith [norm_nonneg ((z.re : ℍ[ℝ]) - z.im • imQ n)]
  unfold spinorSMul
  rw [norm_mul, hq, mul_one]

/-- For a unit vector `n`, a complex number of modulus one acts on triples by an isometry. -/
theorem norm_gaugeRotation {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {z : ℂ}
    (hz : ‖z‖ = 1) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : ‖gaugeRotation n z v‖ = ‖v‖ := by
  rw [gaugeRotation_apply, Prod.norm_def, Prod.norm_def, norm_spinorSMul hn hz]
  rfl

/-- For a unit vector `n`, acting on triples by `w` and then by `w'` is acting by the
product. -/
theorem gaugeRotation_gaugeRotation_of_unit {n : Fin 3 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (w w' : ℂ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    gaugeRotation n w' (gaugeRotation n w v) = gaugeRotation n (w * w') v := by
  refine Prod.ext ?_ rfl
  exact spinorSMul_spinorSMul hn w w' v.1

end Pointwise

section Germs

variable {X : Type*} [MeasurableSpace X]

/-- The action of a complex function `z` on classes of triples `(φ, b, f)` modulo equality
almost everywhere, for the field of directions `n`: the class of `g` goes to the class of
`x ↦ z x · g x`, the spinor being multiplied by `z x` for the complex structure of `n x`
(`SeibergWitten.gaugeRotation`). -/
def germRotationField (μ : Measure X) (n : X → Fin 3 → ℝ) (z : X → ℂ) :
    (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ[ℝ] (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) where
  toFun g := Germ.map₂ (fun (p : (Fin 3 → ℝ) × ℂ) v => gaugeRotation p.1 p.2 v)
    ((fun x => (n x, z x) : X → (Fin 3 → ℝ) × ℂ) : (ae μ).Germ ((Fin 3 → ℝ) × ℂ)) g
  map_add' g g' := by
    refine Germ.inductionOn₂ g g' fun f f' => ?_
    exact congrArg _ (funext fun x => map_add _ _ _)
  map_smul' c g := by
    refine Germ.inductionOn g fun f => ?_
    exact congrArg _ (funext fun x => map_smul _ _ _)

/-- The action of a complex function on the class of a function of triples. -/
theorem germRotationField_coe (μ : Measure X) (n : X → Fin 3 → ℝ) (z : X → ℂ)
    (f : X → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    germRotationField μ n z (f : (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) =
      ((fun x => gaugeRotation (n x) (z x) (f x) : X → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :=
  rfl

/-- For the constant field of directions of the third basis vector this is the action
`SeibergWitten.germRotation`. -/
theorem germRotationField_const (μ : Measure X) (z : X → ℂ) :
    germRotationField μ (fun _ => Pi.single 2 1) z = germRotation μ z :=
  LinearMap.ext fun g => Germ.inductionOn g fun _ => rfl

/-- For a field of unit vectors, acting by `z` and then by `z'` is the identity on classes if
`z * z' = 1` almost everywhere. -/
theorem germRotationField_germRotationField {μ : Measure X} {n : X → Fin 3 → ℝ}
    (hn : ∀ x, n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 = 1) {z z' : X → ℂ}
    (h : ∀ᵐ x ∂μ, z x * z' x = 1) (g : (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    germRotationField μ n z' (germRotationField μ n z g) = g := by
  refine Germ.inductionOn g fun f => ?_
  rw [germRotationField_coe, germRotationField_coe]
  apply Germ.coe_eq.mpr
  filter_upwards [h] with x hx
  rw [gaugeRotation_gaugeRotation_of_unit (hn x), hx, gaugeRotation_one]

/-- The action on classes of triples of a complex function `z` with inverse `z'` almost
everywhere, for a field of unit vectors, as a linear equivalence. -/
def germRotationFieldEquiv (μ : Measure X) (n : X → Fin 3 → ℝ)
    (hn : ∀ x, n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 = 1) (z z' : X → ℂ)
    (h : ∀ᵐ x ∂μ, z x * z' x = 1) :
    (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ] (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  LinearEquiv.ofLinearMap (germRotationField μ n z) (germRotationField μ n z')
    (LinearMap.ext fun g => germRotationField_germRotationField hn
      (h.mono fun x hx => by rw [mul_comm]; exact hx) g)
    (LinearMap.ext fun g => germRotationField_germRotationField hn h g)

/-- The linear equivalence of classes of triples given by `z` acts as `z`. -/
theorem germRotationFieldEquiv_apply (μ : Measure X) (n : X → Fin 3 → ℝ)
    (hn : ∀ x, n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 = 1) (z z' : X → ℂ)
    (h : ∀ᵐ x ∂μ, z x * z' x = 1) (g : (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    germRotationFieldEquiv μ n hn z z' h g = germRotationField μ n z g :=
  rfl

/-- A function of triples multiplied pointwise by a measurable complex function of modulus one,
for a measurable field of unit vectors, stays square integrable. -/
theorem memLp_gaugeRotation_field {μ : Measure X} {n : X → Fin 3 → ℝ}
    (hnm : AEStronglyMeasurable n μ) (hn : ∀ x, n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 = 1)
    {z : X → ℂ} (hzm : AEStronglyMeasurable z μ) (hz : ∀ᵐ x ∂μ, ‖z x‖ = 1)
    {f : X → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun x => gaugeRotation (n x) (z x) (f x)) 2 μ := by
  obtain ⟨L, hL⟩ : ∃ L : (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ], ∀ v, L v = imQ v :=
    ⟨LinearMap.toContinuousLinearMap (IsLinearMap.mk' imQ ⟨imQ_add, imQ_smul⟩), fun v => rfl⟩
  have hN : AEStronglyMeasurable (fun x => imQ (n x)) μ := by
    have h1 : (fun x => imQ (n x)) = fun x => L (n x) := funext fun x => (hL _).symm
    rw [h1]
    exact L.continuous.comp_aestronglyMeasurable hnm
  have hmeas : AEStronglyMeasurable (fun x => gaugeRotation (n x) (z x) (f x)) μ := by
    simp only [gaugeRotation_apply, spinorSMul]
    exact (hf.1.fst.mul ((Quaternion.continuous_coe.comp_aestronglyMeasurable
      (Complex.continuous_re.comp_aestronglyMeasurable hzm)).sub
        ((Complex.continuous_im.comp_aestronglyMeasurable hzm).smul hN))).prodMk hf.1.snd
  refine hf.congr_norm hmeas ?_
  filter_upwards [hz] with x hx
  rw [norm_gaugeRotation (hn x) hx]

end Germs

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- A smooth field of vectors of `ℝ³` is a smooth field of imaginary quaternions. -/
theorem contMDiff_imQ {n : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => imQ (n x)) := by
  obtain ⟨L, hL⟩ : ∃ L : (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ], ∀ v, L v = imQ v :=
    ⟨LinearMap.toContinuousLinearMap (IsLinearMap.mk' imQ ⟨imQ_add, imQ_smul⟩), fun v => rfl⟩
  have h1 : (fun x => imQ (n x)) = fun x => L (n x) := funext fun x => (hL _).symm
  rw [h1]
  exact L.contMDiff.comp hn

/-- The quaternion `Re z - Im z • n` by which the complex number `z` multiplies spinors, for
the complex structure of `n`, is a smooth field if `z` and `n` are smooth. -/
theorem contMDiff_re_sub_im_smul_imQ {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) {z : M → ℂ} (hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ z) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => ((z x).re : ℍ[ℝ]) - (z x).im • imQ (n x)) := by
  have hone : ∀ r : ℝ, (r : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) := fun r => by
    rw [← Quaternion.coe_mul_eq_smul, mul_one]
  have h1 : (fun x => ((z x).re : ℍ[ℝ]) - (z x).im • imQ (n x)) =
      fun x => (z x).re • (1 : ℍ[ℝ]) - (z x).im • imQ (n x) := by
    funext x
    rw [hone]
  rw [h1]
  exact ((Complex.reCLM.contMDiff.comp hz).smul contMDiff_const).sub
    ((Complex.imCLM.contMDiff.comp hz).smul (contMDiff_imQ hn))

/-- The derivative of the quaternion of the inverse of a smooth function `γ` of modulus one,
for a smooth field of directions `n`: a spinor `φ` times the derivative along `e j` of
`Re (conj γ) - Im (conj γ) • n` is the multiple of `φ` by `-i θ j (conj γ)`, with
`θ j = Im (conj γ · e j γ)`, minus `Im (conj γ)` times `φ` times the derivative of `n`. -/
theorem mul_frameDeriv_conj_re_sub_im_smul {γ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ)
    (hγ1 : ∀ x, ‖γ x‖ = 1) {n : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (j : Fin 3) (x : M) (φ : ℍ[ℝ]) :
    φ * frameDeriv e j (fun y => ((conj (γ y)).re : ℍ[ℝ]) - (conj (γ y)).im • imQ (n y)) x =
      spinorSMul (n x) (-Complex.I * ((conj (γ x) * frameDeriv e j γ x).im : ℂ) * conj (γ x)) φ
        - (conj (γ x)).im • (φ * frameDeriv e j (fun y => imQ (n y)) x) := by
  have hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => conj (γ x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ
  have hd1 : MDifferentiableAt I 𝓘(ℝ, ℂ) γ x := hγ.mdifferentiableAt (by simp)
  have hdz : frameDeriv e j (fun y => conj (γ y)) x =
      -Complex.I * ((conj (γ x) * frameDeriv e j γ x).im : ℂ) * conj (γ x) := by
    have h2 : frameDeriv e j (fun y => conj (γ y)) x = conj (frameDeriv e j γ x) :=
      frameDeriv_clm_apply e j (Complex.conjCLE : ℂ →L[ℝ] ℂ) hd1
    rw [h2]
    conv_lhs => rw [frameDeriv_eq_I_mul_im_mul (e := e) hγ hγ1 j x]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have h3 := frameDeriv_re_sub_im_smul (e := e) (z := fun y => conj (γ y))
    (N := fun y => imQ (n y)) (x := x) (hz.mdifferentiableAt (by simp))
    ((contMDiff_imQ hn).mdifferentiableAt (by simp)) j
  rw [h3, hdz]
  simp only [spinorSMul, mul_sub, mul_smul_comm]

end Smooth

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **Multiplication by a smooth function preserves `L²_1` on a compact manifold.**  Let `M` be
a compact Hausdorff manifold without boundary with a smooth frame, `n` a smooth field of
vectors of `ℝ³` and `z` a smooth complex function.  For every element `J` of `L²_1`, the triple
`(φ, b, f)` with its weak derivatives, there is an element of `L²_1` given by `(z φ, b, f)`,
the spinor being multiplied for the complex structure of `n`, with the derivatives
`(z dφ i + φ (e i q), db i, df i)` of the product rule, where `q = Re z - Im z • n` is the
quaternion by which `z` multiplies spinors. -/
theorem exists_frameSobolevJets_gaugeRotation_of_contMDiff [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) {z : M → ℂ} (hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ z)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    ∃ J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he),
      ∀ᵐ x ∂frameVolume e, J'.1 x =
        (gaugeRotation (n x) (z x) (J.1 x).1,
          fun i => gaugeRotation (n x) (z x) ((J.1 x).2 i)
            + ((J.1 x).1.1 * frameDeriv e i
                (fun y => ((z y).re : ℍ[ℝ]) - (z y).im • imQ (n y)) x, 0, 0)) := by
  have hμ := isLocallyFiniteMeasure_frameVolume he
  set q : M → ℍ[ℝ] := fun y => ((z y).re : ℍ[ℝ]) - (z y).im • imQ (n y) with hq_def
  have hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q := contMDiff_re_sub_im_smul_imQ hn hz
  have hdq : ∀ i, Continuous (frameDeriv e i q) := fun i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hq).continuous
  have hFL : MemLp (fun x => J.1 x) 2 (frameVolume e) := Lp.memLp J.1
  have hv : MemLp (fun x => (J.1 x).1) 2 (frameVolume e) := hFL.fst
  have hdv : ∀ i, MemLp (fun x => (J.1 x).2 i) 2 (frameVolume e) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
      i).comp_memLp' hFL.snd
  have hJ : ∀ i, IsWeakFrameDeriv he i (fun x => (J.1 x).1) (fun x => (J.1 x).2 i) := J.2
  have hloc : LocallyIntegrable (fun x => (J.1 x).1.1) (frameVolume e) :=
    hv.fst.locallyIntegrable one_le_two
  -- the product of a square integrable spinor with a continuous field of quaternions
  have hprod : ∀ (f p : M → ℍ[ℝ]), MemLp f 2 (frameVolume e) → Continuous p →
      MemLp (fun x => f x * p x) 2 (frameVolume e) := by
    intro f p hf hp
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hp.continuousOn
    refine MemLp.of_le_mul (c := C) hf (hf.1.mul hp.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    calc ‖f x * p x‖ = ‖f x‖ * ‖p x‖ := norm_mul _ _
      _ ≤ ‖f x‖ * C := by
        gcongr
        exact hC x (mem_univ x)
      _ = C * ‖f x‖ := mul_comm _ _
  -- the product rule
  have hw : ∀ i, IsWeakFrameDeriv he i
      (fun x => gaugeRotation (n x) (z x) (J.1 x).1)
      (fun x => gaugeRotation (n x) (z x) ((J.1 x).2 i)
        + ((J.1 x).1.1 * frameDeriv e i q x, 0, 0)) := by
    intro i
    have h1 := ((hJ i).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))).bilin_left
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip hq hloc
    have h2 := (hJ i).clm_comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))
    refine (h1.prodMk h2).congr (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rfl
    · refine Prod.ext ?_ ?_
      · rfl
      · simp [gaugeRotation_apply]
  have hm0 : MemLp (fun x => gaugeRotation (n x) (z x) (J.1 x).1) 2 (frameVolume e) :=
    memLp_prod_iff.mpr ⟨hprod _ q hv.fst hq.continuous, hv.snd⟩
  have hm1 : ∀ i, MemLp (fun x => gaugeRotation (n x) (z x) ((J.1 x).2 i)
      + ((J.1 x).1.1 * frameDeriv e i q x, 0, 0)) 2 (frameVolume e) := by
    intro i
    have h1 : MemLp (fun x => gaugeRotation (n x) (z x) ((J.1 x).2 i)) 2 (frameVolume e) :=
      memLp_prod_iff.mpr ⟨hprod _ q (hdv i).fst hq.continuous, (hdv i).snd⟩
    have h2 : MemLp (fun x => (((J.1 x).1.1 * frameDeriv e i q x, 0) :
        ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) 2 (frameVolume e) :=
      memLp_prod_iff.mpr ⟨hprod _ _ hv.fst (hdq i), MemLp.zero⟩
    exact h1.add h2
  have hG : MemLp (fun x => (gaugeRotation (n x) (z x) (J.1 x).1,
      fun i => gaugeRotation (n x) (z x) ((J.1 x).2 i)
        + ((J.1 x).1.1 * frameDeriv e i q x, 0, 0))) 2 (frameVolume e) :=
    memLp_prod_iff.mpr ⟨hm0, memLp_pi_iff.mpr hm1⟩
  exact ⟨sobolevJetOf he _ hG hw, sobolevJetOf_ae _ _ _ _⟩

/-- **The values of the image of a configuration under a smooth gauge transformation.**  If
the smooth function `γ` of modulus one carries the configuration `c = (ψ, a)` to `c'`, for the
spin-c structure of `u`, then almost everywhere `c'` is `(conj γ · ψ, a + 2 θ)` with the
classical derivatives `θ i = Im (conj γ · e i γ)`. -/
theorem IsGaugeImage.ae_eq_of_contMDiff [T2Space M] [SigmaCompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1) {c c' : Configuration he}
    (h : IsGaugeImage he u γ c c') :
    ∀ᵐ x ∂frameVolume e, (c'.1 x).1 =
      (spinorSMul (direction he u x) (conj (γ x)) (c.1 x).1.1,
        (c.1 x).1.2 + (2 : ℝ) • fun i => (conj (γ x) * frameDeriv e i γ x).im) := by
  obtain ⟨dγ, hd, hcar⟩ := h
  have hW1 : ∀ᵐ x ∂frameVolume e, ∀ i, dγ i x = frameDeriv e i γ x := by
    rw [ae_all_iff]
    exact fun i => (hd i).ae_eq (isWeakFrameDeriv_frameDeriv he i (hγ.of_le (by simp)))
  filter_upwards [hcar, hW1] with x hx h1
  have hinv : (γ x)⁻¹ = conj (γ x) := Complex.inv_eq_conj (hγ1 x)
  refine Prod.ext ?_ (funext fun i => ?_)
  · show (c'.1 x).1.1 = _
    rw [hx.1, hinv]
  · show (c'.1 x).1.2 i = _
    rw [hx.2 i, hinv, h1 i]
    simp

/-- **Inverses in the gauge action.**  For a nowhere vanishing vector field `u`, if the
function `γ` of modulus one carries the configuration `c` to `c'`, then its conjugate, which is
`γ⁻¹`, carries `c'` back to `c`. -/
theorem IsGaugeImage.conj_of_norm_eq_one {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0) {γ : M → ℂ}
    (hγ1 : ∀ x, ‖γ x‖ = 1) {c c' : Configuration he} (h : IsGaugeImage he u γ c c') :
    IsGaugeImage he u (fun x => conj (γ x)) c' c := by
  obtain ⟨dγ, hd, hae⟩ := h
  refine ⟨fun i x => conj (dγ i x), fun i => (hd i).clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ), ?_⟩
  filter_upwards [hae] with x hx
  obtain ⟨h1, h2⟩ := hx
  have hinv : (γ x)⁻¹ = conj (γ x) := Complex.inv_eq_conj (hγ1 x)
  have hinv' : (conj (γ x))⁻¹ = γ x := by rw [← hinv, inv_inv]
  have hq1 : ‖(γ x)⁻¹‖ = 1 := by rw [norm_inv, hγ1 x, inv_one]
  refine ⟨?_, fun i => ?_⟩
  · have h3 := spinorSMul_inv_cancel (direction_sq_add_sq_add_sq he u (hu x)) hq1 (c.1 x).1.1
    rw [inv_inv] at h3
    rw [h1, hinv', h3]
  · rw [h2 i, hinv, hinv']
    have e1 : (γ x * conj (dγ i x)).im = -(conj (γ x) * dγ i x).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [e1]
    ring

end Sobolev

end SeibergWitten
