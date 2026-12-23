/-
Gauge covariance of the linearised Seiberg-Witten operator on the flat three-torus.
-/
import Mathlib.Order.Filter.Germ.Basic
import Canon.Lemmas.Manifold.TorusSobolevProduct
import Canon.Lemmas.SeibergWitten.TorusSolve
import Canon.SeibergWitten.Gauge
import Canon.Lemmas.SeibergWitten.TorusGaugeRotation.Core

/-!
# Gauge covariance of the linearised operator on the flat three-torus

A complex number `w` acts on the triples `(φ, b, f)` of a spinor, a one-form and a function by
multiplying the spinor (`SeibergWitten.gaugeRotation`).  On the flat three-torus with the spin-c
structure of the third coordinate field, the linearised operators of a configuration and of its
image under a gauge transformation `γ` of class `L²_2` are conjugate under the action of `γ⁻¹`.

## Main definitions and results

* `SeibergWitten.gaugeRotation n w`: the action of a complex number on triples;
  `SeibergWitten.germRotation μ z`, `SeibergWitten.germRotationEquiv μ z z' h`: the action of a
  complex function on classes of triples modulo equality almost everywhere;
  `SeibergWitten.memLp_gaugeRotation`: a measurable function of modulus one preserves square
  integrability.
* `SeibergWitten.linearizationSymbol_torusFrame_gaugeRotation`: the conjugation at a point.
* `SeibergWitten.exists_frameSobolevJets_gaugeRotation`: multiplication by a function of class
  `L²_2` and modulus one preserves `L²_1`, with the product rule for the weak derivatives; this
  uses the Sobolev embedding of `L²_1` in `L⁴` on the three-torus.
* `SeibergWitten.exists_frameSobolevJets_linearizationSymbol_isGaugeImage`: the conjugation of the
  operators on `L²_1`, for every point `t` of the path used for the sign of a configuration.
* `SeibergWitten.isGaugeImage_conj_torusFrame`: the conjugate of a gauge transformation carries
  the image configuration back.
-/

open scoped Manifold ContDiff ENNReal ComplexConjugate
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

open Manifold.FlatTorus

/-- For the third basis vector, acting by `w` and then by `w'` is acting by the product. -/
theorem gaugeRotation_gaugeRotation (w w' : ℂ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    gaugeRotation (Pi.single 2 1) w' (gaugeRotation (Pi.single 2 1) w v) =
      gaugeRotation (Pi.single 2 1) (w * w') v := by
  refine Prod.ext ?_ rfl
  simp only [gaugeRotation_apply, spinorSMul]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- For the third basis vector, a complex number of modulus one acts on triples by an isometry
for the Euclidean norm. -/
theorem tripleNormSq_gaugeRotation {w : ℂ} (hw : ‖w‖ = 1) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleNormSq (gaugeRotation (Pi.single 2 1) w v) = tripleNormSq v := by
  have h1 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at this
    nlinarith
  simp only [gaugeRotation_apply, tripleNormSq, spinorSMul]
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  linear_combination (v.1.re ^ 2 + v.1.imI ^ 2 + v.1.imJ ^ 2 + v.1.imK ^ 2) * h1

/-- For the complex structure of the third basis vector, the imaginary part of the polarised
quadratic map of two spinors multiplied by the same complex number `z` is `|z|²` times that of
the spinors. -/
theorem quadraticPolar_spinorSMul_single_im (z : ℂ) (ψ φ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    (quadraticPolar (Pi.single 2 1) (spinorSMul (Pi.single 2 1) z ψ)
        (spinorSMul (Pi.single 2 1) z φ) v).im =
      (z.re ^ 2 + z.im ^ 2) * (quadraticPolar (Pi.single 2 1) ψ φ v).im := by
  simp [quadraticPolar, quadratic, spinorInner, spinorSMul, clifford, imQ_re, imQ_imI,
    imQ_imJ, imQ_imK]
  ring

/-- For the complex structure of the third basis vector, the imaginary part of the Hermitian
product of two spinors multiplied by the same complex number `z` is `|z|²` times that of the
spinors. -/
theorem spinorInner_spinorSMul_single_im (z : ℂ) (φ ψ : ℍ[ℝ]) :
    (spinorInner (Pi.single 2 1) (spinorSMul (Pi.single 2 1) z φ)
        (spinorSMul (Pi.single 2 1) z ψ)).im =
      (z.re ^ 2 + z.im ^ 2) * (spinorInner (Pi.single 2 1) φ ψ).im := by
  simp [spinorInner, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- **Gauge covariance of the linearised operator on the flat three-torus, at a point.**  Let `z`
be a complex number of modulus one and `s` a real vector, standing for the value of `γ⁻¹` and for
the components of `γ⁻¹ dγ / i` for a gauge transformation `γ`, so that the derivatives of `γ⁻¹`
are `-(s i) i z`.  The operator of the configuration `(z ψ, A + 2 i s)` on the jet of `z φ`,
`b`, `f` is `z` times the operator of `(ψ, A)` on the jet of `φ`, `b`, `f`. -/
theorem linearizationSymbol_torusFrame_gaugeRotation (q : FlatTorus 3) (ψ : ℍ[ℝ])
    (a s : Fin 3 → ℝ) {z : ℂ} (hz : ‖z‖ = 1)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q
        (spinorSMul (Pi.single 2 1) z ψ) (fun i => a i + 2 * s i)
        (gaugeRotation (Pi.single 2 1) z J.1, fun i => gaugeRotation (Pi.single 2 1) z (J.2 i)
          + (spinorSMul (Pi.single 2 1) (-(s i : ℂ) * Complex.I * z) J.1.1, 0, 0)) =
      gaugeRotation (Pi.single 2 1) z
        (linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q ψ a J) := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  rw [linearizationSymbol_torusFrame, linearizationSymbol_torusFrame]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [gaugeRotation_apply, spinorSMul, Fin.sum_univ_three]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  · funext k
    simp only [gaugeRotation_apply, quadraticPolar_spinorSMul_single_im, h1]
    simp
  · simp only [gaugeRotation_apply, spinorInner_spinorSMul_single_im, h1]
    simp

section Germs

variable {X : Type*} [MeasurableSpace X]

/-- The action of a complex function on the class of a function of triples. -/
theorem germRotation_coe (μ : Measure X) (z : X → ℂ) (f : X → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    germRotation μ z (f : (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) =
      ((fun x => gaugeRotation (Pi.single 2 1) (z x) (f x) : X → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :=
  rfl

/-- Acting by `z` and then by `z'` is the identity on classes if `z * z' = 1` almost
everywhere. -/
theorem germRotation_germRotation {μ : Measure X} {z z' : X → ℂ}
    (h : ∀ᵐ x ∂μ, z x * z' x = 1) (g : (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    germRotation μ z' (germRotation μ z g) = g := by
  refine Germ.inductionOn g fun f => ?_
  rw [germRotation_coe, germRotation_coe]
  apply Germ.coe_eq.mpr
  filter_upwards [h] with x hx
  rw [gaugeRotation_gaugeRotation, hx, gaugeRotation_one]

/-- The action on classes of triples of a complex function `z` with inverse `z'` almost
everywhere, as a linear equivalence. -/
def germRotationEquiv (μ : Measure X) (z z' : X → ℂ) (h : ∀ᵐ x ∂μ, z x * z' x = 1) :
    (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ] (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  LinearEquiv.ofLinearMap (germRotation μ z) (germRotation μ z')
    (LinearMap.ext fun g => germRotation_germRotation
      (h.mono fun x hx => by rw [mul_comm]; exact hx) g)
    (LinearMap.ext fun g => germRotation_germRotation h g)

/-- The linear equivalence of classes of triples given by `z` acts as `z`. -/
theorem germRotationEquiv_apply (μ : Measure X) (z z' : X → ℂ) (h : ∀ᵐ x ∂μ, z x * z' x = 1)
    (g : (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    germRotationEquiv μ z z' h g = germRotation μ z g :=
  rfl

/-- A function of triples multiplied pointwise by a measurable complex function of modulus one
stays square integrable. -/
theorem memLp_gaugeRotation {μ : Measure X} {z : X → ℂ} (hzm : AEStronglyMeasurable z μ)
    (hz : ∀ᵐ x ∂μ, ‖z x‖ = 1) {f : X → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun x => gaugeRotation (Pi.single 2 1) (z x) (f x)) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x => gaugeRotation (Pi.single 2 1) (z x) (f x)) μ := by
    simp only [gaugeRotation_apply, spinorSMul]
    exact (hf.1.fst.mul ((Quaternion.continuous_coe.comp_aestronglyMeasurable
      (Complex.continuous_re.comp_aestronglyMeasurable hzm)).sub
        ((Complex.continuous_im.comp_aestronglyMeasurable hzm).smul_const _))).prodMk hf.1.snd
  refine MemLp.of_le_mul (c := 3) hf hmeas ?_
  filter_upwards [hz] with x hx
  have h1 := norm_sq_le_tripleNormSq (gaugeRotation (Pi.single 2 1) (z x) (f x))
  rw [tripleNormSq_gaugeRotation hx] at h1
  have h2 := tripleNormSq_le_norm_sq (f x)
  have h3 : ‖gaugeRotation (Pi.single 2 1) (z x) (f x)‖ ^ 2 ≤ (3 * ‖f x‖) ^ 2 := by
    nlinarith [norm_nonneg (f x)]
  exact (abs_le_of_sq_le_sq' h3 (by positivity)).2

end Germs

section Jets

open Manifold.FlatTorus

/-- The action of a complex number on triples, split into the real and imaginary part of the
number. -/
theorem gaugeRotation_eq_smul (n : Fin 3 → ℝ) (w : ℂ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    gaugeRotation n w v =
      w.re • ((v.1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) + (-1 : ℝ) • (w.im • ((v.1 * imQ n, 0) :
        ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) + (0, v.2) := by
  refine Prod.ext ?_ ?_
  · simp only [gaugeRotation_apply, spinorSMul, Prod.fst_add, Prod.smul_fst, add_zero]
    rw [mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm, neg_one_smul, sub_eq_add_neg]
  · simp [gaugeRotation_apply]

/-- **Multiplication by a gauge transformation preserves `L²_1` on the flat three-torus.**  Let
`z` be a complex function of Sobolev class `L²_2` on the flat three-torus, of modulus one almost
everywhere, with weak derivatives `dz i`.  For every element `J` of `L²_1`, the triple
`(φ, b, f)` with its weak derivatives, there is an element of `L²_1` given by `(z φ, b, f)` with
the derivatives `(z dφ i + (dz i) φ, db i, df i)`.  The products are square integrable because
functions of class `L²_1` on the three-torus are of class `L⁴`. -/
theorem exists_frameSobolevJets_gaugeRotation {z : FlatTorus 3 → ℂ} {dz : Fin 3 → FlatTorus 3 → ℂ}
    (hz2 : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 2 z)
    (hz1 : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), ‖z x‖ = 1)
    (hdz : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i z (dz i))
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (isLocalFrameOn_torusFrame (d := 3)))) :
    ∃ J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (isLocalFrameOn_torusFrame (d := 3))),
      ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), J'.1 x =
        (gaugeRotation (Pi.single 2 1) (z x) (J.1 x).1,
          fun i => gaugeRotation (Pi.single 2 1) (z x) ((J.1 x).2 i)
            + (spinorSMul (Pi.single 2 1) (dz i x) (J.1 x).1.1, 0, 0)) := by
  have hμ : frameVolume (torusFrame (d := 3)) = haar 3 := frameVolume_torusFrame_eq_haar
  have toHaar : ∀ (V' : Type) [NormedAddCommGroup V'] (f : FlatTorus 3 → V') (p : ℝ≥0∞),
      MemLp f p (frameVolume (torusFrame (d := 3))) → MemLp f p (haar 3) := by
    intro V' _ f p hf
    rwa [hμ] at hf
  have ofHaar : ∀ (V' : Type) [NormedAddCommGroup V'] (f : FlatTorus 3 → V') (p : ℝ≥0∞),
      MemLp f p (haar 3) → MemLp f p (frameVolume (torusFrame (d := 3))) := by
    intro V' _ f p hf
    rwa [hμ]
  have hz1' : ∀ᵐ x ∂haar 3, ‖z x‖ = 1 := by
    rwa [hμ] at hz1
  -- the jet and its components
  have hFL : MemLp (fun x => J.1 x) 2 (haar 3) := toHaar _ _ _ (Lp.memLp J.1)
  have hv : MemLp (fun x => (J.1 x).1) 2 (haar 3) := hFL.fst
  have hdv : ∀ i, MemLp (fun x => (J.1 x).2 i) 2 (haar 3) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
      i).comp_memLp' hFL.snd
  have hJ : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i
      (fun x => (J.1 x).1) (fun x => (J.1 x).2 i) := J.2
  -- the gauge transformation and its derivatives
  have hzL : MemLp z 2 (haar 3) := toHaar _ _ _ hz2.memLp
  have hdz1 : ∀ i, MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 (dz i) := fun i =>
    hz2.of_isWeakFrameDeriv (hdz i)
  have hdzL : ∀ i, MemLp (dz i) 2 (haar 3) := fun i => toHaar _ _ _ (hdz1 i).memLp
  have hre : MemLp (fun x => (z x).re) 2 (haar 3) := Complex.reCLM.comp_memLp' hzL
  have him : MemLp (fun x => (z x).im) 2 (haar 3) := Complex.imCLM.comp_memLp' hzL
  have hdre : ∀ i, MemLp (fun x => (dz i x).re) 2 (haar 3) := fun i =>
    Complex.reCLM.comp_memLp' (hdzL i)
  have hdim : ∀ i, MemLp (fun x => (dz i x).im) 2 (haar 3) := fun i =>
    Complex.imCLM.comp_memLp' (hdzL i)
  have hdre4 : ∀ i, MemLp (fun x => (dz i x).re) 4 (haar 3) := fun i =>
    memLp_four_of_memFrameL2Sobolev_one_real ((hdz1 i).clm_comp Complex.reCLM)
  have hdim4 : ∀ i, MemLp (fun x => (dz i x).im) 4 (haar 3) := fun i =>
    memLp_four_of_memFrameL2Sobolev_one_real ((hdz1 i).clm_comp Complex.imCLM)
  have hwre : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i
      (fun x => (z x).re) (fun x => (dz i x).re) := fun i => (hdz i).clm_comp Complex.reCLM
  have hwim : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i
      (fun x => (z x).im) (fun x => (dz i x).im) := fun i => (hdz i).clm_comp Complex.imCLM
  have hbre : ∀ᵐ x ∂haar 3, |(z x).re| ≤ 1 := by
    filter_upwards [hz1'] with x hx
    exact (Complex.abs_re_le_norm (z x)).trans hx.le
  have hbim : ∀ᵐ x ∂haar 3, |(z x).im| ≤ 1 := by
    filter_upwards [hz1'] with x hx
    exact (Complex.abs_im_le_norm (z x)).trans hx.le
  -- the two projections of triples to the spinor
  set P₁ : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
    (ContinuousLinearMap.inl ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
      (ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)) with hP₁
  set P₂ : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
    (ContinuousLinearMap.inl ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
      (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ (Pi.single 2 1))).comp
        (ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))) with hP₂
  set P₃ : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
    (ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)) with hP₃
  have hP₁a : ∀ v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ, P₁ v = (v.1, 0) := fun v => rfl
  have hP₂a : ∀ v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ, P₂ v = (v.1 * imQ (Pi.single 2 1), 0) :=
    fun v => rfl
  have hP₃a : ∀ v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ, P₃ v = (0, v.2) := fun v => rfl
  -- the fourth powers
  have hv4 : ∀ P : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
      MemLp (fun x => P (J.1 x).1) 4 (haar 3) := fun P =>
    memLp_four_of_isWeakFrameDeriv (dF := fun i x => P ((J.1 x).2 i)) (P.comp_memLp' hv)
      (fun i => P.comp_memLp' (hdv i)) fun i => (hJ i).clm_comp P
  have hH := holderTriple_four_four_two
  -- the product rule for the two products
  have key : ∀ (r : FlatTorus 3 → ℝ) (dr : Fin 3 → FlatTorus 3 → ℝ)
      (P : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)),
      MemLp r 2 (haar 3) → (∀ i, MemLp (dr i) 2 (haar 3)) → (∀ i, MemLp (dr i) 4 (haar 3)) →
      (∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i r (dr i)) →
      (∀ᵐ x ∂haar 3, |r x| ≤ 1) → ∀ i,
      MemLp (fun x => r x • P (J.1 x).1) 2 (haar 3) ∧
      MemLp (fun x => r x • P ((J.1 x).2 i) + dr i x • P (J.1 x).1) 2 (haar 3) ∧
      IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i
        (fun x => r x • P (J.1 x).1)
        (fun x => r x • P ((J.1 x).2 i) + dr i x • P (J.1 x).1) := by
    intro r dr P hr hdr hdr4 hw hb i
    have m1 : MemLp (fun x => r x • P (J.1 x).1) 2 (haar 3) :=
      memLp_smul_of_abs_le_one hr.1 hb (P.comp_memLp' hv)
    have m2 : MemLp (fun x => r x • P ((J.1 x).2 i) + dr i x • P (J.1 x).1) 2 (haar 3) :=
      (memLp_smul_of_abs_le_one hr.1 hb (P.comp_memLp' (hdv i))).add ((hv4 P).smul (hdr4 i))
    exact ⟨m1, m2, isWeakFrameDeriv_smul_torusFrame hr (hdr i) (P.comp_memLp' hv)
      (P.comp_memLp' (hdv i)) (hw i) ((hJ i).clm_comp P) m1 m2⟩
  have k1 := key (fun x => (z x).re) (fun i x => (dz i x).re) P₁ hre hdre hdre4 hwre hbre
  have k2 := key (fun x => (z x).im) (fun i x => (dz i x).im) P₂ him hdim hdim4 hwim hbim
  -- pointwise identities
  have e0 : ∀ x, gaugeRotation (Pi.single 2 1) (z x) (J.1 x).1 =
      (z x).re • P₁ (J.1 x).1 + (-1 : ℝ) • ((z x).im • P₂ (J.1 x).1) + P₃ (J.1 x).1 :=
    fun x => gaugeRotation_eq_smul _ _ _
  have e1 : ∀ i x, gaugeRotation (Pi.single 2 1) (z x) ((J.1 x).2 i)
      + (spinorSMul (Pi.single 2 1) (dz i x) (J.1 x).1.1, 0, 0) =
      ((z x).re • P₁ ((J.1 x).2 i) + (dz i x).re • P₁ (J.1 x).1)
        + (-1 : ℝ) • ((z x).im • P₂ ((J.1 x).2 i) + (dz i x).im • P₂ (J.1 x).1)
        + P₃ ((J.1 x).2 i) := by
    intro i x
    rw [gaugeRotation_eq_smul, hP₁a, hP₁a, hP₂a, hP₂a, hP₃a]
    refine Prod.ext ?_ ?_
    · simp only [spinorSMul, Prod.fst_add, Prod.smul_fst, add_zero]
      rw [mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm]
      module
    · simp
  have hw : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i
      (fun x => gaugeRotation (Pi.single 2 1) (z x) (J.1 x).1)
      (fun x => gaugeRotation (Pi.single 2 1) (z x) ((J.1 x).2 i)
        + (spinorSMul (Pi.single 2 1) (dz i x) (J.1 x).1.1, 0, 0)) := by
    intro i
    refine ((((k1 i).2.2).add (((k2 i).2.2).const_smul (-1))).add
      ((hJ i).clm_comp P₃)).congr (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact (e0 x).symm
    · exact (e1 i x).symm
  have hm0 : MemLp (fun x => gaugeRotation (Pi.single 2 1) (z x) (J.1 x).1) 2 (haar 3) :=
    memLp_gaugeRotation hzL.1 hz1' hv
  have hm1 : ∀ i, MemLp (fun x => gaugeRotation (Pi.single 2 1) (z x) ((J.1 x).2 i)
      + (spinorSMul (Pi.single 2 1) (dz i x) (J.1 x).1.1, 0, 0)) 2 (haar 3) := by
    intro i
    have h : MemLp (fun x => ((z x).re • P₁ ((J.1 x).2 i) + (dz i x).re • P₁ (J.1 x).1)
        + (-1 : ℝ) • ((z x).im • P₂ ((J.1 x).2 i) + (dz i x).im • P₂ (J.1 x).1)
        + P₃ ((J.1 x).2 i)) 2 (haar 3) :=
      (((k1 i).2.1).add (((k2 i).2.1).const_smul (-1 : ℝ))).add (P₃.comp_memLp' (hdv i))
    refine h.ae_eq (ae_of_all _ fun x => ?_)
    exact (e1 i x).symm
  have hG : MemLp (fun x => (gaugeRotation (Pi.single 2 1) (z x) (J.1 x).1,
      fun i => gaugeRotation (Pi.single 2 1) (z x) ((J.1 x).2 i)
        + (spinorSMul (Pi.single 2 1) (dz i x) (J.1 x).1.1, 0, 0))) 2 (haar 3) :=
    memLp_prod_iff.mpr ⟨hm0, memLp_pi_iff.mpr hm1⟩
  exact ⟨sobolevJetOf isLocalFrameOn_torusFrame _ (ofHaar _ _ _ hG) hw, sobolevJetOf_ae _ _ _ _⟩

end Jets

section Gauge

open Manifold.FlatTorus

/-- For a complex number `w` of modulus one and a complex number `g` with `conj w * g` purely
imaginary, standing for the value of a gauge transformation and of a derivative of it: the
inverse of `w` is its conjugate, and the conjugate of `g` is `-s i conj w` with
`s = Im (conj w * g)`. -/
theorem conj_eq_of_norm_eq_one {w g : ℂ} (hw : ‖w‖ = 1) (hre : (conj w * g).re = 0) :
    w⁻¹ = conj w ∧ conj g = -((conj w * g).im : ℂ) * Complex.I * conj w := by
  have h1 : w * conj w = 1 := by
    rw [Complex.mul_conj', hw]
    norm_num
  refine ⟨inv_eq_of_mul_eq_one_right h1, ?_⟩
  have h2 : conj w * g = Complex.I * ((conj w * g).im : ℂ) := by
    apply Complex.ext <;> simp [hre]
  have h3 : g = w * (Complex.I * ((conj w * g).im : ℂ)) := by
    rw [← h2, ← mul_assoc, h1, one_mul]
  have h4 : conj g = conj w * (-Complex.I * ((conj w * g).im : ℂ)) := by
    conv_lhs => rw [h3]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [h4]
  ring

/-- **Gauge covariance of the linearised operator on the flat three-torus.**  Let the gauge
transformation `γ` carry the configuration `c = (ψ, A)` to `c' = (γ⁻¹ ψ, A + 2 γ⁻¹ dγ)`, for
the spin-c structure of the third coordinate field, and let `t` be real.  For every element `J`
of `L²_1` there is an element `J'` of `L²_1` whose function is almost everywhere `γ⁻¹` times the
function of `J` and on which the pointwise operator of `(t γ⁻¹ ψ, A + 2 γ⁻¹ dγ)` is almost
everywhere `γ⁻¹` times the pointwise operator of `(t ψ, A)` on `J`.  Here `γ⁻¹` is written as
the conjugate of `γ`, the two being equal almost everywhere. -/
theorem exists_frameSobolevJets_linearizationSymbol_isGaugeImage {γ : FlatTorus 3 → ℂ}
    {c c' : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (hγ : IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) γ)
    (h : IsGaugeImage isLocalFrameOn_torusFrame (torusFrame 2) γ c c') (t : ℝ)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (isLocalFrameOn_torusFrame (d := 3)))) :
    ∃ J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (isLocalFrameOn_torusFrame (d := 3))),
      (∀ᵐ x ∂frameVolume (torusFrame (d := 3)),
        (J'.1 x).1 = gaugeRotation (Pi.single 2 1) (conj (γ x)) (J.1 x).1) ∧
      ∀ᵐ x ∂frameVolume (torusFrame (d := 3)),
        linearizationSymbol isLocalFrameOn_torusFrame (torusFrame 2) x
            (t • (c'.1 x).1.1) ((c'.1 x).1.2) (J'.1 x) =
          gaugeRotation (Pi.single 2 1) (conj (γ x))
            (linearizationSymbol isLocalFrameOn_torusFrame (torusFrame 2) x
              (t • (c.1 x).1.1) ((c.1 x).1.2) (J.1 x)) := by
  obtain ⟨dγ, hd, hcar⟩ := h
  have hμ : frameVolume (torusFrame (d := 3)) = haar 3 := frameVolume_torusFrame_eq_haar
  have hz2 : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 2 (fun x => conj (γ x)) :=
    hγ.1.clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hz1 : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), ‖conj (γ x)‖ = 1 :=
    hγ.2.mono fun x hx => by rw [RCLike.norm_conj]; exact hx
  have hdz : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i
      (fun x => conj (γ x)) (fun x => conj (dγ i x)) := fun i =>
    (hd i).clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  obtain ⟨J', hJ'⟩ := exists_frameSobolevJets_gaugeRotation hz2 hz1 hdz J
  have hre : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), ∀ i, (conj (γ x) * dγ i x).re = 0 := by
    rw [ae_all_iff]
    intro i
    have hγL : MemLp γ 2 (haar 3) := by
      have := hγ.1.memLp
      rwa [hμ] at this
    have hgL : MemLp (dγ i) 2 (haar 3) := by
      have := (hγ.1.of_isWeakFrameDeriv (hd i)).memLp
      rwa [hμ] at this
    have hn : ∀ᵐ x ∂haar 3, ‖γ x‖ = 1 := by
      have := hγ.2
      rwa [hμ] at this
    have := ae_re_conj_mul_eq_zero hγL hn hgL (hd i)
    rwa [hμ]
  refine ⟨J', ?_, ?_⟩
  · filter_upwards [hJ'] with x hx
    rw [hx]
  · filter_upwards [hJ', hcar, hre, hγ.2] with x hx hc hr hn
    obtain ⟨hψ, ha⟩ := hc
    have hdir : direction isLocalFrameOn_torusFrame (torusFrame 2) x = Pi.single 2 1 :=
      congrFun direction_torusFrame_two x
    have hinv := (conj_eq_of_norm_eq_one hn (hr 0)).1
    have hdc : ∀ i, conj (dγ i x) =
        -((conj (γ x) * dγ i x).im : ℂ) * Complex.I * conj (γ x) := fun i =>
      (conj_eq_of_norm_eq_one hn (hr i)).2
    rw [hinv, hdir] at hψ
    rw [hinv] at ha
    have ha' : (c'.1 x).1.2 = fun i => (c.1 x).1.2 i + 2 * (conj (γ x) * dγ i x).im :=
      funext ha
    have key := linearizationSymbol_torusFrame_gaugeRotation x (t • (c.1 x).1.1) ((c.1 x).1.2)
      (fun i => (conj (γ x) * dγ i x).im) (z := conj (γ x))
      (by rw [RCLike.norm_conj]; exact hn) (J.1 x)
    rw [hx, hψ, ha', ← spinorSMul_smul]
    simp only [hdc]
    exact key

/-- **The inverse of a gauge transformation of the flat three-torus.**  If the gauge
transformation `γ` carries the configuration `c` to `c'`, for the spin-c structure of the third
coordinate field, then its conjugate, which is `γ⁻¹` almost everywhere, is a gauge transformation
and carries `c'` back to `c`. -/
theorem isGaugeImage_conj_torusFrame {γ : FlatTorus 3 → ℂ}
    {c c' : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (hγ : IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) γ)
    (h : IsGaugeImage isLocalFrameOn_torusFrame (torusFrame 2) γ c c') :
    IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) (fun x => conj (γ x)) ∧
      IsGaugeImage isLocalFrameOn_torusFrame (torusFrame 2) (fun x => conj (γ x)) c' c := by
  obtain ⟨dγ, hd, hcar⟩ := h
  refine ⟨⟨hγ.1.clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ),
    hγ.2.mono fun x hx => by rw [RCLike.norm_conj]; exact hx⟩,
    fun i x => conj (dγ i x), fun i => (hd i).clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ), ?_⟩
  filter_upwards [hcar, hγ.2] with x hc hn
  obtain ⟨hψ, ha⟩ := hc
  have hdir : direction isLocalFrameOn_torusFrame (torusFrame 2) x = Pi.single 2 1 :=
    congrFun direction_torusFrame_two x
  have hinv : (γ x)⁻¹ = conj (γ x) := Complex.inv_eq_conj hn
  have hinv' : (conj (γ x))⁻¹ = γ x := by
    rw [← hinv, inv_inv]
  have h1 : conj (γ x) * γ x = 1 := by
    rw [← hinv, inv_mul_cancel₀]
    intro h0
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨?_, fun i => ?_⟩
  · rw [hψ, hdir, hinv, hinv']
    have e1 := congrArg Prod.fst (gaugeRotation_gaugeRotation (conj (γ x)) (γ x)
      (((c.1 x).1.1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))
    have e2 := congrArg Prod.fst (gaugeRotation_one (Pi.single 2 1)
      (((c.1 x).1.1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))
    rw [h1] at e1
    exact (e1.trans e2).symm
  · rw [ha i, hinv, hinv']
    have e3 : (γ x * conj (dγ i x)).im = -(conj (γ x) * dγ i x).im := by
      simp [Complex.mul_im]
      ring
    rw [e3]
    ring

end Gauge

end SeibergWitten
