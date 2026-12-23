/-
The vortices as monopoles of the solid torus with flat end, one structure for each degree.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Conjugator
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Decay
import Canon.Lemmas.SeibergWitten.SpinorConjugationEquation

/-!
# The monopole of each degree

Conjugation by `SeibergWitten.SolidTorus.endConjugator k` carries the vortex of degree `k`, read in
the end frame, to a monopole of the field whose direction is the conjugated one: on the end that
direction is still the one of the core field and the configuration is
`(2 √r exp (f / 2), -f' du 1)` in the turned frame, so it tends exponentially to the reference.

## Main definitions

* `SeibergWitten.SolidTorus.endDegreeDirection`: the conjugated direction.
* `SeibergWitten.SolidTorus.endDegreeMonopole`: the conjugated vortex.

## Main results

* `SeibergWitten.SolidTorus.endDegreeMonopole_endMap`: its form on the end.
* `SeibergWitten.SolidTorus.seibergWittenAt_endDegreeMonopole`: its equations.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.exists_endSolution`: it is a monopole of the piece.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.exists_endSolution_family`: one for each degree.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Function Quaternion Manifold Real SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s ℓ r : ℝ} {k : ℕ} {v u : ℝ → ℝ}

/-- The direction of the field of degree `k`, in the end frame. -/
def endDegreeDirection (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (s : ℝ) (k : ℕ)
    (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  conjVec (endConjugator k y)
    (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y)

/-- The vortex of degree `k`, unwound on the end. -/
def endDegreeMonopole (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (s r : ℝ) (k : ℕ)
    (v u : ℝ → ℝ) (y : Fin 3 → ℝ) : ℍ[ℝ] × (Fin 3 → ℝ) :=
  ((endMonopole hqs hq s r k v u y).1 * endConjugator k y,
    (endMonopole hqs hq s r k v u y).2 +
      conjugationForm (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0)
        (endConjugator k) y)

variable (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)

include hqs hq in
theorem contMDiff_direction_endFrame :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0)) :=
  contMDiff_direction _ _ (contMDiff_torusFrame_zero hqs hq) torusFrame_zero_ne_zero

theorem direction_endFrame_dotProduct_self (y : Fin 3 → ℝ) :
    direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y ⬝ᵥ
      direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y = 1 := by
  simp only [dotProduct, direction_endFrame_eq hqs hq]
  have h : ((endFrameMatrix y)ᵀ * endFrameMatrix y) 0 0 =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 := by
    rw [mul_eq_one_comm.1 (endFrameMatrix_mul_transpose y)]
  simpa [Matrix.mul_apply] using h

/-- The conjugated direction is a unit vector. -/
theorem endDegreeDirection_dotProduct_self (y : Fin 3 → ℝ) :
    endDegreeDirection hqs hq s k y ⬝ᵥ endDegreeDirection hqs hq s k y = 1 := by
  rw [endDegreeDirection, conjVec_dotProduct_conjVec, normSq_endConjugator,
    direction_endFrame_dotProduct_self hqs hq]
  norm_num

/-- The conjugated direction is smooth. -/
theorem contDiff_endDegreeDirection : ContDiff ℝ ∞ (endDegreeDirection hqs hq s k) := by
  have hg := (contDiff_endConjugator k).contMDiff
  refine contMDiff_iff_contDiff.1 ?_
  unfold endDegreeDirection
  simp only [conjVec]
  exact imVecCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_star_quaternion hg)
      (imQCLM.contMDiff.comp (contMDiff_direction_endFrame hqs hq))) hg)

/-- The conjugated direction is periodic. -/
theorem periodic_endDegreeDirection :
    Periodic (endDegreeDirection hqs hq s k) (Pi.single 0 ℓ) := fun y => by
  rw [endDegreeDirection, endDegreeDirection, endConjugator_add,
    periodic_direction_endFrame hqs hq y]

/-- **On the end the direction is that of the core field.** -/
theorem endDegreeDirection_endMap {y : Fin 3 → ℝ} (hy : 2 ≤ exp (2 * y 2)) :
    endDegreeDirection hqs hq s k (endMap s y) =
      ![sin (endAngle s y), -cos (endAngle s y), 0] := by
  rw [endDegreeDirection, direction_endFrame_endMap hqs hq hy, endConjugator_endMap s k hy, conjVec,
    star_phaseQuat_mul_imQ_mul (by
      simp [dotProduct, Fin.sum_univ_three]
      linear_combination sin_sq_add_cos_sq (endAngle s y)), imVec_imQ]

/-- Derivatives along the end frame are turned derivatives along the coordinates. -/
theorem frameDeriv_endFrame_endMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : (Fin 3 → ℝ) → V} (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹) {y : Fin 3 → ℝ}
    (hy : 2 ≤ exp (2 * y 2)) (hF : DifferentiableAt ℝ F (endMap s y)) (i : Fin 3) :
    frameDeriv (endFrame q s) i F (endMap s y) =
      ∑ m, normalTurn s y i m • fderiv ℝ (F ∘ endMap s) y (Pi.single m 1) := by
  rw [frameDeriv, mfderiv_eq_fderiv]
  show fderiv ℝ F (endMap s y) (endFrame q s i (endMap s y)) = _
  rw [endFrame_endMap hy (hA _ hy), map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, fderiv_comp y hF (contDiff_endMap.differentiable (n := 1) one_ne_zero y)]
  rfl

/-- The one-form of the conjugator on the end is twice the differential of `k θ`. -/
theorem conjugationForm_endConjugator_endMap (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹) {y : Fin 3 → ℝ}
    (hy : 2 < exp (2 * y 2)) :
    conjugationForm (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0)
        (endConjugator k) (endMap s y) =
      normalTurn s y *ᵥ fun m =>
        2 * fderiv ℝ (fun z => (k : ℝ) * endAngle s z) y (Pi.single m 1) := by
  set n : ℝ → Fin 3 → ℝ := fun θ => ![sin θ, -cos θ, 0]
  set m' : Fin 3 → ℝ := ![cos (endAngle s y), sin (endAngle s y), 0]
  set θ := endAngle s y
  have hn : n θ ⬝ᵥ n θ = 1 := by
    simp [n, dotProduct, Fin.sum_univ_three]
    linear_combination sin_sq_add_cos_sq θ
  have hm : n θ ⬝ᵥ m' = 0 := by
    simp [n, m', θ, dotProduct, Fin.sum_univ_three]
    ring
  have hP : HasDerivAt (fun t => phaseQuat (n t) (k * t))
      ((k : ℝ) • ((-sin (k * θ) : ℍ[ℝ]) + cos (k * θ) • imQ (n θ)) + sin (k * θ) • imQ m') θ := by
    have hkt : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
    have hnd : HasDerivAt n m' θ := hasDerivAt_pi.2 fun i => by
      fin_cases i
      · exact hasDerivAt_sin θ
      · simpa [n, m', θ] using (hasDerivAt_cos θ).fun_neg
      · exact hasDerivAt_const θ 0
    have hI : HasDerivAt (fun t => imQ (n t)) (imQ m') θ := imQCLM.hasFDerivAt.comp_hasDerivAt θ hnd
    have hc : HasDerivAt (fun t : ℝ => ((cos (k * t) : ℝ) : ℍ[ℝ]))
        ((k : ℝ) • ((-sin (k * θ) : ℝ) : ℍ[ℝ])) θ :=
      ((algebraMapCLM ℝ ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt θ hkt.cos).congr_deriv (by
        rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, mul_comm]
        rfl)
    refine (hc.add (hkt.sin.smul hI)).congr_deriv ?_
    simp [smul_add, smul_smul, mul_comm (k : ℝ)]
    abel
  have hθ := (contDiff_endAngle (s := s) (n := 1)).differentiable one_ne_zero y
  have hev : endConjugator k ∘ endMap s =ᶠ[𝓝 y]
      (fun t => phaseQuat (n t) (k * t)) ∘ endAngle s := by
    filter_upwards [((continuous_apply 2).const_mul (2 : ℝ)).rexp.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds hy)] with z hz
    exact endConjugator_endMap s k (le_of_lt hz)
  have hd : ∀ w, fderiv ℝ (endConjugator k ∘ endMap s) y w = fderiv ℝ (endAngle s) y w •
      ((k : ℝ) • ((-sin (k * θ) : ℍ[ℝ]) + cos (k * θ) • imQ (n θ)) + sin (k * θ) • imQ m') :=
    fun w => by
    rw [hev.fderiv_eq, (hP.hasFDerivAt.comp y hθ.hasFDerivAt).fderiv]
    simp
  have hkθ : ∀ w, fderiv ℝ (fun z => (k : ℝ) * endAngle s z) y w =
      (k : ℝ) * fderiv ℝ (endAngle s) y w := fun w => by
    rw [fderiv_const_mul hθ, smul_apply, smul_eq_mul]
  funext i
  simp only [conjugationForm, mulFrameVec,
    frameDeriv_endFrame_endMap hA hy.le ((contDiff_endConjugator k).differentiable (by simp) _),
    hd, endConjugator_endMap s k hy.le, direction_endFrame_endMap hqs hq hy.le, Matrix.mulVec,
    dotProduct]
  rw [show (∑ x, normalTurn s y i x • fderiv ℝ (endAngle s) y (Pi.single x 1) •
      ((k : ℝ) • ((-sin (k * θ) : ℍ[ℝ]) + cos (k * θ) • imQ (n θ)) + sin (k * θ) • imQ m')) =
      (∑ x, normalTurn s y i x * fderiv ℝ (endAngle s) y (Pi.single x 1)) •
      ((k : ℝ) • ((-sin (k * θ) : ℍ[ℝ]) + cos (k * θ) • imQ (n θ)) + sin (k * θ) • imQ m') by
    simp only [Finset.sum_smul, smul_smul]]
  have key := imVec_derivPhase_dotProduct hn hm ((k : ℝ) * θ) (k : ℝ)
  simp only [dotProduct] at key
  rw [smul_mul_assoc, imVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [key]
  simp only [hkθ, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **The form on the end.** -/
theorem endDegreeMonopole_endMap (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹) (r : ℝ) (k : ℕ) (v u : ℝ → ℝ)
    {y : Fin 3 → ℝ} (hy : 2 < exp (2 * y 2)) :
    endDegreeMonopole hqs hq s r k v u (endMap s y) =
      (endSpinor r k v y, normalTurn s y *ᵥ endGauge k u y) := by
  have hn : (![sin (endAngle s y), -cos (endAngle s y), 0] : Fin 3 → ℝ) ⬝ᵥ
      ![sin (endAngle s y), -cos (endAngle s y), 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
    linear_combination sin_sq_add_cos_sq (endAngle s y)
  rw [endDegreeMonopole, endMonopole_endMap hqs hq hA r k v u hy hy,
    conjugationForm_endConjugator_endMap hqs hq hA hy, endConjugator_endMap s k hy.le]
  refine Prod.ext ?_ ?_
  · show spinorSMul _ _ _ * _ = _
    rw [← Complex.exp_neg]
    set S := endSpinor r k v y
    set φ : ℝ := (k : ℝ) * endAngle s y
    set N : Fin 3 → ℝ := ![sin (endAngle s y), -cos (endAngle s y), 0]
    have h : spinorSMul N (Complex.exp (-(((-φ : ℝ) : ℂ) * Complex.I))) S =
        S * phaseQuat N (-φ) := by
      simp [spinorSMul, phaseQuat, Complex.exp_re, Complex.exp_im, sub_eq_add_neg]
    rw [h, mul_assoc, ← phaseQuat_add hn, neg_add_cancel, phaseQuat_zero, mul_one]
  · show _ + _ = _
    rw [← Matrix.mulVec_add]
    congr 1
    funext m
    have h : fderiv ℝ (fun z => -((k : ℝ) * endAngle s z)) y =
        -fderiv ℝ (fun z => (k : ℝ) * endAngle s z) y := fderiv_fun_neg
    simp [h]

/-- The monopole is periodic. -/
theorem periodic_endDegreeMonopole
    (hp : Periodic (endMonopole hqs hq s r k v u) (Pi.single 0 ℓ)) :
    Periodic (endDegreeMonopole hqs hq s r k v u) (Pi.single 0 ℓ) := fun y => by
  have hg : ∀ z, endConjugator k (z + Pi.single 0 ℓ) = endConjugator k z := fun z =>
    endConjugator_add k z ℓ
  have hθ : conjugationForm (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0)
      (endConjugator k) (y + Pi.single 0 ℓ) =
      conjugationForm (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0)
        (endConjugator k) y := funext fun i => by
    have hd : frameDeriv (endFrame q s) i (endConjugator k) (y + Pi.single 0 ℓ) =
        frameDeriv (endFrame q s) i (endConjugator k) y := by
      simp only [frameDeriv, mfderiv_eq_fderiv]
      show fderiv ℝ (endConjugator k) (y + Pi.single 0 ℓ) (endFrame q s i (y + Pi.single 0 ℓ)) =
        fderiv ℝ (endConjugator k) y (endFrame q s i y)
      rw [endFrame_add, ← fderiv_comp_add_right (Pi.single 0 ℓ : Fin 3 → ℝ), funext hg]
    simp only [conjugationForm, mulFrameVec, hd, hg, periodic_direction_endFrame hqs hq y]
  simp only [endDegreeMonopole, hp y, hg y, hθ]

/-- The monopole is smooth. -/
theorem contDiff_endDegreeMonopole (hψ : ContDiff ℝ ∞ (vortexSpinor r k v))
    (ha : ContDiff ℝ ∞ (vortexGauge q s k u)) :
    ContDiff ℝ ∞ (endDegreeMonopole hqs hq s r k v u) := by
  have hF := contDiff_endMonopole hqs hq hψ ha
  exact (hF.fst.mul (contDiff_endConjugator k)).prodMk (hF.snd.add
    (contMDiff_iff_contDiff.1 (contMDiff_conjugationForm (contMDiff_direction_endFrame hqs hq)
      (contDiff_endConjugator k).contMDiff)))

/-- **The equations** of the monopole, for any field with the conjugated direction. -/
theorem seibergWittenAt_endDegreeMonopole
    (h : IsTorusMonopole hqs hq s ℓ r (endPerturbation hqs hq s r) (vortexSpinor r k v)
      (vortexGauge q s k u))
    (hψ : ContDiff ℝ ∞ (vortexSpinor r k v)) (ha : ContDiff ℝ ∞ (vortexGauge q s k u))
    {w : (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y}
    (hw : direction (isLocalFrameOn_endFrame (s := s) hqs hq) w =
      endDegreeDirection hqs hq s k) (y : Fin 3 → ℝ) :
    seibergWittenAt (isLocalFrameOn_endFrame (s := s) hqs hq) w (endPerturbation hqs hq s r) y
      (endDegreeMonopole hqs hq s r k v u y, fun i =>
        frameDeriv (endFrame q s) i (endDegreeMonopole hqs hq s r k v u) y) = 0 := by
  have hF := contDiff_endMonopole hqs hq hψ ha
  refine seibergWittenAt_conjugated (f := endMonopole hqs hq s r k v u)
    (contMDiff_direction_endFrame hqs hq) (direction_endFrame_dotProduct_self hqs hq)
    (contDiff_endConjugator k).contMDiff (normSq_endConjugator k)
    (fun z => by rw [hw, endDegreeDirection, imQ_conjVec]) hF.contMDiff ?_
  rw [show (fun i => frameDeriv (endFrame q s) i (endMonopole hqs hq s r k v u) y) = fun i =>
      (frameDeriv (endFrame q s) i (fun z => (endMonopole hqs hq s r k v u z).1) y,
        frameDeriv (endFrame q s) i (fun z => (endMonopole hqs hq s r k v u z).2) y) from
    funext fun i => Prod.ext
      ((frameDeriv_clm_apply (endFrame q s) i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
        (hF.contMDiff.mdifferentiableAt (by simp))).symm)
      ((frameDeriv_clm_apply (endFrame q s) i (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
        (hF.contMDiff.mdifferentiableAt (by simp))).symm)]
  exact seibergWittenAt_endMonopole hqs hq h y

/-- **The decay**: on the end it tends exponentially to the reference with its first derivatives.
-/
theorem exists_endDegreeMonopole_decay (hr : 0 < r) (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹)
    (hv : IsRadialVortex (fun σ => q σ * (r / 4)) k v fun σ => σ * u σ)
    (hle : ∀ σ, 0 ≤ σ → σ ^ k * exp (v σ) ≤ 1) :
    ∃ T C μ : ℝ, 0 < μ ∧ ∀ y : Fin 3 → ℝ, T < y 2 →
      ‖endDegreeMonopole hqs hq s r k v u (endMap s y) - (((2 * √r : ℝ) : ℍ[ℝ]), 0)‖ ≤
          C * exp (-(μ * y 2)) ∧
      ∀ i, ‖fderiv ℝ (endDegreeMonopole hqs hq s r k v u ∘ endMap s) y (Pi.single i 1)‖ ≤
          C * exp (-(μ * y 2)) := by
  obtain ⟨μ, hμ, C, hC⟩ := exists_endVortex_decay (A := 2) hv hr
    (fun σ hσ => by simp only [hA σ hσ]; ring) hle
  refine ⟨1, (|s| + 2) * C, μ, hμ, fun y hy => ?_⟩
  obtain ⟨hS, hG, hd⟩ := hC y (by linarith)
  set B := C * exp (-(μ * y 2))
  have hB : 0 ≤ B := (norm_nonneg _).trans hS
  have hB1 : B ≤ (|s| + 2) * C * exp (-(μ * y 2)) := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left hB (by linarith [abs_nonneg s])
  have hy2 : 2 < exp (2 * y 2) := by linarith [add_one_le_exp (2 * y 2)]
  set c : (Fin 3 → ℝ) → Fin 3 → ℝ := fun z => ![cos (endAngle s z), sin (endAngle s z), 0]
  have hN : ∀ z, normalTurn s z *ᵥ endGauge k u z = endGauge k u z 1 • c z := fun z => by
    funext i
    fin_cases i <;> simp [normalTurn, endGauge, c, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      mul_comm]
  have hc1 : ∀ z, ‖c z‖ ≤ 1 := fun z => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    fin_cases j <;> simp [c, Real.norm_eq_abs, abs_cos_le_one, abs_sin_le_one]
  refine ⟨?_, fun i => ?_⟩
  · rw [endDegreeMonopole_endMap hqs hq hA r k v u hy2, Prod.mk_sub_mk, sub_zero, Prod.norm_def]
    refine max_le (hS.trans hB1) ?_
    rw [hN, norm_smul]
    exact ((mul_le_of_le_one_right (norm_nonneg _) (hc1 y)).trans
      ((norm_le_pi_norm _ 1).trans hG)).trans hB1
  have hev : endDegreeMonopole hqs hq s r k v u ∘ endMap s =ᶠ[𝓝 y]
      fun z => (endSpinor r k v z, endGauge k u z 1 • c z) := by
    filter_upwards [((continuous_apply 2).const_mul (2 : ℝ)).rexp.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds hy2)] with z hz
    simp only [comp_apply, endDegreeMonopole_endMap hqs hq hA r k v u (mem_Ioi.1 hz), hN]
  have h0 := hasFDerivAt_endSpinor hv r y
  have h1 := hasFDerivAt_endGauge hv (r := r) (y := y)
    (by simp only [hA _ hy2.le]; ring)
  have h11 := hasFDerivAt_pi'.1 h1 1
  have hθ : HasFDerivAt (endAngle s) (-(ContinuousLinearMap.proj 1 +
      s • ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)) y :=
    ((hasFDerivAt_apply 1 y).add ((hasFDerivAt_apply 0 y).const_mul s)).neg
  have hcd : HasFDerivAt c ((-(ContinuousLinearMap.proj 1 +
      s • ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)).smulRight
        ![-sin (endAngle s y), cos (endAngle s y), 0]) y := by
    have hd : HasDerivAt (fun t => ![cos t, sin t, 0]) ![-sin (endAngle s y),
        cos (endAngle s y), 0] (endAngle s y) := hasDerivAt_pi.2 fun j => by
      fin_cases j
      · exact hasDerivAt_cos _
      · exact hasDerivAt_sin _
      · exact hasDerivAt_const _ 0
    exact (hd.hasFDerivAt.comp y hθ).congr_fderiv (by ext z j; fin_cases j <;> simp <;> ring)
  rw [hev.fderiv_eq, (h0.prodMk (h11.fun_smul hcd)).fderiv, ContinuousLinearMap.prod_apply,
    Prod.norm_def]
  obtain ⟨hd0, hd1⟩ := hd i
  rw [h0.fderiv] at hd0
  rw [h1.fderiv] at hd1
  refine max_le (hd0.trans hB1) ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul]
  have hw : ‖(![-sin (endAngle s y), cos (endAngle s y), 0] : Fin 3 → ℝ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
      fin_cases j <;> simp [Real.norm_eq_abs, abs_cos_le_one, abs_sin_le_one]
  have hp : ‖(-(ContinuousLinearMap.proj 1 + s • ContinuousLinearMap.proj 0 :
      (Fin 3 → ℝ) →L[ℝ] ℝ)) (Pi.single i 1)‖ ≤ |s| + 1 := by
    fin_cases i <;> simp [Real.norm_eq_abs]
    linarith [abs_nonneg s]
  have hg1 : ‖endGauge k u y 1‖ ≤ B := (norm_le_pi_norm _ 1).trans hG
  calc _ ≤ B * ((|s| + 1) * 1) + B * 1 := by
        gcongr
        · exact (norm_le_pi_norm _ 1).trans hd1
        · exact hc1 y
    _ = (|s| + 2) * C * exp (-(μ * y 2)) := by ring

/-- A vortex read in the end frame and unwound has the spinor norm of the vortex. -/
theorem normSq_endDegreeMonopole (hr : 0 ≤ r) (k : ℕ) (v u : ℝ → ℝ) (y : Fin 3 → ℝ) :
    normSq (endDegreeMonopole hqs hq s r k v u y).1 =
      4 * r * coreDistSq y ^ k * exp (v (coreDistSq y)) := by
  show normSq (rotQ (frameMatrix _ _ y) (vortexSpinor r k v y) * endConjugator k y) = _
  set A := endFrameMatrix y
  set p := vortexSpinor r k v y
  have hrot : normSq (rotQ A p) = normSq p := by
    have hsq : ∀ q : ℍ[ℝ], normSq q = q.re ^ 2 + imVec q ⬝ᵥ imVec q := fun q => by
      simp [Quaternion.normSq_def', imVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hsq, hsq, rotQ_re, imVec_rotQ, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      mul_eq_one_comm.1 (endFrameMatrix_mul_transpose y), Matrix.vecMul_one]
  rw [frameMatrix_endFrame hqs hq, map_mul, hrot, normSq_endConjugator, mul_one,
    ← alphaSq_vortexSpinor hr k v y]
  simp [Quaternion.normSq_def', Cylinder.alphaSq, p, vortexSpinor]

namespace IsSolidTorusCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [BoundarylessManifold I M]
  {Φ : (Fin 3 → ℝ) → M}

/-- **The monopole of each degree** on the piece, for a field with the conjugated direction. -/
theorem exists_endSolution (hΦ : IsSolidTorusCover I ℓ Φ) (hr : 0 < r)
    (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹) {he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ}
    (hv : IsRadialVortex (fun σ => q σ * (r / 4)) k v fun σ => σ * u σ)
    (hle : ∀ σ, 0 ≤ σ → σ ^ k * exp (v σ) ≤ 1)
    (h : IsTorusMonopole hqs hq s ℓ r (endPerturbation hqs hq s r) (vortexSpinor r k v)
      (vortexGauge q s k u))
    (hψ : ContDiff ℝ ∞ (vortexSpinor r k v)) (ha : ContDiff ℝ ∞ (vortexGauge q s k u)) :
    ∃ p : Cylinder.EndSolution he (pieceField I Φ q s) (fun _ => pieceForm hqs hq s r he)
        (pieceReference Φ hqs hq s r),
      p.1.2 = coverMap Φ (endDegreeMonopole hqs hq s r k v u) ∧
        ∀ y, direction he p.1.1 (Φ y) = endDegreeDirection hqs hq s k y := by
  have hvp := periodic_endDegreeDirection (ℓ := ℓ) (k := k) (s := s) hqs hq
  obtain ⟨w, hws, hw0, hwd⟩ := exists_field_direction (e := pieceFrame I Φ q s)
    (v := coverMap Φ (endDegreeDirection hqs hq s k))
    (hΦ.contMDiff_coverMap hvp (contDiff_endDegreeDirection hqs hq))
    (fun x => endDegreeDirection_dotProduct_self hqs hq _) he
  obtain ⟨w₀, -, -, hw₀⟩ := exists_field_direction (e := endFrame q s)
    (v := endDegreeDirection hqs hq s k) (contDiff_endDegreeDirection hqs hq).contMDiff
    (endDegreeDirection_dotProduct_self hqs hq) (isLocalFrameOn_endFrame hqs hq)
  have hdir : ∀ y, direction he w (Φ y) = endDegreeDirection hqs hq s k y := fun y => by
    rw [hwd, hΦ.coverMap_apply hvp]
  have hfield : Cylinder.IsEndField he (pieceField I Φ q s) w := by
    refine ⟨hws, hw0, {x | pieceExhaustion Φ x ≤ 0}, hΦ.isCompact_pieceExhaustion_le 0,
      fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hΦ.exists_endMap_eq_of_pos (s := s) (x := x) (not_le.1 hx)
    have h2 : 2 ≤ exp (2 * y 2) := by
      calc (2 : ℝ) ≤ exp (log 2) * exp (log 2) := by norm_num [exp_log]
        _ ≤ exp (2 * y 2) := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    rw [hdir, endDegreeDirection_endMap hqs hq h2, hΦ.direction_pieceField hqs hq,
      direction_endFrame_endMap hqs hq h2]
  obtain ⟨T, C, μ, hμ, hdecay⟩ := exists_endDegreeMonopole_decay (s := s) hqs hq hr hA hv hle
  refine ⟨⟨(w, coverMap Φ (endDegreeMonopole hqs hq s r k v u)), hfield,
    hΦ.isEndMonopole_coverMap hqs hq hA hr
      (periodic_endDegreeMonopole hqs hq (endMonopole_add hqs hq h))
      (contDiff_endDegreeMonopole hqs hq hψ ha) (fun y => ?_) hμ hdecay⟩, rfl, hdir⟩
  refine (hΦ.seibergWittenAt_cover periodic_endFrame ⟨hws, hw0⟩
    (fun z => (hdir z).trans (congrFun hw₀ z).symm) y (hΦ.pieceForm_apply hqs hq y) _).trans ?_
  exact seibergWittenAt_endDegreeMonopole hqs hq h hψ ha hw₀ y

/-- **One monopole for each degree, up to conjugation distinct.** -/
theorem exists_endSolution_family (hΦ : IsSolidTorusCover I ℓ Φ)
    (hs : Irrational (s * ℓ / (2 * π))) (hr : 0 < r) (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹)
    (hK : ∀ σ, 0 ≤ σ → 0 < r / 2 + gaussCurvature q σ) {L : ℝ} (hL : ∀ σ, 0 ≤ σ → q σ ≤ L)
    (hdiv : Tendsto (fun T => ∫ τ in (0 : ℝ)..T, q τ) atTop atTop)
    {he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ} :
    ∃ (v u : ℕ → ℝ → ℝ) (p : ℕ → Cylinder.EndSolution he (pieceField I Φ q s)
        (fun _ => pieceForm hqs hq s r he) (pieceReference Φ hqs hq s r)),
      (∀ k, IsTorusMonopole hqs hq s ℓ r (endPerturbation hqs hq s r)
          (vortexSpinor r k (v k)) (vortexGauge q s k (u k)) ∧
        ContDiff ℝ ∞ (vortexGauge q s k (u k)) ∧
        (p k).1.2 = coverMap Φ (endDegreeMonopole hqs hq s r k (v k) (u k)) ∧
        ∀ y, direction he (p k).1.1 (Φ y) = endDegreeDirection hqs hq s k y) ∧
      (∀ ψ a, IsTorusMonopole hqs hq s ℓ r (endPerturbation hqs hq s r) ψ a →
        ∃ k : ℕ, TorusGaugeEquivalent q s ℓ (vortexSpinor r k (v k)) (vortexGauge q s k (u k))
          ψ a) ∧
      Injective fun k => (Quot.mk _ (p k) : Cylinder.EndZero he (pieceField I Φ q s)
        (fun _ => pieceForm hqs hq s r he) (pieceReference Φ hqs hq s r)) := by
  obtain ⟨v, u, hf, huniq⟩ := exists_torusMonopole_family hqs hq hΦ.period_pos hs hr hK hL hdiv
    (η := endPerturbation hqs hq s r) fun y k => endPerturbation_apply hqs hq y k
  choose hv hle hm hψ ha using hf
  choose p hp hdir using fun k =>
    hΦ.exists_endSolution hqs hq hr hA (he := he) (hv k) (hle k) (hm k) (hψ k) (ha k)
  refine ⟨v, u, p, fun k => ⟨hm k, ha k, hp k, hdir k⟩, fun ψ a h => (huniq ψ a h).exists,
    fun j k hjk => (hv j).degree_eq (hv k) fun σ hσ => ?_⟩
  set F : Cylinder.EndZero he (pieceField I Φ q s) (fun _ => pieceForm hqs hq s r he)
      (pieceReference Φ hqs hq s r) → ℝ :=
    Quot.lift (fun z => normSq (z.1.2 (Φ (radialPoint σ))).1) (by
      rintro a b ⟨g, -, hg1, -, hab⟩
      simp [hab, hg1])
  have h := congrArg F hjk
  have hval : ∀ i, F (Quot.mk _ (p i)) = 4 * r * σ ^ i * exp (v i σ) := fun i => by
    show normSq ((p i).1.2 (Φ (radialPoint σ))).1 = _
    rw [hp, hΦ.coverMap_apply (periodic_endDegreeMonopole hqs hq (endMonopole_add hqs hq (hm i))),
      normSq_endDegreeMonopole hqs hq hr.le, coreDistSq_radialPoint hσ]
  simp only [hval] at h
  exact mul_left_cancel₀ (by linarith : (4 * r) ≠ 0) (by linear_combination h)

end IsSolidTorusCover

end SeibergWitten.SolidTorus

end
