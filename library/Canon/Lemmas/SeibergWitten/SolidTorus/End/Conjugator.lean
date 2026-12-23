/-
The maps to the unit quaternions which unwind a vortex on the end of the solid torus.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Phase
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Monopole

/-!
# Unwinding a vortex

On the end a vortex of degree `k` is a phase of angle `-k θ` about the direction
`(sin θ, -cos θ, 0)` of the core field times a real spinor.  The phase of angle `k θ` extends
over the core as the unit multiple of `χ (σ) z ^ k + (1 - χ (σ)) k₃`, `z ^ k` read about that
direction and `k₃` the last unit, which is orthogonal to all such phases.

## Main definitions

* `SeibergWitten.SolidTorus.endConjugator`: the map.

## Main results

* `SeibergWitten.SolidTorus.normSq_endConjugator`: it has values in the unit quaternions.
* `SeibergWitten.SolidTorus.contDiff_endConjugator`: it is smooth.
* `SeibergWitten.SolidTorus.endConjugator_endMap`: on the end it is the phase.
-/

open scoped ContDiff Quaternion Topology
open Set Filter Function Quaternion Real SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.SolidTorus

/-- The power of the disc coordinate read about the horizontal direction, cut off to the last unit
at the core. -/
def endConjugatorAux (k : ℕ) (y : Fin 3 → ℝ) : ℍ[ℝ] :=
  smoothTransition (coreDistSq y - 1) • (((discCoord y ^ k).re : ℍ[ℝ]) -
      (discCoord y ^ k).im • imQ ![y 2 / √(coreDistSq y), -(y 1 / √(coreDistSq y)), 0]) +
    (1 - smoothTransition (coreDistSq y - 1)) • imQ (Pi.single 2 1)

/-- The map which unwinds the vortex of degree `k` on the end. -/
def endConjugator (k : ℕ) (y : Fin 3 → ℝ) : ℍ[ℝ] :=
  (√(normSq (endConjugatorAux k y)))⁻¹ • endConjugatorAux k y

theorem normSq_discCoord_pow (k : ℕ) (y : Fin 3 → ℝ) :
    (discCoord y ^ k).re ^ 2 + (discCoord y ^ k).im ^ 2 = coreDistSq y ^ k := by
  have h : Complex.normSq (discCoord y) = coreDistSq y := by
    simp [discCoord, Complex.normSq_apply, coreDistSq]
    ring
  rw [← h, ← map_pow Complex.normSq, Complex.normSq_apply, sq, sq]

theorem normSq_endConjugatorAux_pos (k : ℕ) (y : Fin 3 → ℝ) :
    0 < normSq (endConjugatorAux k y) := by
  unfold endConjugatorAux
  set χ := smoothTransition (coreDistSq y - 1) with hχ
  rcases eq_or_ne χ 0 with h0 | h0
  · simp [h0, Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have hσ : 1 < coreDistSq y := by
    by_contra h
    exact h0 (smoothTransition.zero_of_nonpos (by linarith [not_lt.1 h]))
  set a := y 2 / √(coreDistSq y)
  set b := -(y 1 / √(coreDistSq y))
  have hn : a ^ 2 + b ^ 2 = 1 := sq_div_sqrt_coreDistSq (zero_lt_one.trans hσ)
  have hz := normSq_discCoord_pow k y
  set R := (discCoord y ^ k).re
  set J := (discCoord y ^ k).im
  have h2 : (χ * R) ^ 2 + (χ * (J * a)) ^ 2 + (χ * (J * b)) ^ 2 = χ ^ 2 * coreDistSq y ^ k := by
    linear_combination χ ^ 2 * J ^ 2 * hn + χ ^ 2 * hz
  have h1 : 0 < χ ^ 2 * coreDistSq y ^ k := by positivity
  simp [Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  nlinarith [sq_nonneg (1 - χ)]

/-- **It has values in the unit quaternions.** -/
theorem normSq_endConjugator (k : ℕ) (y : Fin 3 → ℝ) : normSq (endConjugator k y) = 1 := by
  have h := normSq_endConjugatorAux_pos k y
  rw [endConjugator, Quaternion.normSq_smul, inv_pow, sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- It is invariant under the translations along the core. -/
theorem endConjugator_add (k : ℕ) (y : Fin 3 → ℝ) (t : ℝ) :
    endConjugator k (y + Pi.single 0 t) = endConjugator k y := by
  have h : discCoord (Pi.single 0 t : Fin 3 → ℝ) = 0 := by simp [discCoord]
  simp [endConjugator, endConjugatorAux, coreDistSq, map_add, h]

theorem contDiff_endConjugatorAux (k : ℕ) : ContDiff ℝ ∞ (endConjugatorAux k) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  rcases lt_or_ge (coreDistSq y) 1 with h | h
  · refine (contDiffAt_const (c := imQ (Pi.single 2 (1 : ℝ)))).congr_of_eventuallyEq ?_
    filter_upwards [(contDiff_coreDistSq (n := ∞)).continuous.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds h)] with z hz
    have hz' : coreDistSq z < 1 := hz
    simp [endConjugatorAux,
      smoothTransition.zero_of_nonpos (show coreDistSq z - 1 ≤ 0 by linarith)]
  · have hne : coreDistSq y ≠ 0 := by linarith
    have hS : ∀ j, ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ => z j / √(coreDistSq z)) y := fun j =>
      (contDiff_apply ℝ ℝ j).contDiffAt.div (contDiff_coreDistSq.contDiffAt.sqrt hne)
        (Real.sqrt_pos.2 (by linarith)).ne'
    have hχ : ContDiffAt ℝ ∞ (fun z => smoothTransition (coreDistSq z - 1)) y :=
      (smoothTransition.contDiff.comp (contDiff_coreDistSq.sub contDiff_const)).contDiffAt
    have hp : ContDiff ℝ ∞ fun z => discCoord z ^ k := discCoord.contDiff.pow k
    have hn : ContDiffAt ℝ ∞
        (fun z : Fin 3 → ℝ => ![z 2 / √(coreDistSq z), -(z 1 / √(coreDistSq z)), 0]) y :=
      contDiffAt_pi.2 fun i => by
        fin_cases i <;> [exact hS 2; exact (hS 1).neg; exact contDiffAt_const]
    have hre : ContDiffAt ℝ ∞ (fun z => ((discCoord z ^ k).re : ℍ[ℝ])) y :=
      ((algebraMapCLM ℝ ℍ[ℝ]).contDiff.comp (Complex.reCLM.contDiff.comp hp)).contDiffAt
    exact (hχ.smul (hre.sub ((Complex.imCLM.contDiff.comp hp).contDiffAt.smul
      (imQCLM.contDiff.contDiffAt.comp y hn)))).add
        ((contDiffAt_const.sub hχ).smul contDiffAt_const)

/-- **It is smooth.** -/
theorem contDiff_endConjugator (k : ℕ) : ContDiff ℝ ∞ (endConjugator k) := by
  have h := contDiff_endConjugatorAux k
  have hN : ContDiff ℝ ∞ fun y => normSq (endConjugatorAux k y) := by
    simp only [Quaternion.normSq_eq_norm_mul_self, ← sq]
    exact h.norm_sq ℝ
  exact ((hN.sqrt fun y => (normSq_endConjugatorAux_pos k y).ne').inv fun y =>
    (Real.sqrt_pos.2 (normSq_endConjugatorAux_pos k y)).ne').smul h

/-- **On the end it is the phase.** -/
theorem endConjugator_endMap (s : ℝ) (k : ℕ) {u : Fin 3 → ℝ} (hu : 2 ≤ exp (2 * u 2)) :
    endConjugator k (endMap s u) =
      phaseQuat ![sin (endAngle s u), -cos (endAngle s u), 0] (k * endAngle s u) := by
  have hsq : √(coreDistSq (endMap s u)) = exp (u 2) := by
    rw [coreDistSq_endMap, two_mul, exp_add, sqrt_mul_self (exp_pos _).le]
  have hd : discCoord (endMap s u) =
      (exp (u 2) : ℂ) * Complex.exp (((-endAngle s u : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp [discCoord, endMap, Complex.exp_re, Complex.exp_im, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re]
  have hzk : discCoord (endMap s u) ^ k = ((exp (u 2) ^ k : ℝ) : ℂ) *
      Complex.exp (((-(k * endAngle s u) : ℝ) : ℂ) * Complex.I) := by
    rw [hd, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hn : (![endMap s u 2 / exp (u 2), -(endMap s u 1 / exp (u 2)), 0] : Fin 3 → ℝ) =
      ![sin (endAngle s u), -cos (endAngle s u), 0] := by
    have hne := (exp_pos (u 2)).ne'
    simp [endMap, mul_div_cancel_left₀, hne]
  have haux : endConjugatorAux k (endMap s u) = exp (u 2) ^ k •
      phaseQuat ![sin (endAngle s u), -cos (endAngle s u), 0] (k * endAngle s u) := by
    unfold endConjugatorAux
    rw [hsq, hn, coreDistSq_endMap, smoothTransition.one_of_one_le (by linarith), one_smul,
      sub_self, zero_smul, add_zero, hzk]
    generalize exp (u 2) ^ k = E
    ext <;> simp [phaseQuat, Complex.exp_re, Complex.exp_im, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
      -Complex.ofReal_pow] <;> ring
  have hp : normSq (phaseQuat ![sin (endAngle s u), -cos (endAngle s u), 0]
      (k * endAngle s u)) = 1 :=
    normSq_phaseQuat (by
      simp [dotProduct, Fin.sum_univ_three]
      linear_combination sin_sq_add_cos_sq (endAngle s u)) _
  rw [endConjugator, haux, Quaternion.normSq_smul, hp, mul_one, sqrt_sq (by positivity), smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

end SeibergWitten.SolidTorus

end
