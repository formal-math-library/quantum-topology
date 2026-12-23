/-
The curvature of the connection of a unit field is along the field.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.SeibergWitten.Compactness.SpinorSquare

/-!
# The base remainder of the Weitzenböck formula

The connection `-(1/2) (e i n) n` of a unit field `n` has curvature along `n` only, so the base
remainder vanishes and the remainder of the Weitzenböck formula is the same for all unit fields:
it only depends on the frame.

## Main results

* `SeibergWitten.baseRemainder_eq_zero`: no base remainder.
* `SeibergWitten.spinorRemainder_eq_of_unit`: the remainder does not depend on the field.
-/

open scoped Manifold ContDiff Matrix
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

/-- Two vectors orthogonal to a unit vector have their cross product along it. -/
theorem cross_eq_smul_of_orthogonal {n p q : Fin 3 → ℝ} (hn : ∑ i, n i ^ 2 = 1)
    (hp : ∑ i, n i * p i = 0) (hq : ∑ i, n i * q i = 0) : p ⨯₃ q = (n ⬝ᵥ p ⨯₃ q) • n := by
  simp only [Fin.sum_univ_three] at hn hp hq
  ext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three]
  · linear_combination -(p 1 * q 2 - p 2 * q 1) * hn + (n 1 * q 2 - n 2 * q 1) * hp
      - (n 1 * p 2 - n 2 * p 1) * hq
  · linear_combination -(p 2 * q 0 - p 0 * q 2) * hn + (n 2 * q 0 - n 0 * q 2) * hp
      - (n 2 * p 0 - n 0 * p 2) * hq
  · linear_combination -(p 0 * q 1 - p 1 * q 0) * hn + (n 0 * q 1 - n 1 * q 0) * hp
      - (n 0 * p 1 - n 1 * p 0) * hq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] in
/-- **The curvature of the base connection is along the direction.** -/
theorem baseRemainder_eq_zero (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (k : Fin 3) (x : M) : baseRemainder he u k x = 0 := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set N : M → ℍ[ℝ] := fun y => imQ (direction he u y) with hNdef
  have hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ N := imQCLM.contMDiff.comp hdir
  have hdN : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e j N) := fun j =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hN
  obtain ⟨hsq, hrel⟩ := direction_relations hdir hn x
  have hp : ∀ j, frameDeriv e j N x = imQ (frameDeriv e j (direction he u) x) := fun j =>
    frameDeriv_clm_apply e j imQCLM (hdir.mdifferentiableAt h0)
  have horth : ∀ j, ∑ i, direction he u x i * frameDeriv e j (direction he u) x i = 0 := fun j => by
    have h := congrArg QuaternionAlgebra.re (hrel j).1
    rw [show frameDeriv e j (fun y => imQ (direction he u y)) x = _ from hp j] at h
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h
    simp only [Fin.sum_univ_three]
    linarith
  have hdP : ∀ i j, frameDeriv e i (baseConnection he u j) x = -(1 / 2 : ℝ) •
      (frameDeriv e j N x * frameDeriv e i N x + frameDeriv e i (frameDeriv e j N) x * N x) :=
    fun i j => by
      have hprod : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => frameDeriv e j N y * N y) x :=
        (((hdN j).mdifferentiableAt h0).hasMFDerivAt.mul'
          (hN.mdifferentiableAt h0).hasMFDerivAt).mdifferentiableAt
      rw [← frameDeriv_fun_mul e i ((hdN j).mdifferentiableAt h0) (hN.mdifferentiableAt h0)]
      exact frameDeriv_clm_apply e i ((-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℍ[ℝ]) hprod
  have hcomm := frameDeriv_frameDeriv_sub he (k + 1) (k + 2) hN x
  have hcross := cross_eq_smul_of_orthogonal (n := direction he u x)
    (by simpa [Fin.sum_univ_three] using hn x) (horth (k + 1)) (horth (k + 2))
  -- the commutator of the two derivatives
  have hbr : frameDeriv e (k + 1) N x * frameDeriv e (k + 2) N x
      - frameDeriv e (k + 2) N x * frameDeriv e (k + 1) N x =
      (2 * (direction he u x ⬝ᵥ frameDeriv e (k + 1) (direction he u) x ⨯₃
        frameDeriv e (k + 2) (direction he u) x)) • N x := by
    have hsplit : ∀ p q : Fin 3 → ℝ, imQ p * imQ q - imQ q * imQ p = (2 : ℝ) • imQ (p ⨯₃ q) :=
      fun p q => by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, cross_apply] <;> ring
    rw [hp, hp, hsplit]
    conv_lhs => rw [hcross, imQ_smul, smul_smul]
  have hmid : ∀ i j, frameDeriv e i N x * N x * (frameDeriv e j N x * N x) =
      frameDeriv e i N x * frameDeriv e j N x := fun i j => by
    have h1 : N x * frameDeriv e j N x = -(frameDeriv e j N x * N x) :=
      by
      rw [show frameDeriv e j N x * N x = _ from (hrel j).1, neg_neg]
    calc frameDeriv e i N x * N x * (frameDeriv e j N x * N x)
        = frameDeriv e i N x * (N x * frameDeriv e j N x * N x) := by simp only [mul_assoc]
      _ = _ := by
        rw [h1, neg_mul, mul_assoc (frameDeriv e j N x), show N x * N x = -1 from hsq]
        simp
  have hb : ∀ m, baseConnection he u m x = -(1 / 2 : ℝ) • (frameDeriv e m N x * N x) := fun m => rfl
  have hsum : ∑ m, structureFunction he (k + 1) (k + 2) m x • baseConnection he u m x =
      -(1 / 2 : ℝ) • ((frameDeriv e (k + 1) (frameDeriv e (k + 2) N) x
        - frameDeriv e (k + 2) (frameDeriv e (k + 1) N) x) * N x) := by
    rw [hcomm, Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [hb, smul_mul_assoc, smul_comm]
  simp only [baseRemainder, rightCurvature, hdP, hsum]
  simp only [hb, smul_mul_assoc, mul_smul_comm, hmid]
  rw [sub_mul, smul_sub]
  have hc : curvature he u x 0 0 (k + 1) (k + 2) = -(direction he u x ⬝ᵥ
      frameDeriv e (k + 1) (direction he u) x ⨯₃ frameDeriv e (k + 2) (direction he u) x) := by
    simp [curvature]
  rw [hc, show imQ (direction he u x) = N x from rfl]
  linear_combination (norm := module) (1 / 4 : ℝ) • hbr

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] in
/-- **The remainder of the Weitzenböck formula is the same for all unit fields.** -/
theorem spinorRemainder_eq_of_unit {v : (x : M) → TangentSpace I x}
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hdir' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he v))
    (hn' : ∀ x, direction he v x 0 ^ 2 + direction he v x 1 ^ 2 + direction he v x 2 ^ 2 = 1)
    (k : Fin 3) : spinorRemainder he u k = spinorRemainder he v k := by
  funext x
  simp only [spinorRemainder, baseRemainder_eq_zero hdir hn, baseRemainder_eq_zero hdir' hn']

end SeibergWitten

end
