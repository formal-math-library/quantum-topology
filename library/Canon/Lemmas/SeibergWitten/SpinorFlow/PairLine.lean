/-
The linear estimate along a line near a pair of sections without zeros.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.HolomorphicPair
import Canon.Lemmas.SeibergWitten.VortexLine.NearLine

/-!
# Pairs of sections without zeros along a line

The linearised Seiberg-Witten equations at a large multiple of a pair of holomorphic sections
without common zeros are bounded below on the product of a line and the plane. As for vortices the
mixed terms in the squares of the equations are derivatives along the line.

## Main definitions

* `SeibergWitten.VortexLine.pairFirst`, `SeibergWitten.VortexLine.pairSecond`: the linearised
  equations on the plane.

## Main result

* `SeibergWitten.PlaneVortex.IsHolomorphicPair.exists_le_line`: the estimate.
-/

open Complex MeasureTheory Metric Set SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ} {q α β : ℂ → ℂ}

/-- The first part of the linearised equations on the plane at the pair `(α, β)`. -/
def pairFirst (κ : ℝ) (q α β : ℂ → ℂ) (x y : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  adjointLinearised κ q α y z + bracketFirst κ (x z) !₂[0, β z]

/-- The second part of the linearised equations on the plane at the pair `(α, β)`. -/
def pairSecond (κ : ℝ) (q α β : ℂ → ℂ) (x y : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  linearised κ q α x z -
    (√(2 * κ) : ℂ) • !₂[I * β z * conj (y z 1), I * β z * conj (y z 0)]

/-- The equations are local. -/
theorem pair_of_eventuallyEq_zero {x y : ℂ → EuclideanSpace ℂ (Fin 2)} {z : ℂ}
    (hx : x =ᶠ[𝓝 z] 0) (hy : y =ᶠ[𝓝 z] 0) :
    pairFirst κ q α β x y z = 0 ∧ pairSecond κ q α β x y z = 0 := by
  have h1 : x z = 0 := hx.eq_of_nhds
  have h2 : y z = 0 := hy.eq_of_nhds
  rw [pairFirst, pairSecond, (linearised_of_eventuallyEq_zero hx).1,
    (linearised_of_eventuallyEq_zero hy).2, h1, h2]
  constructor <;> ext i <;> fin_cases i <;> simp [bracketFirst]

theorem pair_eq_zero {x y : ℂ → EuclideanSpace ℂ (Fin 2)} {R : ℝ} {z : ℂ}
    (h0 : ∀ z, R ≤ ‖z‖ → x z = 0 ∧ y z = 0) (hz : R + 1 ≤ ‖z‖) :
    pairFirst κ q α β x y z = 0 ∧ pairSecond κ q α β x y z = 0 := by
  have h : ∀ᶠ w in 𝓝 z, R ≤ ‖w‖ :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith : R < ‖z‖))).mono
      fun w hw => hw.le
  exact pair_of_eventuallyEq_zero (h.mono fun w hw => (h0 w hw).1) (h.mono fun w hw => (h0 w hw).2)

/-- The bilinear terms for a section of the second type. -/
theorem bracketFirst_pair (a : EuclideanSpace ℂ (Fin 2)) (b : ℂ) :
    bracketFirst κ a !₂[0, b] = (√(2 * κ) : ℂ) • !₂[I * conj (a 1) * b, I * conj (a 0) * b] := by
  ext i
  fin_cases i <;> simp [bracketFirst]

variable {x y : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {R : ℝ}

/-- The equations of a smooth family. -/
theorem contDiff_pairEquations (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℝ × ℂ => y p.1 p.2) :
    (ContDiff ℝ ∞ fun p : ℝ × ℂ => pairFirst κ q α β (x p.1) (y p.1) p.2) ∧
      ContDiff ℝ ∞ fun p : ℝ × ℂ => pairSecond κ q α β (x p.1) (y p.1) p.2 := by
  have h1 := contDiff_apply_family hx
  have h2 := contDiff_apply_family hy
  have hβ' : ContDiff ℝ ∞ fun p : ℝ × ℂ => β p.2 := hβ.comp contDiff_snd
  have hc {f : ℝ × ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun p => conj (f p) :=
    conjCLE.contDiff.comp hf
  have h3 := (contDiff_pair_family ((contDiff_const (c := I)).mul ((hc (h1 1)).mul hβ'))
    ((contDiff_const (c := I)).mul ((hc (h1 0)).mul hβ'))).const_smul (√(2 * κ) : ℂ)
  have h4 := (contDiff_pair_family ((contDiff_const (c := I)).mul (hβ'.mul (hc (h2 1))))
    ((contDiff_const (c := I)).mul (hβ'.mul (hc (h2 0))))).const_smul (√(2 * κ) : ℂ)
  simp only [pairFirst, pairSecond, bracketFirst_pair, mul_assoc]
  exact ⟨(contDiff_adjointLinearised_family hq hα hy).add h3,
    (contDiff_linearised_family hq hα hx).sub h4⟩

/-- The mixed terms of first order in the squares of the equations are a derivative along the
line. -/
theorem hasDerivAt_integral_inner (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α)
    (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℝ × ℂ => y p.1 p.2)
    (h0 : ∀ t z, R ≤ ‖z‖ → x t z = 0) (t : ℝ) :
    HasDerivAt (fun t => ∫ z, inner ℂ (x t z) (adjointLinearised κ q α (y t) z))
      ((∫ z, inner ℂ (deriv (fun s => x s z) t) (adjointLinearised κ q α (y t) z)) +
        ∫ z, inner ℂ (linearised κ q α (x t) z) (deriv (fun s => y s z) t)) t := by
  have hB : ContDiff ℝ ∞ fun p : ℝ × ℂ => adjointLinearised κ q α (y p.1) p.2 :=
    contDiff_adjointLinearised_family hq hα hy
  have h1 := hasDerivAt_integral (R := R) (hx.inner ℂ hB)
    (fun t z hz => by rw [h0 t z hz, inner_zero_left]) t
  have h2 : ∀ z, deriv (fun s => inner ℂ (x s z) (adjointLinearised κ q α (y s) z)) t =
      inner ℂ (x t z) (adjointLinearised κ q α (fun w => deriv (fun s => y s w) t) z) +
        inner ℂ (deriv (fun s => x s z) t) (adjointLinearised κ q α (y t) z) := fun z =>
    ((hasDerivAt_time hx t z).differentiableAt.hasDerivAt.inner ℂ
      (hasDerivAt_adjointLinearised hy t z)).deriv
  simp only [h2] at h1
  have h3 : ContDiff ℝ ∞ fun w => deriv (fun s => y s w) t :=
    (contDiff_deriv hy).comp (by fun_prop : ContDiff ℝ ∞ fun w : ℂ => (t, w))
  have h4 : ∀ F : ℝ × ℂ → ℂ, Continuous F → (∀ z, R ≤ ‖z‖ → F (t, z) = 0) →
      Integrable fun z => F (t, z) := fun F hF h0 =>
    (hF.comp (by fun_prop : Continuous fun z : ℂ => (t, z))).integrable_of_hasCompactSupport
      (.intro (isCompact_closedBall 0 R) fun z hz =>
        h0 z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le)
  have h5 := h4 (fun p => inner ℂ (x p.1 p.2)
      (adjointLinearised κ q α (fun w => deriv (fun s => y s w) t) p.2))
    (hx.continuous.inner ((contDiff_adjointLinearised hq hα h3).continuous.comp continuous_snd))
    fun z hz => by simp only [h0 t z hz, inner_zero_left]
  have h6 := h4 (fun p => inner ℂ (deriv (fun s => x s p.2) p.1)
      (adjointLinearised κ q α (y p.1) p.2)) ((contDiff_deriv hx).continuous.inner hB.continuous)
    fun z hz => by simp only [fun s => h0 s z hz, deriv_const, inner_zero_left]
  rwa [integral_add h5 h6, ← integral_inner_linearised hq hα (contDiff_slice hx t) h3
    (.inl (.intro (isCompact_closedBall 0 R) fun z hz => h0 t z (not_le.1 fun h =>
      hz (mem_closedBall_zero_iff.2 h)).le)), add_comm] at h1

/-- The mixed terms of order zero. -/
theorem inner_bracket_sub (a c d f : EuclideanSpace ℂ (Fin 2)) (b : ℂ) :
    inner ℂ a (bracketFirst κ c !₂[0, b]) -
        inner ℂ ((√(2 * κ) : ℂ) • !₂[I * b * conj (d 1), I * b * conj (d 0)]) f =
      √(2 * κ) * (I * (b * conj (a 0 * c 1 + c 0 * a 1) + conj b * (f 0 * d 1 + d 0 * f 1))) := by
  rw [bracketFirst_pair, inner_smul_right, inner_smul_left, conj_ofReal, PiLp.inner_apply,
    PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp
  ring

/-- The mixed terms in the squares of the equations are a derivative along the line. -/
theorem hasDerivAt_integral_pair (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℝ × ℂ => y p.1 p.2)
    (h0 : ∀ t z, R ≤ ‖z‖ → x t z = 0 ∧ y t z = 0) (t : ℝ) :
    HasDerivAt (fun t => (∫ z, inner ℂ (x t z) (adjointLinearised κ q α (y t) z)) +
        ∫ z, √(2 * κ) * (I * (β z * conj (x t z 0 * x t z 1) + conj (β z) * (y t z 0 * y t z 1))))
      ((∫ z, inner ℂ (deriv (fun s => x s z) t) (pairFirst κ q α β (x t) (y t) z)) +
        ∫ z, inner ℂ (pairSecond κ q α β (x t) (y t) z) (deriv (fun s => y s z) t)) t := by
  have hx1 := contDiff_apply_family hx
  have hy1 := contDiff_apply_family hy
  have hβ' : ContDiff ℝ ∞ fun p : ℝ × ℂ => β p.2 := hβ.comp contDiff_snd
  have hc {f : ℝ × ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun p => conj (f p) :=
    conjCLE.contDiff.comp hf
  have h1 := hasDerivAt_integral (R := R) (F := fun p : ℝ × ℂ => √(2 * κ) * (I * (β p.2 *
      conj (x p.1 p.2 0 * x p.1 p.2 1) + conj (β p.2) * (y p.1 p.2 0 * y p.1 p.2 1))))
    (contDiff_const.mul (contDiff_const.mul ((hβ'.mul (hc ((hx1 0).mul (hx1 1)))).add
      ((hc hβ').mul ((hy1 0).mul (hy1 1))))))
    (fun t z hz => by simp [(h0 t z hz).1, (h0 t z hz).2]) t
  have h2 {x : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2)
      (z : ℂ) (i : Fin 2) : HasDerivAt (fun s => x s z i) (deriv (fun s => x s z) t i) t :=
    ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_time hx t z).differentiableAt.hasDerivAt
  have h3 (z : ℂ) : deriv (fun s => √(2 * κ) * (I * (β z * conj (x s z 0 * x s z 1) +
      conj (β z) * (y s z 0 * y s z 1)))) t =
      inner ℂ (deriv (fun s => x s z) t) (pairFirst κ q α β (x t) (y t) z) -
        inner ℂ (deriv (fun s => x s z) t) (adjointLinearised κ q α (y t) z) -
          (inner ℂ (linearised κ q α (x t) z) (deriv (fun s => y s z) t) -
            inner ℂ (pairSecond κ q α β (x t) (y t) z) (deriv (fun s => y s z) t)) := by
    rw [← inner_sub_right, ← inner_sub_left, pairFirst, pairSecond, add_sub_cancel_left,
      sub_sub_cancel, inner_bracket_sub]
    exact ((((conjCLE.hasFDerivAt.comp_hasDerivAt t ((h2 hx z 0).mul (h2 hx z 1))).const_mul
      (β z)).add (((h2 hy z 0).mul (h2 hy z 1)).const_mul (conj (β z)))).const_mul I).const_mul
        (√(2 * κ) : ℂ) |>.deriv
  have hi (F : ℝ × ℂ → ℂ) (hF : Continuous F) (h0 : ∀ z, R ≤ ‖z‖ → F (t, z) = 0) :
      Integrable fun z => F (t, z) :=
    (hF.comp (by fun_prop : Continuous fun z : ℂ => (t, z))).integrable_of_hasCompactSupport
      (.intro (isCompact_closedBall 0 R) fun z hz =>
        h0 z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le)
  have hA (z : ℂ) (hz : R ≤ ‖z‖) : deriv (fun s => x s z) t = 0 := by
    simp only [fun s => (h0 s z hz).1, deriv_const]
  have hE (z : ℂ) (hz : R ≤ ‖z‖) : deriv (fun s => y s z) t = 0 := by
    simp only [fun s => (h0 s z hz).2, deriv_const]
  have hP := contDiff_pairEquations (κ := κ) hq hα hβ hx hy
  have i1 := hi (fun p => inner ℂ (deriv (fun s => x s p.2) p.1)
      (pairFirst κ q α β (x p.1) (y p.1) p.2))
    ((contDiff_deriv hx).continuous.inner hP.1.continuous)
    fun z hz => by simp only [hA z hz, inner_zero_left]
  have i2 := hi (fun p => inner ℂ (deriv (fun s => x s p.2) p.1)
      (adjointLinearised κ q α (y p.1) p.2))
    ((contDiff_deriv hx).continuous.inner
      (contDiff_adjointLinearised_family hq hα hy).continuous)
    fun z hz => by simp only [hA z hz, inner_zero_left]
  have i3 := hi (fun p => inner ℂ (linearised κ q α (x p.1) p.2) (deriv (fun s => y s p.2) p.1))
    ((contDiff_linearised_family hq hα hx).continuous.inner (contDiff_deriv hy).continuous)
    fun z hz => by simp only [hE z hz, inner_zero_right]
  have i4 := hi (fun p => inner ℂ (pairSecond κ q α β (x p.1) (y p.1) p.2)
      (deriv (fun s => y s p.2) p.1))
    (hP.2.continuous.inner (contDiff_deriv hy).continuous)
    fun z hz => by simp only [hE z hz, inner_zero_right]
  have h4 {f g h k : ℂ → ℂ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
      (hk : Integrable k) : ∫ z, (f z - g z - (h z - k z)) =
        (∫ z, f z) - (∫ z, g z) - ((∫ z, h z) - ∫ z, k z) := by
    rw [← integral_sub hf hg, ← integral_sub hh hk]
    exact integral_sub (hf.sub hg) (hh.sub hk)
  simp only [h3] at h1
  refine ((hasDerivAt_integral_inner hq hα hx hy (fun t z hz => (h0 t z hz).1) t).add
    (h1.congr_deriv (h4 i1 i2 i3 i4))).congr_deriv ?_
  ring

/-- The equations on the plane are bounded by those along the line. -/
theorem integral_pair_le (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℝ × ℂ => y p.1 p.2)
    (h0 : ∀ t z, R ≤ ‖z‖ → x t z = 0 ∧ y t z = 0) {l : ℝ} (hl : 0 < l)
    (hxl : ∀ t, x (t + l) = x t) (hyl : ∀ t, y (t + l) = y t) (ρ : ℝ) :
    ρ ^ 2 * ∫ t in 0..l, ∫ z, (‖pairFirst κ q α β (x t) (y t) z‖ ^ 2 +
        ‖pairSecond κ q α β (x t) (y t) z‖ ^ 2) ≤
      ∫ t in 0..l, ∫ z, (‖I • deriv (fun s => x s z) t +
          (ρ : ℂ) • pairFirst κ q α β (x t) (y t) z‖ ^ 2 +
        ‖(ρ : ℂ) • pairSecond κ q α β (x t) (y t) z - I • deriv (fun s => y s z) t‖ ^ 2) := by
  set A : ℝ × ℂ → EuclideanSpace ℂ (Fin 2) := fun p => deriv (fun s => x s p.2) p.1
  set E : ℝ × ℂ → EuclideanSpace ℂ (Fin 2) := fun p => deriv (fun s => y s p.2) p.1
  set B : ℝ × ℂ → EuclideanSpace ℂ (Fin 2) := fun p => pairFirst κ q α β (x p.1) (y p.1) p.2
  set D : ℝ × ℂ → EuclideanSpace ℂ (Fin 2) := fun p => pairSecond κ q α β (x p.1) (y p.1) p.2
  have hA : Continuous A := (contDiff_deriv hx).continuous
  have hE : Continuous E := (contDiff_deriv hy).continuous
  have hB : Continuous B := (contDiff_pairEquations hq hα hβ hx hy).1.continuous
  have hD : Continuous D := (contDiff_pairEquations hq hα hβ hx hy).2.continuous
  have hA0 (t : ℝ) (z : ℂ) (hz : R + 1 ≤ ‖z‖) : A (t, z) = 0 := by
    simp only [A, fun s => (h0 s z (by linarith)).1, deriv_const]
  have hE0 (t : ℝ) (z : ℂ) (hz : R + 1 ≤ ‖z‖) : E (t, z) = 0 := by
    simp only [E, fun s => (h0 s z (by linarith)).2, deriv_const]
  have hP0 (t : ℝ) (z : ℂ) (hz : R + 1 ≤ ‖z‖) : B (t, z) = 0 ∧ D (t, z) = 0 :=
    pair_eq_zero (h0 t) hz
  have hLp {F : ℝ × ℂ → EuclideanSpace ℂ (Fin 2)} (hF : Continuous F)
      (h0 : ∀ t z, R + 1 ≤ ‖z‖ → F (t, z) = 0) (t : ℝ) : MemLp (fun z => F (t, z)) 2 :=
    (hF.comp (by fun_prop : Continuous fun z : ℂ => (t, z))).memLp_of_hasCompactSupport
      (.intro (isCompact_closedBall 0 (R + 1)) fun z hz =>
        h0 t z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le)
  have hn {F : ℝ × ℂ → EuclideanSpace ℂ (Fin 2)} (hF : Continuous F)
      (h0 : ∀ t z, R + 1 ≤ ‖z‖ → F (t, z) = 0) : Continuous fun t => ∫ z, ‖F (t, z)‖ ^ 2 :=
    continuous_integral (F := fun p => ‖F p‖ ^ 2) (R := R + 1) (hF.norm.pow 2)
      fun t z hz => by simp [h0 t z hz]
  set G : ℝ → ℂ := fun t => (∫ z, inner ℂ (A (t, z)) (B (t, z))) +
    ∫ z, inner ℂ (D (t, z)) (E (t, z))
  have hGc : Continuous G :=
    (continuous_integral (F := fun p => inner ℂ (A p) (B p)) (hA.inner hB)
      fun t z hz => by rw [hA0 t z hz, inner_zero_left]).add
    (continuous_integral (F := fun p => inner ℂ (D p) (E p)) (hD.inner hE)
      fun t z hz => by rw [hE0 t z hz, inner_zero_right])
  have hG0 : ∫ t in 0..l, (2 * ρ * I * G t).re = 0 := by
    have h1 : Continuous fun t => 2 * ρ * I * G t := continuous_const.mul hGc
    refine (reCLM.intervalIntegral_comp_comm (h1.intervalIntegrable 0 l)).trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_integral_pair hq hα hβ hx hy h0 t) (hGc.intervalIntegrable _ _)]
    simp only [show x l = x 0 by simpa using hxl 0, show y l = y 0 by simpa using hyl 0, sub_self,
      mul_zero, map_zero]
  have h1 (t : ℝ) := integral_norm_sq_line (hLp hA hA0 t) (hLp hB (fun t z hz => (hP0 t z hz).1) t)
    (hLp hD (fun t z hz => (hP0 t z hz).2) t) (hLp hE hE0 t) (m := fun _ => 0) MemLp.zero'
    (by simp) (by simp) ρ
  simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero] at h1
  have hB1 := hn hB fun t z hz => (hP0 t z hz).1
  have hD1 := hn hD fun t z hz => (hP0 t z hz).2
  have hQ : Continuous fun t => (∫ z, ‖A (t, z)‖ ^ 2) + (∫ z, ‖E (t, z)‖ ^ 2) +
      ρ ^ 2 * ((∫ z, ‖B (t, z)‖ ^ 2) + ∫ z, ‖D (t, z)‖ ^ 2) :=
    ((hn hA hA0).add (hn hE hE0)).add ((hB1.add hD1).const_mul _)
  have h2 : ∫ t in 0..l, ∫ z, (‖I • A (t, z) + (ρ : ℂ) • B (t, z)‖ ^ 2 +
      ‖(ρ : ℂ) • D (t, z) - I • E (t, z)‖ ^ 2) = ∫ t in 0..l, ((∫ z, ‖A (t, z)‖ ^ 2) +
        (∫ z, ‖E (t, z)‖ ^ 2) + ρ ^ 2 * ((∫ z, ‖B (t, z)‖ ^ 2) + ∫ z, ‖D (t, z)‖ ^ 2)) := by
    simp only [h1]
    refine (intervalIntegral.integral_sub (hQ.intervalIntegrable 0 l)
      ((continuous_re.comp (continuous_const.mul hGc)).intervalIntegrable 0 l)).trans ?_
    exact sub_eq_self.2 hG0
  refine le_of_le_of_eq ?_ h2.symm
  have h3 (t : ℝ) : ∫ z, (‖B (t, z)‖ ^ 2 + ‖D (t, z)‖ ^ 2) =
      (∫ z, ‖B (t, z)‖ ^ 2) + ∫ z, ‖D (t, z)‖ ^ 2 :=
    integral_add ((memLp_two_iff_integrable_sq_norm (hLp hB (fun t z hz => (hP0 t z hz).1) t).1).1
      (hLp hB (fun t z hz => (hP0 t z hz).1) t)) ((memLp_two_iff_integrable_sq_norm
        (hLp hD (fun t z hz => (hP0 t z hz).2) t).1).1 (hLp hD (fun t z hz => (hP0 t z hz).2) t))
  have h4 : Continuous fun t => ρ ^ 2 * ∫ z, (‖B (t, z)‖ ^ 2 + ‖D (t, z)‖ ^ 2) := by
    simp only [h3]
    exact (hB1.add hD1).const_mul _
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hl.le (h4.intervalIntegrable _ _)
    (hQ.intervalIntegrable _ _) fun t _ => (congrArg (ρ ^ 2 * ·) (h3 t)).trans_le ?_
  exact le_add_of_nonneg_left (add_nonneg (integral_nonneg fun z => sq_nonneg _)
    (integral_nonneg fun z => sq_nonneg _))

/-- **The linear estimate along a line near a pair of sections without zeros**, for operators near
the linearised equations at a large multiple of the pair. -/
theorem _root_.SeibergWitten.PlaneVortex.IsHolomorphicPair.exists_le_line
    (h : IsHolomorphicPair q α β) (hκ : 0 < κ) :
    ∃ c, 0 < c ∧ ∀ (ρ s l R : ℝ) (x y F G : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)), 1 ≤ s → 0 < l →
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℝ × ℂ => y p.1 p.2) →
      Continuous (fun p : ℝ × ℂ => F p.1 p.2) → Continuous (fun p : ℝ × ℂ => G p.1 p.2) →
      (∀ t, x (t + l) = x t) → (∀ t, y (t + l) = y t) →
      (∀ t z, R ≤ ‖z‖ → x t z = 0 ∧ y t z = 0 ∧ F t z = 0 ∧ G t z = 0) →
      (∀ t z, ‖I • deriv (fun s => x s z) t + (ρ : ℂ) •
            pairFirst κ q (fun w => s * α w) (fun w => s * β w) (x t) (y t) z - F t z‖ ^ 2 +
          ‖(ρ : ℂ) • pairSecond κ q (fun w => s * α w) (fun w => s * β w) (x t) (y t) z -
            I • deriv (fun s => y s z) t - G t z‖ ^ 2 ≤
        c * ρ ^ 2 * (planeEnergy q (x t) z + planeEnergy q (y t) z +
          s ^ 2 * (‖x t z‖ ^ 2 + ‖y t z‖ ^ 2))) →
      c * (s * ρ) ^ 2 * ∫ t in 0..l, ∫ z, (‖x t z‖ ^ 2 + ‖y t z‖ ^ 2) ≤
        ∫ t in 0..l, ∫ z, (‖F t z‖ ^ 2 + ‖G t z‖ ^ 2) := by
  obtain ⟨c, hc, h1⟩ := h.exists_le_pair hκ
  refine ⟨c / 8, by positivity, fun ρ s l R x y F G hs hl hx hy hF hG hxl hyl h0 hE => ?_⟩
  have hq := h.contDiff_connection
  have hα : ContDiff ℝ ∞ fun w => s * α w := contDiff_const.mul h.contDiff_fst
  have hβ : ContDiff ℝ ∞ fun w => s * β w := contDiff_const.mul h.contDiff_snd
  set Γ : ℝ × ℂ → ℝ := fun p => planeEnergy q (x p.1) p.2 + planeEnergy q (y p.1) p.2 +
    s ^ 2 * (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2)
  have hXc : Continuous fun p : ℝ × ℂ => ‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2 :=
    (hx.continuous.norm.pow 2).add (hy.continuous.norm.pow 2)
  have hX0 (t : ℝ) (z : ℂ) (hz : R ≤ ‖z‖) : ‖x t z‖ ^ 2 + ‖y t z‖ ^ 2 = 0 := by
    simp [(h0 t z hz).1, (h0 t z hz).2.1]
  have hΓc : Continuous Γ := ((continuous_planeEnergy hq.continuous hx).add
    (continuous_planeEnergy hq.continuous hy)).add (hXc.const_mul _)
  have hΓ0 (t : ℝ) (z : ℂ) (hz : R + 1 ≤ ‖z‖) : Γ (t, z) = 0 := by
    have h2 : ∀ᶠ w in 𝓝 z, R ≤ ‖w‖ :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith : R < ‖z‖))).mono
        fun w hw => hw.le
    simp only [Γ, planeEnergy_of_eventuallyEq_zero (h2.mono fun w hw => (h0 t w hw).1),
      planeEnergy_of_eventuallyEq_zero (h2.mono fun w hw => (h0 t w hw).2.1),
      hX0 t z (by linarith), mul_zero, add_zero]
  set N : ℝ × ℂ → ℝ := fun p => ‖F p.1 p.2‖ ^ 2 + ‖G p.1 p.2‖ ^ 2
  have hNc : Continuous N := (hF.norm.pow 2).add (hG.norm.pow 2)
  have hN0 (t : ℝ) (z : ℂ) (hz : R ≤ ‖z‖) : N (t, z) = 0 := by
    simp [N, (h0 t z hz).2.2.1, (h0 t z hz).2.2.2]
  have hi {f : ℝ × ℂ → ℝ} {r : ℝ} (hf : Continuous f) (h0 : ∀ t z, r ≤ ‖z‖ → f (t, z) = 0) (t : ℝ) :
      Integrable fun z => f (t, z) :=
    (hf.comp (by fun_prop : Continuous fun z : ℂ => (t, z))).integrable_of_hasCompactSupport
      (.intro (isCompact_closedBall 0 r) fun z hz =>
        h0 t z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le)
  have hNt := continuous_integral hNc hN0
  have hΓt := continuous_integral hΓc hΓ0
  have hcs (x : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (h : ∀ t z, R ≤ ‖z‖ → x t z = 0) (t : ℝ) :
      HasCompactSupport (x t) := .intro (isCompact_closedBall 0 R) fun z hz =>
        h t z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le
  have h2 (t : ℝ) : c / 2 * ∫ z, Γ (t, z) ≤
      ∫ z, (‖pairFirst κ q (fun w => s * α w) (fun w => s * β w) (x t) (y t) z‖ ^ 2 +
        ‖pairSecond κ q (fun w => s * α w) (fun w => s * β w) (x t) (y t) z‖ ^ 2) := by
    refine le_trans ?_ (h1 s (x t) (y t) hs (contDiff_slice hx t) (contDiff_slice hy t)
      (hcs x (fun t z hz => (h0 t z hz).1) t) (hcs y (fun t z hz => (h0 t z hz).2.1) t))
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have i1 := hi hΓc hΓ0 t
    have i2 := hi hXc hX0 t
    have h3 : ∫ z, (‖x t z‖ ^ 2 + ‖y t z‖ ^ 2) ≤ (∫ z, Γ (t, z)) / 2 := by
      rw [← integral_div]
      refine integral_mono i2 (i1.div_const 2) fun z => ?_
      simp only [Γ, planeEnergy]
      have h4 := le_mul_of_one_le_left (add_nonneg (sq_nonneg ‖x t z‖) (sq_nonneg ‖y t z‖))
        (one_le_pow₀ hs (n := 2))
      linarith [sq_nonneg ‖fderiv ℝ (fun w => x t w 0) z‖,
        sq_nonneg ‖fderiv ℝ (fun w => y t w 0) z‖, sq_nonneg ‖del q (fun w => x t w 1) z‖,
        sq_nonneg ‖del q (fun w => y t w 1) z‖, sq_nonneg ‖dbar q (fun w => x t w 1) z‖,
        sq_nonneg ‖dbar q (fun w => y t w 1) z‖]
    refine le_of_le_of_eq (le_sub_iff_add_le.2 ((add_le_add_right h3 _).trans_eq
      (add_halves _))) ?_
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Γ, planeEnergy]
    ring
  have h3 := integral_pair_le (κ := κ) hq hα hβ hx hy
    (fun t z hz => ⟨(h0 t z hz).1, (h0 t z hz).2.1⟩) hl hxl hyl ρ
  have h4 : c / 2 * ∫ t in 0..l, ∫ z, Γ (t, z) ≤ ∫ t in 0..l,
      ∫ z, (‖pairFirst κ q (fun w => s * α w) (fun w => s * β w) (x t) (y t) z‖ ^ 2 +
        ‖pairSecond κ q (fun w => s * α w) (fun w => s * β w) (x t) (y t) z‖ ^ 2) := by
    have hP := contDiff_pairEquations (κ := κ) hq hα hβ hx hy
    have h4 := continuous_integral (R := R + 1) (F := fun p : ℝ × ℂ =>
      ‖pairFirst κ q (fun w => s * α w) (fun w => s * β w) (x p.1) (y p.1) p.2‖ ^ 2 +
        ‖pairSecond κ q (fun w => s * α w) (fun w => s * β w) (x p.1) (y p.1) p.2‖ ^ 2)
      ((hP.1.continuous.norm.pow 2).add (hP.2.continuous.norm.pow 2)) fun t z hz => by
        obtain ⟨h4, h5⟩ := pair_eq_zero (κ := κ) (q := q) (α := fun w => s * α w)
          (β := fun w => s * β w) (fun z hz => ⟨(h0 t z hz).1, (h0 t z hz).2.1⟩) hz
        simp [h4, h5]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hl.le ((hΓt.const_mul _).intervalIntegrable _ _)
      (h4.intervalIntegrable _ _) fun t _ => h2 t
  have h5 (t : ℝ) : ∫ z, (‖I • deriv (fun s => x s z) t + (ρ : ℂ) •
        pairFirst κ q (fun w => s * α w) (fun w => s * β w) (x t) (y t) z‖ ^ 2 +
      ‖(ρ : ℂ) • pairSecond κ q (fun w => s * α w) (fun w => s * β w) (x t) (y t) z -
        I • deriv (fun s => y s z) t‖ ^ 2) ≤
      2 * (∫ z, N (t, z)) + c / 4 * ρ ^ 2 * ∫ z, Γ (t, z) := by
    have i1 := (hi hNc hN0 t).const_mul 2
    have i2 := (hi hΓc hΓ0 t).const_mul (c / 4 * ρ ^ 2)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) (i1.add i2)
      (ae_of_all _ fun z => ?_)
    have h6 (a b : EuclideanSpace ℂ (Fin 2)) : ‖a‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 2 * ‖a - b‖ ^ 2 := by
      have h7 : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by simpa using norm_add_le b (a - b)
      nlinarith [pow_le_pow_left₀ (norm_nonneg a) h7 2, sq_nonneg (‖b‖ - ‖a - b‖)]
    refine (add_le_add (h6 _ (F t z)) (h6 _ (G t z))).trans ?_
    have h7 := hE t z
    simp only [N, Γ]
    linarith
  have c1 : Continuous fun t => 2 * ∫ z, N (t, z) := hNt.const_mul 2
  have c2 : Continuous fun t => c / 4 * ρ ^ 2 * ∫ z, Γ (t, z) := hΓt.const_mul _
  have h6 : ∫ t in 0..l, ∫ z, (‖I • deriv (fun s => x s z) t + (ρ : ℂ) •
        pairFirst κ q (fun w => s * α w) (fun w => s * β w) (x t) (y t) z‖ ^ 2 +
      ‖(ρ : ℂ) • pairSecond κ q (fun w => s * α w) (fun w => s * β w) (x t) (y t) z -
        I • deriv (fun s => y s z) t‖ ^ 2) ≤
      2 * (∫ t in 0..l, ∫ z, N (t, z)) + c / 4 * ρ ^ 2 * ∫ t in 0..l, ∫ z, Γ (t, z) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le]
    exact integral_mono_of_nonneg (ae_of_all _ fun t => integral_nonneg fun z => by positivity)
      (((c1.add c2).integrableOn_Icc).mono_set Ioc_subset_Icc_self) (ae_of_all _ h5)
  have h7 : s ^ 2 * ∫ t in 0..l, ∫ z, (‖x t z‖ ^ 2 + ‖y t z‖ ^ 2) ≤
      ∫ t in 0..l, ∫ z, Γ (t, z) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hl.le
      (((continuous_integral hXc hX0).const_mul _).intervalIntegrable _ _)
        (hΓt.intervalIntegrable _ _) fun t _ => ?_
    rw [← integral_const_mul]
    refine integral_mono ((hi hXc hX0 t).const_mul _) (hi hΓc hΓ0 t) fun z => ?_
    exact le_add_of_nonneg_left (add_nonneg (planeEnergy_nonneg _ _) (planeEnergy_nonneg _ _))
  have h8 := mul_le_mul_of_nonneg_left h4 (sq_nonneg ρ)
  have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ c / 8 * ρ ^ 2 by positivity)
  rw [mul_pow]
  linarith

end SeibergWitten.VortexLine
