/-
Squeezing the three-sphere of unit quaternions into a cap around minus one.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.InstantonFloer.StereographicDegree

/-!
# Collapsing the sphere outside a cap

The cap map sends `v ∈ ℝ³` to the direction of `(1 - 2 σ) - σ v`, for a smooth weight `σ` of `|v|`
that is `1` at the origin and `0` outside the unit ball: it is `-1` at the origin and `1` outside
the unit ball.  The identity of the unit quaternions is smoothly homotopic, compatibly with
conjugation, to the map which is the cap map of `-(im y) / r` on the half sphere `re y < 0` and
`1` elsewhere; for neither that quaternion nor the segment from it to `y` vanishes.

## Main definitions

* `FarTopology.InstantonClosed.imPart`: the imaginary part as a vector.
* `FarTopology.InstantonClosed.capMap`: the cap map.

## Main results

* `FarTopology.InstantonClosed.exists_collapse`: the homotopy.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open Set SingularInstanton InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- The real part of a quaternion is smooth. -/
theorem contDiff_quaternion_re : ContDiff ℝ ∞ fun q : ℍ[ℝ] => q.re :=
  (LinearMap.toContinuousLinearMap (IsLinearMap.mk' (fun q : ℍ[ℝ] => q.re)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩)).contDiff

/-- A smooth family of maps is smooth after division by the norm, where it does not vanish. -/
theorem contDiffAt_norm_inv_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w : X → ℍ[ℝ]} {x : X} (hw : ContDiffAt ℝ ∞ w x) (h : w x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => ‖w y‖⁻¹ • w y) x :=
  ((hw.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul hw

/-- The imaginary part as a vector of `ℝ³`. -/
def imPart : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ∑ c, (innerSL ℝ (imUnit c)).smulRight (EuclideanSpace.single c (1 : ℝ))

/-- The components of the imaginary part. -/
theorem imPart_apply (v : ℍ[ℝ]) (c : Fin 3) : imPart v c = ⟪imUnit c, v⟫ := by
  fin_cases c <;>
    simp [imPart, Fin.sum_univ_three, ContinuousLinearMap.smulRight_apply]

/-- The imaginary quaternion with given components. -/
def imVector : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
  ∑ c, (EuclideanSpace.proj c).smulRight (imUnit c)

/-- The coordinates of an imaginary quaternion with given components. -/
theorem imVector_apply (v : EuclideanSpace ℝ (Fin 3)) :
    (imVector v).re = 0 ∧ (imVector v).imI = v 0 ∧ (imVector v).imJ = v 1 ∧
      (imVector v).imK = v 2 := by
  simp [imVector, Fin.sum_univ_three, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]

/-- The imaginary quaternion of the imaginary part. -/
theorem imVector_imPart (y : ℍ[ℝ]) : imVector (imPart y) = y.im := by
  obtain ⟨h0, h1, h2, h3⟩ := imVector_apply (imPart y)
  ext <;> simp [h0, h1, h2, h3, imPart_apply, Quaternion.inner_def, imUnit_re, imUnit_imI,
    imUnit_imJ, imUnit_imK]

/-- The imaginary part changes sign under conjugation. -/
theorem imPart_star (y : ℍ[ℝ]) : imPart (star y) = -imPart y := by
  ext c
  fin_cases c <;> simp [imPart_apply, Quaternion.inner_def, imUnit_re, imUnit_imI, imUnit_imJ,
    imUnit_imK]

/-- A unit quaternion has imaginary part of square norm `1 - re²`. -/
theorem norm_imPart_sq {y : ℍ[ℝ]} (hy : ‖y‖ = 1) : ‖imPart y‖ ^ 2 = 1 - y.re ^ 2 := by
  have h := Quaternion.normSq_eq_norm_mul_self y
  rw [Quaternion.normSq_def', hy] at h
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [imPart_apply, Quaternion.inner_def, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]
  linarith

/-- The quaternion whose direction is the cap map. -/
def capNumerator (v : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  (1 - 2 * Real.smoothTransition (1 - ‖v‖ ^ 2)) • (1 : ℍ[ℝ]) -
    Real.smoothTransition (1 - ‖v‖ ^ 2) • imVector v

/-- The cap map: `-1` at the origin and `1` outside the unit ball. -/
def capMap (v : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  ‖capNumerator v‖⁻¹ • capNumerator v

/-- The numerator does not vanish. -/
theorem capNumerator_ne_zero (v : EuclideanSpace ℝ (Fin 3)) : capNumerator v ≠ 0 := fun h => by
  obtain ⟨h0, h1, h2, h3⟩ := imVector_apply v
  set σ := Real.smoothTransition (1 - ‖v‖ ^ 2) with hσ
  have e0 := congrArg QuaternionAlgebra.re h
  have e1 := congrArg QuaternionAlgebra.imI h
  have e2 := congrArg QuaternionAlgebra.imJ h
  have e3 := congrArg QuaternionAlgebra.imK h
  simp [capNumerator, ← hσ, h0, h1, h2, h3] at e0 e1 e2 e3
  rcases e1 with e1 | e1
  · rw [e1] at e0
    linarith
  rcases e2 with e2 | e2
  · rw [e2] at e0
    linarith
  rcases e3 with e3 | e3
  · rw [e3] at e0
    linarith
  have hv : v = 0 := by
    ext c
    fin_cases c <;> assumption
  rw [hσ, hv, norm_zero, zero_pow two_ne_zero, sub_zero,
    Real.smoothTransition.one_of_one_le le_rfl] at e0
  linarith

/-- The cap map is smooth. -/
theorem contDiff_capMap : ContDiff ℝ ∞ capMap := by
  have hσ : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
      Real.smoothTransition (1 - ‖v‖ ^ 2) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  exact contDiff_iff_contDiffAt.2 fun v => contDiffAt_norm_inv_smul
    (((contDiff_const.sub (contDiff_const.mul hσ)).smul contDiff_const).sub
      (hσ.smul imVector.contDiff)).contDiffAt (capNumerator_ne_zero v)

/-- The values of the cap map are units. -/
theorem norm_capMap (v : EuclideanSpace ℝ (Fin 3)) : ‖capMap v‖ = 1 := by
  rw [capMap, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (capNumerator_ne_zero v))]

/-- The cap map is `1` outside the unit ball. -/
theorem capMap_of_one_le {v : EuclideanSpace ℝ (Fin 3)} (hv : 1 ≤ ‖v‖) : capMap v = 1 := by
  have h : Real.smoothTransition (1 - ‖v‖ ^ 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by nlinarith)
  simp [capMap, capNumerator, h]

/-- The cap map commutes with conjugation. -/
theorem capMap_neg (v : EuclideanSpace ℝ (Fin 3)) : capMap (-v) = star (capMap v) := by
  obtain ⟨h0, -, -, -⟩ := imVector_apply v
  have h : capNumerator (-v) = star (capNumerator v) := by
    ext <;> simp [capNumerator, h0]
  simp [capMap, h, Quaternion.star_smul]

/-- **The collapse**: a smooth homotopy of maps of the unit quaternions from the identity to the
cap map of `-(im y) / r` on the negative half sphere, which is `1` where the real part is at
least `-1 + r²`; it commutes with conjugation. -/
theorem exists_collapse {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1 / 2) :
    ∃ H : ℝ → ℍ[ℝ] → ℍ[ℝ],
      (∀ s y, ‖y‖ = 1 → ContDiffAt ℝ ∞ (fun p : ℝ × ℍ[ℝ] => H p.1 p.2) (s, y)) ∧
      (∀ s y, ‖y‖ = 1 → ‖H s y‖ = 1) ∧ (∀ y, ‖y‖ = 1 → H 0 y = y) ∧
      (∀ y, ‖y‖ = 1 → y.re < 0 → H 1 y = capMap (-(r⁻¹ • imPart y))) ∧
      (∀ y, ‖y‖ = 1 → -1 + r ^ 2 ≤ y.re → H 1 y = 1) ∧ ∀ s y, H s (star y) = star (H s y) := by
  set σ : ℝ → ℝ := fun t =>
    Real.smoothTransition (1 - (1 - t ^ 2) / r ^ 2) * Real.smoothTransition (-(2 * t)) with hσ
  set w : ℝ → ℍ[ℝ] → ℍ[ℝ] := fun s y =>
    (1 - Real.smoothTransition s) • y + Real.smoothTransition s •
      ((1 - 2 * σ y.re) • (1 : ℍ[ℝ]) + (σ y.re / r) • y.im) with hw
  refine ⟨fun s y => ‖w s y‖⁻¹ • w s y, ?_⟩
  have hre : ∀ s y, (w s y).re = (1 - Real.smoothTransition s) * y.re +
      Real.smoothTransition s * (1 - 2 * σ y.re) := fun s y => by simp [hw]
  have him : ∀ s y, (w s y).im =
      ((1 - Real.smoothTransition s) + Real.smoothTransition s * (σ y.re / r)) • y.im :=
    fun s y => by ext <;> simp [hw] <;> ring
  have hσpos : ∀ t, 0 ≤ σ t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hσzero : ∀ t, -1 + r ^ 2 ≤ t → σ t = 0 := fun t ht => by
    rcases le_or_gt 0 t with h | h
    · simp only [hσ, Real.smoothTransition.zero_of_nonpos (show -(2 * t) ≤ 0 by linarith), mul_zero]
    · have ha : (0 : ℝ) ≤ (t + 1 - r ^ 2) * (1 - t) := mul_nonneg (by linarith) (by linarith)
      have hb : (0 : ℝ) ≤ r ^ 2 * -t := mul_nonneg (sq_nonneg r) (by linarith)
      have h2 : 1 ≤ (1 - t ^ 2) / r ^ 2 := (one_le_div (by positivity)).2 (by nlinarith)
      simp only [hσ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h2), zero_mul]
  have hne : ∀ s y, ‖y‖ = 1 → w s y ≠ 0 := fun s y hy hs => by
    have hR := hre s y
    have hI := him s y
    rw [hs, Quaternion.re_zero] at hR
    rw [hs, Quaternion.im_zero, eq_comm, smul_eq_zero] at hI
    set u := Real.smoothTransition s with hu
    have hu0 : 0 ≤ u := Real.smoothTransition.nonneg s
    have hu1 : u ≤ 1 := Real.smoothTransition.le_one s
    have hσr : 0 ≤ σ y.re / r := div_nonneg (hσpos _) h0.le
    rcases hI with hI | hI
    · have hu' : 1 - u = 0 := le_antisymm (by nlinarith) (by linarith)
      have hσ' : σ y.re / r = 0 := by
        rw [show u = 1 by linarith] at hI
        linarith
      rw [div_eq_zero_iff, or_iff_left h0.ne'] at hσ'
      rw [hu', hσ'] at hR
      linarith
    · have hy2 : y.re = 1 ∨ y.re = -1 := by
        have h2 : y = (y.re : ℍ[ℝ]) := by rw [← Quaternion.re_add_im y, hI]; simp
        rw [h2, Quaternion.norm_coe, Real.norm_eq_abs, abs_eq zero_le_one] at hy
        exact hy
      rcases hy2 with hy2 | hy2
      · have hσ' : σ y.re = 0 := hσzero _ (by rw [hy2]; nlinarith)
        rw [hy2] at hR hσ'
        rw [hσ'] at hR
        linarith
      · have hσ' : σ y.re = 1 := by
          norm_num [hσ, hy2, Real.smoothTransition.one_of_one_le]
        rw [hy2] at hR hσ'
        rw [hσ'] at hR
        linarith
  have hws : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => w p.1 p.2 := by
    have hr : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => p.2.re := contDiff_quaternion_re.comp contDiff_snd
    have hi : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => p.2.im := by
      have : (fun p : ℝ × ℍ[ℝ] => p.2.im) = fun p => p.2 - p.2.re • (1 : ℍ[ℝ]) := funext fun p => by
        ext <;> simp
      rw [this]
      exact contDiff_snd.sub (hr.smul contDiff_const)
    have hS : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => σ p.2.re :=
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub ((contDiff_const.sub (hr.pow 2)).div_const _))).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.mul hr).neg)
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hu).smul contDiff_snd).add
      (hu.smul (((contDiff_const.sub (contDiff_const.mul hS)).smul contDiff_const).add
        ((hS.div_const r).smul hi)))
  refine ⟨fun s y hy => contDiffAt_norm_inv_smul hws.contDiffAt (hne s y hy), fun s y hy => ?_,
    fun y hy => ?_, fun y hy hy' => ?_, fun y hy hy' => ?_, fun s y => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne s y hy))]
  · simp [hw, Real.smoothTransition.zero, hy]
  · have hn : ‖-(r⁻¹ • imPart y)‖ ^ 2 = (1 - y.re ^ 2) / r ^ 2 := by
      rw [norm_neg, norm_smul, mul_pow, norm_imPart_sq hy, Real.norm_eq_abs, sq_abs, inv_pow,
        inv_mul_eq_div]
    have hσ' : σ y.re = Real.smoothTransition (1 - (1 - y.re ^ 2) / r ^ 2) := by
      rcases le_or_gt 1 ((1 - y.re ^ 2) / r ^ 2) with h | h
      · simp only [hσ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h), zero_mul]
      · have h2 : Real.smoothTransition (-(2 * y.re)) = 1 :=
          Real.smoothTransition.one_of_one_le (by
            rw [div_lt_one (by positivity)] at h
            nlinarith)
        simp only [hσ, h2, mul_one]
    have hnum : capNumerator (-(r⁻¹ • imPart y)) = w 1 y := by
      simp only [capNumerator, hn]
      rw [← hσ']
      simp only [hw, Real.smoothTransition.one_of_one_le le_rfl,
        sub_self, zero_smul, zero_add, one_smul, map_neg, map_smul, imVector_imPart, smul_neg,
        sub_neg_eq_add, smul_smul, div_eq_mul_inv]
    simp only [capMap, hnum]
  · simp [hw, hσzero _ hy', Real.smoothTransition.one_of_one_le le_rfl]
  · have h2 : w s (star y) = star (w s y) := by
      ext <;> simp [hw, mul_comm]
    simp only [h2, norm_star, Quaternion.star_smul]

end FarTopology.InstantonClosed
