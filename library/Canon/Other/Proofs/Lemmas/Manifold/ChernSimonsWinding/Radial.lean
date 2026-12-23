import Canon.Other.Proofs.Lemmas.Manifold.ChernSimonsWinding.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Collapsing the three-sphere outside a cap

With `η a = 1 / (1 + a)` away from `a = -1` and zero near it, multiplying a unit quaternion
`(a, b)` by the inverse of the Cayley transform of `η a • b` collapses the sphere outside a cap
around `-1` to `1`, and is homotopic to the identity. Read in the stereographic coordinates at
`-1` it is radial, and its Chern–Simons density has the integral `8 π ^ 2`.

## Main definitions

* `Canon.capCutoff`, `Canon.capCollapse`, `Canon.stereoPoint`

## Main statements

* `Canon.integral_density_capCollapse`
-/

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped Topology ContDiff

namespace Canon

/-- A smooth function equal to `(1 + a)⁻¹` for `1 + a ≥ ε` and to zero for `1 + a ≤ ε / 2`. -/
def capCutoff (ε a : ℝ) : ℝ :=
  Real.smoothTransition ((1 + a - ε / 2) / (ε / 2)) / (1 + a)

theorem contDiff_capCutoff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (capCutoff ε) := by
  refine contDiff_iff_contDiffAt.2 fun a ↦ ?_
  by_cases ha : 1 + a < ε / 2
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    refine eventually_of_mem ((isOpen_lt (f := fun x : ℝ ↦ 1 + x) (g := fun _ ↦ ε / 2)
      (by fun_prop) continuous_const).mem_nhds ha) fun x (hx : 1 + x < ε / 2) ↦ ?_
    rw [capCutoff, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_div]
  · exact (Real.smoothTransition.contDiff.contDiffAt.comp a (by fun_prop)).div (by fun_prop)
      (by intro h; linarith)

theorem capCutoff_of_le {ε a : ℝ} (hε : 0 < ε) (h : ε ≤ 1 + a) :
    capCutoff ε a = (1 + a)⁻¹ := by
  rw [capCutoff, Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ (by linarith)]; linarith), one_div]

/-- The squared length of the imaginary part. -/
def imaginarySq (q : EuclideanSpace ℝ (Fin 4)) : ℝ := q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

/-- The scalar part of `(a, b)` times the inverse Cayley transform of `x • b`, `B = |b| ^ 2`. -/
def collapseScalar (a B x : ℝ) : ℝ := (a * (1 - x ^ 2 * B) + 2 * x * B) / (1 + x ^ 2 * B)

/-- The factor of `b` in the imaginary part of the same product. -/
def collapseFactor (a B x : ℝ) : ℝ := (1 - x ^ 2 * B - 2 * a * x) / (1 + x ^ 2 * B)

/-- The family joining the identity to the collapse outside a cap around `-1`. -/
def capCollapse (ε s : ℝ) (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[collapseScalar (q 0) (imaginarySq q) (s * capCutoff ε (q 0)),
    collapseFactor (q 0) (imaginarySq q) (s * capCutoff ε (q 0)) * q 1,
    collapseFactor (q 0) (imaginarySq q) (s * capCutoff ε (q 0)) * q 2,
    collapseFactor (q 0) (imaginarySq q) (s * capCutoff ε (q 0)) * q 3]

theorem one_add_sq_mul_imaginarySq_pos (x : ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    0 < 1 + x ^ 2 * imaginarySq q := by
  unfold imaginarySq
  positivity

theorem mem_sphere_iff_sq {q : EuclideanSpace ℝ (Fin 4)} :
    q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
      q 0 ^ 2 + imaginarySq q = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp [imaginarySq, add_assoc]

theorem contDiff_capCollapse {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ capCollapse ε p.1 p.2 := by
  have hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ p.2 i := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hx : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦
      p.1 * capCutoff ε (p.2 0) := contDiff_fst.mul ((contDiff_capCutoff hε).comp (hc 0))
  have hB : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ imaginarySq p.2 :=
    (((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2)
  have hne : ∀ p : ℝ × EuclideanSpace ℝ (Fin 4),
      1 + (p.1 * capCutoff ε (p.2 0)) ^ 2 * imaginarySq p.2 ≠ 0 := fun p ↦
    (one_add_sq_mul_imaginarySq_pos _ _).ne'
  have hS : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦
      collapseScalar (p.2 0) (imaginarySq p.2) (p.1 * capCutoff ε (p.2 0)) :=
    (((hc 0).mul (contDiff_const.sub ((hx.pow 2).mul hB))).add
      ((contDiff_const.mul hx).mul hB)).div (contDiff_const.add ((hx.pow 2).mul hB)) hne
  have hF : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦
      collapseFactor (p.2 0) (imaginarySq p.2) (p.1 * capCutoff ε (p.2 0)) :=
    ((contDiff_const.sub ((hx.pow 2).mul hB)).sub ((contDiff_const.mul (hc 0)).mul hx)).div
      (contDiff_const.add ((hx.pow 2).mul hB)) hne
  refine (contDiff_piLp 2).2 fun i ↦ ?_
  fin_cases i
  exacts [hS, hF.mul (hc 1), hF.mul (hc 2), hF.mul (hc 3)]

theorem capCollapse_mem_sphere (ε s : ℝ) {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    capCollapse ε s q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_iff_sq] at hq ⊢
  have hd := one_add_sq_mul_imaginarySq_pos (s * capCutoff ε (q 0)) q
  have hd' := hd.ne'
  simp only [capCollapse, collapseScalar, collapseFactor, imaginarySq] at hq hd' ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  linear_combination
    (1 + (s * capCutoff ε (q 0)) ^ 2 * (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2)) ^ 2 * hq

theorem capCollapse_zero (ε : ℝ) (q : EuclideanSpace ℝ (Fin 4)) : capCollapse ε 0 q = q := by
  ext i
  fin_cases i <;> simp [capCollapse, collapseScalar, collapseFactor]

/-- Outside the cap the collapse is constant. -/
theorem capCollapse_one_of_le {ε : ℝ} (hε : 0 < ε) {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (h : ε ≤ 1 + q 0) :
    capCollapse ε 1 q = !₂[1, 0, 0, 0] := by
  have hB := mem_sphere_iff_sq.1 hq
  have ha : 1 + q 0 ≠ 0 := by linarith
  have hden : 1 + (1 + q 0)⁻¹ ^ 2 * imaginarySq q = 2 / (1 + q 0) := by
    field_simp
    linear_combination hB
  have e1 : collapseScalar (q 0) (imaginarySq q) (1 + q 0)⁻¹ = 1 := by
    rw [collapseScalar, hden]
    field_simp
    linear_combination (2 + q 0) * hB
  have e2 : collapseFactor (q 0) (imaginarySq q) (1 + q 0)⁻¹ = 0 := by
    rw [collapseFactor, div_eq_zero_iff]
    left
    field_simp
    linear_combination -hB
  simp [capCollapse, capCutoff_of_le hε h, e1, e2]

/-- The point of the unit sphere of stereographic coordinate `t`, projected from `1`. -/
def stereoPoint (t : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(∑ i, t i ^ 2 - 1) / (1 + ∑ i, t i ^ 2), 2 / (1 + ∑ i, t i ^ 2) * t 0,
    2 / (1 + ∑ i, t i ^ 2) * t 1, 2 / (1 + ∑ i, t i ^ 2) * t 2]

theorem stereoPoint_mem_sphere (t : Fin 3 → ℝ) :
    stereoPoint t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_iff_sq]
  have : 0 < 1 + ∑ i, t i ^ 2 := by positivity
  simp only [stereoPoint, imaginarySq, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at this ⊢
  field_simp
  ring

/-- The scalar part of the collapse in stereographic coordinates, at the squared radius `r`. -/
def radialScalar (ε r : ℝ) : ℝ :=
  collapseScalar ((r - 1) / (1 + r)) ((2 / (1 + r)) ^ 2 * r) (capCutoff ε ((r - 1) / (1 + r)))

/-- The factor of the coordinate in its imaginary part. -/
def radialFactor (ε r : ℝ) : ℝ :=
  collapseFactor ((r - 1) / (1 + r)) ((2 / (1 + r)) ^ 2 * r) (capCutoff ε ((r - 1) / (1 + r))) *
    (2 / (1 + r))

/-- The angle of the collapse at radius `r`. -/
def radialAngle (ε r : ℝ) : ℝ :=
  Real.pi - 2 * Real.arctan r -
    2 * Real.arctan (capCutoff ε ((r ^ 2 - 1) / (1 + r ^ 2)) * (2 / (1 + r ^ 2)) * r)

theorem capCollapse_stereoPoint (ε : ℝ) (t : Fin 3 → ℝ) :
    capCollapse ε 1 (stereoPoint t) =
      !₂[radialScalar ε (∑ i, t i ^ 2), radialFactor ε (∑ i, t i ^ 2) * t 0,
        radialFactor ε (∑ i, t i ^ 2) * t 1, radialFactor ε (∑ i, t i ^ 2) * t 2] := by
  have hB : imaginarySq (stereoPoint t) =
      (2 / (1 + ∑ i, t i ^ 2)) ^ 2 * ∑ i, t i ^ 2 := by
    simp [imaginarySq, stereoPoint, Fin.sum_univ_three]
    ring
  rw [capCollapse, hB]
  simp [stereoPoint, radialScalar, radialFactor, mul_assoc]

private theorem cos_two_mul_arctan (x : ℝ) :
    Real.cos (2 * Real.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
  have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  field_simp
  ring

private theorem sin_two_mul_arctan (x : ℝ) :
    Real.sin (2 * Real.arctan x) = 2 * x / (1 + x ^ 2) := by
  have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  field_simp
  rw [Real.sq_sqrt h.le]

theorem cos_radialAngle (ε r : ℝ) : Real.cos (radialAngle ε r) = radialScalar ε (r ^ 2) := by
  set x := capCutoff ε ((r ^ 2 - 1) / (1 + r ^ 2))
  have h1 : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + (x * (2 / (1 + r ^ 2)) * r) ^ 2 := by positivity
  rw [radialAngle, sub_sub, Real.cos_pi_sub, Real.cos_add, cos_two_mul_arctan, cos_two_mul_arctan,
    sin_two_mul_arctan, sin_two_mul_arctan, radialScalar, collapseScalar,
    show x ^ 2 * ((2 / (1 + r ^ 2)) ^ 2 * r ^ 2) = (x * (2 / (1 + r ^ 2)) * r) ^ 2 by ring]
  field_simp
  ring

theorem sin_radialAngle (ε r : ℝ) : Real.sin (radialAngle ε r) = r * radialFactor ε (r ^ 2) := by
  set x := capCutoff ε ((r ^ 2 - 1) / (1 + r ^ 2))
  have h1 : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + (x * (2 / (1 + r ^ 2)) * r) ^ 2 := by positivity
  rw [radialAngle, sub_sub, Real.sin_pi_sub, Real.sin_add, cos_two_mul_arctan, cos_two_mul_arctan,
    sin_two_mul_arctan, sin_two_mul_arctan, radialFactor, collapseFactor,
    show x ^ 2 * ((2 / (1 + r ^ 2)) ^ 2 * r ^ 2) = (x * (2 / (1 + r ^ 2)) * r) ^ 2 by ring]
  field_simp
  ring

theorem contDiffAt_radial {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r) :
    ContDiffAt ℝ ∞ (radialScalar ε) r ∧ ContDiffAt ℝ ∞ (radialFactor ε) r := by
  have h0 : 1 + r ≠ 0 := by positivity
  have ha : ContDiffAt ℝ ∞ (fun r : ℝ ↦ (r - 1) / (1 + r)) r := by fun_prop (disch := exact h0)
  have hx := (contDiff_capCutoff hε).contDiffAt.comp r ha
  have hb : ContDiffAt ℝ ∞ (fun r : ℝ ↦ 2 / (1 + r)) r := by fun_prop (disch := exact h0)
  have hB := (hb.pow 2).mul (contDiffAt_id (n := (∞ : WithTop ℕ∞)))
  have hden : 1 + capCutoff ε ((r - 1) / (1 + r)) ^ 2 * ((2 / (1 + r)) ^ 2 * r) ≠ 0 := by
    positivity
  exact ⟨((ha.mul (contDiffAt_const.sub ((hx.pow 2).mul hB))).add
      ((contDiffAt_const.mul hx).mul hB)).div (contDiffAt_const.add ((hx.pow 2).mul hB)) hden,
    (((contDiffAt_const.sub ((hx.pow 2).mul hB)).sub ((contDiffAt_const.mul ha).mul hx)).div
      (contDiffAt_const.add ((hx.pow 2).mul hB)) hden).mul hb⟩

theorem contDiff_radialAngle {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (radialAngle ε) := by
  have h : ∀ r : ℝ, 1 + r ^ 2 ≠ 0 := fun r ↦ by positivity
  have hb : ContDiff ℝ ∞ fun r : ℝ ↦ 2 / (1 + r ^ 2) := contDiff_const.div (by fun_prop) h
  have ha : ContDiff ℝ ∞ fun r : ℝ ↦ (r ^ 2 - 1) / (1 + r ^ 2) :=
    ContDiff.div (by fun_prop) (by fun_prop) h
  exact (contDiff_const.sub (contDiff_const.mul Real.contDiff_arctan)).sub (contDiff_const.mul
    (Real.contDiff_arctan.comp ((((contDiff_capCutoff hε).comp ha).mul hb).mul contDiff_id)))

/-- The density in stereographic coordinates. -/
theorem density_capCollapse_stereoPoint {ε : ℝ} (hε : 0 < ε) (t : Fin 3 → ℝ) :
    chernSimonsDensity (pureGauge fun z ↦ suTwoOfVector (capCollapse ε 1 (stereoPoint z))) t =
      -4 * (radialFactor ε (∑ i, t i ^ 2) ^ 2 *
        (radialScalar ε (∑ i, t i ^ 2) * radialFactor ε (∑ i, t i ^ 2) +
          2 * (radialScalar ε (∑ i, t i ^ 2) * deriv (radialFactor ε) (∑ i, t i ^ 2) -
            deriv (radialScalar ε) (∑ i, t i ^ 2) * radialFactor ε (∑ i, t i ^ 2)) *
            ∑ i, t i ^ 2)) := by
  set r := ∑ i, t i ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  obtain ⟨hA, hβ⟩ := contDiffAt_radial hε hr0
  set q := fun z ↦ capCollapse ε 1 (stereoPoint z)
  have hq : q = fun z ↦ !₂[radialScalar ε (∑ i, z i ^ 2), radialFactor ε (∑ i, z i ^ 2) * z 0,
      radialFactor ε (∑ i, z i ^ 2) * z 1, radialFactor ε (∑ i, z i ^ 2) * z 2] :=
    funext fun z ↦ capCollapse_stereoPoint ε z
  have hsq : ContDiffAt ℝ 2 (fun z : Fin 3 → ℝ ↦ ∑ i, z i ^ 2) t := by fun_prop
  have hA2 : ContDiffAt ℝ 2 (fun z : Fin 3 → ℝ ↦ radialScalar ε (∑ i, z i ^ 2)) t :=
    (hA.of_le (WithTop.coe_le_coe.2 le_top)).comp (f := fun z : Fin 3 → ℝ ↦ ∑ i, z i ^ 2) t hsq
  have hβ2 : ContDiffAt ℝ 2 (fun z : Fin 3 → ℝ ↦ radialFactor ε (∑ i, z i ^ 2)) t :=
    (hβ.of_le (WithTop.coe_le_coe.2 le_top)).comp (f := fun z : Fin 3 → ℝ ↦ ∑ i, z i ^ 2) t hsq
  have hq2 : ContDiffAt ℝ 2 q t := by
    rw [hq]
    refine (contDiffAt_piLp 2).2 fun i ↦ ?_
    fin_cases i
    exacts [hA2, hβ2.mul (contDiffAt_apply ..), hβ2.mul (contDiffAt_apply ..),
      hβ2.mul (contDiffAt_apply ..)]
  rw [chernSimonsDensity_suTwoOfVector hq2
    (Eventually.of_forall fun z ↦ capCollapse_mem_sphere ε 1 (stereoPoint_mem_sphere z))]
  have hd0 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ ∑ i, z i ^ 2)
      (∑ i, (2 * t i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) t := by
    refine (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((hasFDerivAt_apply i t).pow 2)).congr_fderiv ?_
    simp
  have hdA := (hA.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt
    (f := fun z : Fin 3 → ℝ ↦ ∑ i, z i ^ 2) t hd0
  have hdβ := (hβ.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt
    (f := fun z : Fin 3 → ℝ ↦ ∑ i, z i ^ 2) t hd0
  have hcomp : ∀ k i, fderiv ℝ q t (coordinateVector k) i =
      fderiv ℝ (fun z ↦ q z i) t (coordinateVector k) := fun k i ↦ by
    exact (congrArg (fun L ↦ L (coordinateVector k))
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp t
        (hq2.differentiableAt (by simp)).hasFDerivAt).fderiv) :).symm
  have hcol : ∀ k, fderiv ℝ q t (coordinateVector k) =
      !₂[2 * deriv (radialScalar ε) r * t k,
        2 * deriv (radialFactor ε) r * t k * t 0 +
          radialFactor ε r * Pi.single (M := fun _ : Fin 3 ↦ ℝ) k 1 0,
        2 * deriv (radialFactor ε) r * t k * t 1 +
          radialFactor ε r * Pi.single (M := fun _ : Fin 3 ↦ ℝ) k 1 1,
        2 * deriv (radialFactor ε) r * t k * t 2 +
          radialFactor ε r * Pi.single (M := fun _ : Fin 3 ↦ ℝ) k 1 2] := fun k ↦ by
    ext i
    rw [hcomp, hq]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    · refine (congrArg (fun L ↦ L (coordinateVector k)) hdA.fderiv).trans ?_
      simp [Pi.single_apply]
      ring
    all_goals
      refine (congrArg (fun L ↦ L (coordinateVector k))
        ((hdβ.mul (hasFDerivAt_apply _ t)).fderiv)).trans ?_
      simp [Pi.single_apply, ← hr]
      ring
  rw [show (fun k ↦ quaternionVector (q t) (fderiv ℝ q t (coordinateVector k))) =
    fun k ↦ quaternionVector (q t) _ from funext fun k ↦ by rw [hcol k], hq]
  simp only [← hr]
  rw [det_quaternionVector_radial (radialScalar ε r) (radialFactor ε r)
    (2 * deriv (radialScalar ε) r) (2 * deriv (radialFactor ε) r) t ?_]
  · rw [← hr]; ring
  · have h := mem_sphere_iff_sq.1
      (capCollapse_mem_sphere ε 1 (stereoPoint_mem_sphere t))
    simp [capCollapse_stereoPoint, imaginarySq, Fin.sum_univ_three, hr] at h ⊢
    linear_combination h

/-- The derivative of the angle. -/
theorem hasDerivAt_radialAngle {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (radialAngle ε)
      (radialScalar ε (r ^ 2) * radialFactor ε (r ^ 2) +
        2 * (radialScalar ε (r ^ 2) * deriv (radialFactor ε) (r ^ 2) -
          deriv (radialScalar ε) (r ^ 2) * radialFactor ε (r ^ 2)) * r ^ 2) r := by
  obtain ⟨hA, hβ⟩ := contDiffAt_radial hε (sq_nonneg r)
  have hf := ((contDiff_radialAngle hε).differentiable (by simp) r).hasDerivAt
  set f' := deriv (radialAngle ε) r
  have hc := hf.cos.unique (((hA.differentiableAt (by simp)).hasDerivAt.comp
    (h := fun x : ℝ ↦ x ^ 2) r (hasDerivAt_pow 2 r)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ cos_radialAngle ε x))
  have hs := hf.sin.unique (((hasDerivAt_id r).mul ((hβ.differentiableAt
    (by simp)).hasDerivAt.comp (h := fun x : ℝ ↦ x ^ 2) r
      (hasDerivAt_pow 2 r))).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ sin_radialAngle ε x))
  simp [sin_radialAngle, cos_radialAngle] at hc hs
  have h1 := Real.sin_sq_add_cos_sq (radialAngle ε r)
  rw [sin_radialAngle, cos_radialAngle] at h1
  have key : f' = radialScalar ε (r ^ 2) * radialFactor ε (r ^ 2) +
      2 * (radialScalar ε (r ^ 2) * deriv (radialFactor ε) (r ^ 2) -
        deriv (radialScalar ε) (r ^ 2) * radialFactor ε (r ^ 2)) * r ^ 2 := by
    linear_combination -f' * h1 - r * radialFactor ε (r ^ 2) * hc +
      radialScalar ε (r ^ 2) * hs
  exact key ▸ hf

/-- Outside the cap the angle is zero. -/
theorem radialAngle_eq_zero {ε r : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 < r) (h : ε ≤ r ^ 2) :
    radialAngle ε r = 0 := by
  have h1 : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have e : 1 + (r ^ 2 - 1) / (1 + r ^ 2) = 2 * r ^ 2 / (1 + r ^ 2) := by field_simp; ring
  have hle : ε ≤ 1 + (r ^ 2 - 1) / (1 + r ^ 2) := by
    rw [e, le_div_iff₀ h1]
    nlinarith
  rw [radialAngle, capCutoff_of_le hε hle, e,
    show (2 * r ^ 2 / (1 + r ^ 2))⁻¹ * (2 / (1 + r ^ 2)) * r = r⁻¹ by field_simp,
    Real.arctan_inv_of_pos hr]
  ring

/-- Outside the cap the density is zero. -/
theorem density_capCollapse_eq_zero {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {t : Fin 3 → ℝ}
    (h : ε < ∑ i, t i ^ 2) :
    chernSimonsDensity (pureGauge fun z ↦ suTwoOfVector (capCollapse ε 1 (stereoPoint z))) t =
      0 := by
  rw [density_capCollapse_stereoPoint hε]
  set r := Real.sqrt (∑ i, t i ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 (hε.trans h)
  have hr2 : r ^ 2 = ∑ i, t i ^ 2 := Real.sq_sqrt (hε.le.trans h.le)
  have hs := sin_radialAngle ε r
  rw [radialAngle_eq_zero hε hε1 hr (hr2 ▸ h.le), Real.sin_zero, eq_comm, mul_eq_zero,
    or_iff_right hr.ne'] at hs
  simp [← hr2, hs]

/-- **The integral of the density of the collapse** is `8 π ^ 2`. -/
theorem integral_density_capCollapse {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ t : Fin 3 → ℝ,
      chernSimonsDensity (pureGauge fun z ↦ suTwoOfVector (capCollapse ε 1 (stereoPoint z))) t =
        8 * Real.pi ^ 2 := by
  set F : ℝ → ℝ := fun r ↦ radialFactor ε (r ^ 2) ^ 2 *
    (radialScalar ε (r ^ 2) * radialFactor ε (r ^ 2) +
      2 * (radialScalar ε (r ^ 2) * deriv (radialFactor ε) (r ^ 2) -
        deriv (radialScalar ε) (r ^ 2) * radialFactor ε (r ^ 2)) * r ^ 2) with hF
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
    (g := fun t ↦ chernSimonsDensity
      (pureGauge fun z ↦ suTwoOfVector (capCollapse ε 1 (stereoPoint z))) t)]
  have hdens : ∀ x : EuclideanSpace ℝ (Fin 3),
      chernSimonsDensity (pureGauge fun z ↦ suTwoOfVector (capCollapse ε 1 (stereoPoint z)))
        ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm x) = -4 * F ‖x‖ := fun x ↦ by
    rw [density_capCollapse_stereoPoint hε, hF]
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rfl
  simp only [hdens]
  rw [integral_const_mul, integral_fun_norm_addHaar volume F, finrank_euclideanSpace_fin]
  simp only [Nat.add_one_sub_one, smul_eq_mul, nsmul_eq_mul]
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)]
  set G : ℝ → ℝ := fun r ↦ radialAngle ε r / 2 -
    Real.sin (radialAngle ε r) * Real.cos (radialAngle ε r) / 2
  have hG : ∀ r, HasDerivAt G (r ^ 2 * F r) r := fun r ↦ by
    have hf := hasDerivAt_radialAngle hε r
    refine ((hf.div_const 2).sub ((hf.sin.mul hf.cos).div_const 2)).congr_deriv ?_
    simp only [hF, sin_radialAngle, cos_radialAngle]
    have h1 := Real.sin_sq_add_cos_sq (radialAngle ε r)
    rw [sin_radialAngle, cos_radialAngle] at h1
    linear_combination
      (-(radialScalar ε (r ^ 2) * radialFactor ε (r ^ 2) +
        2 * (radialScalar ε (r ^ 2) * deriv (radialFactor ε) (r ^ 2) -
          deriv (radialScalar ε) (r ^ 2) * radialFactor ε (r ^ 2)) * r ^ 2) / 2) * h1
  have hzero : ∀ r ∈ Ioi (0 : ℝ), r ∉ Ioc (0 : ℝ) 1 → r ^ 2 * F r = 0 := fun r hr hr1 ↦ by
    have h1 : 1 < r := not_le.1 fun h ↦ hr1 ⟨hr, h⟩
    have hs := sin_radialAngle ε r
    rw [radialAngle_eq_zero hε hε1 hr (hε1.trans (by nlinarith)), Real.sin_zero, eq_comm,
      mul_eq_zero, or_iff_right (ne_of_gt hr)] at hs
    simp [hF, hs]
  have hint : ∫ r in Ioi (0 : ℝ), r ^ 2 * F r = -(Real.pi / 2) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun r (hr : r ∈ Ioc (0 : ℝ) 1) ↦ hr.1) fun r hr ↦ hzero r hr.1 hr.2,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hG r) ?_]
    · simp only [G, radialAngle_eq_zero hε hε1 one_pos (by simpa using hε1), Real.sin_zero]
      simp [radialAngle]
    · refine ContinuousOn.intervalIntegrable fun r _ ↦ ContinuousAt.continuousWithinAt ?_
      obtain ⟨hA, hβ⟩ := contDiffAt_radial hε (sq_nonneg r)
      have hd : ∀ {u : ℝ → ℝ}, ContDiffAt ℝ ∞ u (r ^ 2) →
          ContinuousAt (fun x ↦ deriv u (x ^ 2)) r := fun {u} hu ↦ by
        have h := ((hu.fderiv_right (m := 0) (by simp)).clm_apply
          (contDiffAt_const (c := (1 : ℝ)))).continuousAt
        simp only [fderiv_apply_one_eq_deriv] at h
        exact ContinuousAt.comp (g := deriv u) (f := fun x : ℝ ↦ x ^ 2) h (by fun_prop)
      have hA' : ContinuousAt (fun x ↦ radialScalar ε (x ^ 2)) r :=
        ContinuousAt.comp (g := radialScalar ε) hA.continuousAt (by fun_prop)
      have hβ' : ContinuousAt (fun x ↦ radialFactor ε (x ^ 2)) r :=
        ContinuousAt.comp (g := radialFactor ε) hβ.continuousAt (by fun_prop)
      have := hd hA
      have := hd hβ
      simp only [hF]
      fun_prop
  rw [hint]
  push_cast
  ring

end Canon

end
