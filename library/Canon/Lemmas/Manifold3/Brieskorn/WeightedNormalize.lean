/-
The projection of a weighted homogeneous cone to the unit sphere.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The weighted projection to the unit sphere of `ℂ³`

For positive weights `W i` a complex number `L` scales the coordinates by `exp (W i L)`.  Every
nonzero vector has exactly one real scaling of norm `1`, and it depends smoothly on the vector.

## Main definitions

* `Manifold3.weightScale W L z`, `Manifold3.weightMul W z`: the scaling and its generator.
* `Manifold3.weightLog W z`, `Manifold3.weightNormalize W z`: the logarithm of the scale that
  brings `z` to the unit sphere, and the vector there.
-/

open Function Complex Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3

/-- The coordinate `i` scaled by `exp (W i L)`, as a linear map. -/
def weightScale (W : Fin 3 → ℕ) (L : ℂ) : (EuclideanSpace ℂ (Fin 3)) →L[ℂ]
    (EuclideanSpace ℂ (Fin 3)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun i => cexp (W i * L) * z i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm] }

/-- The generator of the scaling: the coordinate `i` times `W i`. -/
def weightMul (W : Fin 3 → ℕ) (z : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i => (W i : ℂ) * z i

variable {W : Fin 3 → ℕ}

/-- The weighted scaling multiplies the `i`-th coordinate by `exp (Wᵢ L)`. -/
@[simp] theorem weightScale_apply (L : ℂ) (z : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    weightScale W L z i = cexp (W i * L) * z i := rfl

/-- The weighted multiplication multiplies the `i`-th coordinate by `Wᵢ`. -/
@[simp] theorem weightMul_apply (z : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    weightMul W z i = (W i : ℂ) * z i := rfl

/-- Scalings compose by adding the logarithms. -/
theorem weightScale_weightScale (L L' : ℂ) (z : EuclideanSpace ℂ (Fin 3)) :
    weightScale W L (weightScale W L' z) = weightScale W (L + L') z := by
  ext i
  simp [mul_add, Complex.exp_add, mul_assoc]

/-- The scaling by `0` is the identity. -/
theorem weightScale_zero (z : EuclideanSpace ℂ (Fin 3)) : weightScale W 0 z = z := by
  ext i
  simp

/-- Scalings are injective. -/
theorem weightScale_injective (L : ℂ) : Injective (weightScale W L) := fun x y h => by
  simpa [weightScale_weightScale, weightScale_zero] using congrArg (weightScale W (-L)) h

/-- The squared norm of a vector scaled by a real logarithm. -/
theorem norm_sq_weightScale (ρ : ℝ) (z : EuclideanSpace ℂ (Fin 3)) :
    ‖weightScale W (ρ : ℂ) z‖ ^ 2 = ∑ i, Real.exp (2 * W i * ρ) * ‖z i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weightScale_apply, norm_mul, Complex.norm_exp, mul_pow, ← Real.exp_nat_mul]
  congr 2
  simp
  ring

/-- The squared norm of the scaled vector, in both arguments. -/
def weightNormSq (W : Fin 3 → ℕ) (u : (EuclideanSpace ℂ (Fin 3)) × ℝ) : ℝ :=
  ∑ i, Real.exp (2 * W i * u.2) * ‖u.1 i‖ ^ 2

/-- The squared norm along the weighted flow is smooth in the point and the time. -/
theorem contDiff_weightNormSq : ContDiff ℝ ∞ (weightNormSq W) := by
  refine ContDiff.sum fun i _ => ContDiff.mul (by fun_prop) ?_
  exact (contDiff_norm_sq ℝ).comp
    (((PiLp.proj 2 (fun _ : Fin 3 => ℂ) i : (EuclideanSpace ℂ (Fin 3)) →L[ℂ] ℂ).restrictScalars
    ℝ).contDiff.comp
      contDiff_fst)

/-- The time derivative of the squared norm along the weighted flow. -/
theorem hasDerivAt_weightNormSq (z : EuclideanSpace ℂ (Fin 3)) (ρ : ℝ) :
    HasDerivAt (fun r => weightNormSq W (z, r))
      (∑ i, 2 * W i * Real.exp (2 * W i * ρ) * ‖z i‖ ^ 2) ρ := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := ((hasDerivAt_id ρ).const_mul (2 * W i : ℝ)).exp.mul_const (‖z i‖ ^ 2)
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

variable (hW : ∀ i, 0 < W i)

include hW in
/-- That derivative is positive at a nonzero point. -/
theorem deriv_weightNormSq_pos {z : EuclideanSpace ℂ (Fin 3)} (hz : z ≠ 0) (ρ : ℝ) :
    0 < ∑ i, 2 * W i * Real.exp (2 * W i * ρ) * ‖z i‖ ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (PiLp.ext fun i => by simpa using h i)
  have : (0 : ℝ) < W i := Nat.cast_pos.2 (hW i)
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, by positivity⟩

include hW in
/-- Along the weighted flow of a nonzero point the squared norm increases strictly. -/
theorem strictMono_weightNormSq {z : EuclideanSpace ℂ (Fin 3)} (hz : z ≠ 0) :
    StrictMono fun ρ => weightNormSq W (z, ρ) :=
  strictMono_of_deriv_pos fun ρ => by
    rw [(hasDerivAt_weightNormSq z ρ).deriv]
    exact deriv_weightNormSq_pos hW hz ρ

include hW in
/-- Some real scaling of a nonzero vector has norm one. -/
theorem exists_weightNormSq_eq_one {z : EuclideanSpace ℂ (Fin 3)} (hz : z ≠ 0) :
    ∃ ρ, weightNormSq W (z, ρ) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (PiLp.ext fun i => by simpa using h i)
  have hW1 : ∀ j, (1 : ℝ) ≤ W j := fun j => Nat.one_le_cast.2 (hW j)
  set a := min 0 (-Real.log ‖z‖)
  set b := max 0 (-Real.log ‖z i‖)
  have hlo : weightNormSq W (z, a) ≤ 1 := by
    calc weightNormSq W (z, a) ≤ ∑ j, Real.exp (2 * a) * ‖z j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
          have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hW1 j))
            (min_le_left (0 : ℝ) (-Real.log ‖z‖))
          change 2 * (W j : ℝ) * a ≤ 2 * a
          linarith
      _ = (Real.exp a * ‖z‖) ^ 2 := by
          rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, two_mul, Real.exp_add]
          ring
      _ ≤ 1 := by
          refine pow_le_one₀ (by positivity) ?_
          calc Real.exp a * ‖z‖ ≤ Real.exp (-Real.log ‖z‖) * ‖z‖ := by
                gcongr
                exact min_le_right _ _
            _ = 1 := by rw [Real.exp_neg, Real.exp_log (norm_pos_iff.2 hz),
                inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  have hhi : 1 ≤ weightNormSq W (z, b) := by
    calc (1 : ℝ) ≤ (Real.exp b * ‖z i‖) ^ 2 := by
          refine one_le_pow₀ ?_
          calc (1 : ℝ) = Real.exp (-Real.log ‖z i‖) * ‖z i‖ := by
                rw [Real.exp_neg, Real.exp_log (norm_pos_iff.2 hi),
                  inv_mul_cancel₀ (norm_ne_zero_iff.2 hi)]
            _ ≤ Real.exp b * ‖z i‖ := by
                gcongr
                exact le_max_right _ _
      _ = Real.exp (2 * b) * ‖z i‖ ^ 2 := by
          rw [two_mul, Real.exp_add]
          ring
      _ ≤ Real.exp (2 * W i * b) * ‖z i‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
          have := mul_nonneg (sub_nonneg.2 (hW1 i)) (le_max_left (0 : ℝ) (-Real.log ‖z i‖))
          linarith
      _ ≤ weightNormSq W (z, b) :=
          Finset.single_le_sum (f := fun j => Real.exp (2 * W j * b) * ‖z j‖ ^ 2)
            (fun j _ => by positivity) (Finset.mem_univ i)
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  obtain ⟨ρ, -, hρ⟩ := intermediate_value_Icc hab
    ((contDiff_weightNormSq (W := W)).continuous.comp (Continuous.prodMk_right z)).continuousOn
    ⟨hlo, hhi⟩
  exact ⟨ρ, hρ⟩

/-- The real logarithm of the scale that brings `z` to the unit sphere; `0` if there is none. -/
def weightLog (W : Fin 3 → ℕ) (z : EuclideanSpace ℂ (Fin 3)) : ℝ :=
  invFun (fun ρ => weightNormSq W (z, ρ)) 1

/-- The real scaling of `z` on the unit sphere. -/
def weightNormalize (W : Fin 3 → ℕ) (z : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  weightScale W (weightLog W z : ℂ) z

include hW in
/-- The flow of a nonzero point for time `weightLog` ends on the unit sphere. -/
theorem weightNormSq_weightLog {z : EuclideanSpace ℂ (Fin 3)} (hz : z ≠ 0) :
    weightNormSq W (z, weightLog W z) = 1 :=
  invFun_eq (exists_weightNormSq_eq_one hW hz)

include hW in
/-- Only the time `weightLog` takes a nonzero point to the unit sphere. -/
theorem weightLog_eq {z : EuclideanSpace ℂ (Fin 3)} (hz : z ≠ 0) {ρ : ℝ}
    (h : weightNormSq W (z, ρ) = 1) :
    weightLog W z = ρ :=
  (strictMono_weightNormSq hW hz).injective ((weightNormSq_weightLog hW hz).trans h.symm)

include hW in
/-- The normalized vector has norm one. -/
theorem norm_weightNormalize {z : EuclideanSpace ℂ (Fin 3)} (hz : z ≠ 0) :
    ‖weightNormalize W z‖ = 1 := by
  have h := (norm_sq_weightScale (weightLog W z) z).trans (weightNormSq_weightLog hW hz)
  rw [← Real.sqrt_sq (norm_nonneg (weightNormalize W z)), weightNormalize, h, Real.sqrt_one]

include hW in
/-- A vector of norm one is its own normalization. -/
theorem weightNormalize_of_norm_eq_one {z : EuclideanSpace ℂ (Fin 3)} (hz : ‖z‖ = 1) :
    weightNormalize W z = z := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  rw [weightNormalize, weightLog_eq hW h0 (ρ := 0), ofReal_zero, weightScale_zero]
  rw [weightNormSq, ← norm_sq_weightScale, ofReal_zero, weightScale_zero, hz, one_pow]

include hW in
/-- Real scalings do not move the normalization. -/
theorem weightNormalize_weightScale (r : ℝ) {z : EuclideanSpace ℂ (Fin 3)} (hz : z ≠ 0) :
    weightNormalize W (weightScale W (r : ℂ) z) = weightNormalize W z := by
  have h : weightLog W (weightScale W (r : ℂ) z) = weightLog W z - r := by
    refine weightLog_eq hW ((weightScale_injective _).ne_iff' (map_zero _) |>.2 hz) ?_
    rw [weightNormSq, ← norm_sq_weightScale, weightScale_weightScale, ← ofReal_add,
      sub_add_cancel, norm_sq_weightScale]
    exact weightNormSq_weightLog hW hz
  rw [weightNormalize, h, weightScale_weightScale, ← ofReal_add, sub_add_cancel, weightNormalize]

/-- Two vectors with one normalization differ by a real scaling. -/
theorem exists_eq_weightScale {z z' : EuclideanSpace ℂ (Fin 3)}
    (h : weightNormalize W z = weightNormalize W z') :
    ∃ r : ℝ, z' = weightScale W (r : ℂ) z := by
  refine ⟨weightLog W z - weightLog W z', weightScale_injective (W := W) (weightLog W z' : ℂ) ?_⟩
  rw [weightScale_weightScale, ← ofReal_add, add_sub_cancel]
  exact h.symm

include hW in
/-- The logarithm of the scale is smooth off the origin. -/
theorem contDiffAt_weightLog {z : EuclideanSpace ℂ (Fin 3)} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (weightLog W) z := by
  set u : (EuclideanSpace ℂ (Fin 3)) × ℝ := (z, weightLog W z)
  have cdf : ContDiffAt ℝ ∞ (weightNormSq W) u := (contDiff_weightNormSq (W := W)).contDiffAt
  have if₂ : (fderiv ℝ (weightNormSq W) u ∘L .inr ℝ (EuclideanSpace ℂ (Fin 3)) ℝ).IsInvertible := by
    set d := ∑ i, 2 * W i * Real.exp (2 * W i * u.2) * ‖u.1 i‖ ^ 2
    have hd : d ≠ 0 := (deriv_weightNormSq_pos hW hz _).ne'
    have h1 : HasFDerivAt (fun r => weightNormSq W (z, r))
        (fderiv ℝ (weightNormSq W) u ∘L .inr ℝ (EuclideanSpace ℂ (Fin 3)) ℝ) u.2 :=
      (cdf.differentiableAt (by simp)).hasFDerivAt.comp u.2
        (hasFDerivAt_prodMk_right z u.2)
    have h2 := h1.hasDerivAt.unique (hasDerivAt_weightNormSq z u.2)
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 d hd), ?_⟩
    ext
    exact (mul_one d).trans h2.symm
  refine (cdf.contDiffAt_implicitFunction (by simp) if₂).congr_of_eventuallyEq ?_
  filter_upwards [cdf.eventually_apply_implicitFunction (by simp) if₂,
    isOpen_ne.mem_nhds hz] with x hx hx0
  exact weightLog_eq hW hx0 (hx.trans (weightNormSq_weightLog hW hz))

/-- Scaling along a real logarithm is smooth in both arguments. -/
theorem contDiff_weightScale : ContDiff ℝ ∞
    fun u : (EuclideanSpace ℂ (Fin 3)) × ℝ => weightScale W (u.2 : ℂ) u.1 := by
  rw [contDiff_piLp]
  intro i
  simp only [weightScale_apply]
  exact ContDiff.mul (contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd)).cexp
    (((PiLp.proj 2 (fun _ : Fin 3 => ℂ) i : (EuclideanSpace ℂ (Fin 3)) →L[ℂ] ℂ).restrictScalars
    ℝ).contDiff.comp
      contDiff_fst)

include hW in
/-- The normalization is smooth off the origin. -/
theorem contDiffAt_weightNormalize {z : EuclideanSpace ℂ (Fin 3)} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (weightNormalize W) z :=
  (contDiff_weightScale (W := W)).contDiffAt.comp z
    (contDiffAt_id.prodMk (contDiffAt_weightLog hW hz))

include hW in
/-- The differential of a normalized map. -/
theorem exists_hasFDerivAt_weightNormalize_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Z : E → EuclideanSpace ℂ (Fin 3)} {x : E}
    {D : E →L[ℝ] (EuclideanSpace ℂ (Fin 3))} (hD : HasFDerivAt Z D x)
    (hz : Z x ≠ 0) :
    ∃ (r : E →L[ℝ] ℝ) (D' : E →L[ℝ] (EuclideanSpace ℂ (Fin 3))), HasFDerivAt (weightNormalize W ∘ Z)
        D' x ∧
      ∀ v, D' v = weightScale W (weightLog W (Z x) : ℂ) (D v + r v • weightMul W (Z x)) := by
  have hr := (((contDiffAt_weightLog hW hz).differentiableAt (by simp)).hasFDerivAt.comp x hD)
  set r := (fderiv ℝ (weightLog W) (Z x)).comp D
  have hg : DifferentiableAt ℝ (weightNormalize W ∘ Z) x :=
    ((contDiffAt_weightNormalize hW hz).differentiableAt (by simp)).comp x hD.differentiableAt
  refine ⟨r, _, hg.hasFDerivAt, fun v => PiLp.ext fun i => ?_⟩
  have hc : HasFDerivAt (fun y => weightNormalize W (Z y) i)
      ((PiLp.proj 2 (fun _ : Fin 3 => ℂ) i : (EuclideanSpace ℂ (Fin 3)) →L[ℂ] ℂ).restrictScalars ℝ
          ∘L
        fderiv ℝ (weightNormalize W ∘ Z) x) x :=
    (((PiLp.proj 2 (fun _ : Fin 3 => ℂ) i : (EuclideanSpace ℂ (Fin 3)) →L[ℂ] ℂ).restrictScalars
    ℝ).hasFDerivAt).comp x
      hg.hasFDerivAt
  have hi : HasFDerivAt (fun y => Z y i)
      ((PiLp.proj 2 (fun _ : Fin 3 => ℂ) i : (EuclideanSpace ℂ (Fin 3)) →L[ℂ] ℂ).restrictScalars ℝ
          ∘L D) x :=
    (((PiLp.proj 2 (fun _ : Fin 3 => ℂ) i : (EuclideanSpace ℂ (Fin 3)) →L[ℂ] ℂ).restrictScalars
    ℝ).hasFDerivAt).comp x hD
  have he := (((ofRealCLM.hasFDerivAt.comp x hr).const_mul (W i : ℂ)).cexp).mul hi
  have := congrArg (fun T : E →L[ℝ] ℂ => T v) (hc.unique he)
  refine this.trans ?_
  simp [mul_comm, mul_left_comm]
  ring

end Manifold3
