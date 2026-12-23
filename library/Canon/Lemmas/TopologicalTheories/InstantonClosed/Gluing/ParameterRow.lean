/-
One parameter as one more component of paths on the cylinder.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Fredholm
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# A parameter as a component

A number is a bounded solution of `u' + c tanh t u = 0` on the line, for `c > 0`: the solutions are
the multiples of `(cosh t) ^ (-c)`, and with a bounded right hand side there is one which vanishes
at `0`, bounded by a multiple of it.  So a parameter of an equation on the cylinder is one more
component of its paths, with this row.

* `FarTopology.InstantonClosed.exists_tanhRow`: the solutions of the row.
* `FarTopology.InstantonClosed.isWeakPath_withRow_iff`: the equation with the row.
* `FarTopology.InstantonClosed.rowPath_rowParts`: paths which solve the row are their parameter and
  their first component.
-/

open Set Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

/-- The logarithm of the hyperbolic cosine has the hyperbolic tangent as derivative. -/
theorem hasDerivAt_log_cosh (t : ℝ) : HasDerivAt (fun s => log (cosh s)) (tanh t) t := by
  rw [tanh_eq_sinh_div_cosh]
  exact (Real.hasDerivAt_cosh t).log (cosh_pos t).ne'

/-- The logarithm of the hyperbolic cosine is the absolute value up to `log 2`. -/
theorem log_cosh_mem_Icc (t : ℝ) : log (cosh t) ∈ Icc (|t| - log 2) |t| := by
  have h1 : cosh t = cosh |t| := (cosh_abs t).symm
  have hle : cosh t ≤ exp |t| := by
    rw [h1, cosh_eq]
    linarith [exp_le_exp.2 (neg_le_self (abs_nonneg t))]
  have hge : exp |t| / 2 ≤ cosh t := by
    rw [h1, cosh_eq]
    linarith [exp_pos (-|t|)]
  constructor
  · have h := log_le_log (by positivity) hge
    rwa [log_div (exp_pos _).ne' two_ne_zero, log_exp] at h
  · have h := log_le_log (cosh_pos t) hle
    rwa [log_exp] at h

/-- The solution `(cosh t) ^ (-c)` of the row without right hand side. -/
def rowKernel (c t : ℝ) : ℝ := exp (-(c * log (cosh t)))

/-- The solution of the row is one at `0`. -/
theorem rowKernel_zero (c : ℝ) : rowKernel c 0 = 1 := by simp [rowKernel]

/-- The solution of the row solves it. -/
theorem hasDerivAt_rowKernel (c t : ℝ) :
    HasDerivAt (rowKernel c) (-(c * tanh t) * rowKernel c t) t :=
  ((hasDerivAt_log_cosh t).const_mul c).neg.exp.congr_deriv
    (by simp only [rowKernel, Pi.neg_apply]; ring)

/-- The solution of the row is at most one. -/
theorem rowKernel_le_one {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : rowKernel c t ≤ 1 :=
  exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc (log_nonneg (Real.one_le_cosh t))))

/-- Between `0` and a time the quotient of the solutions decays in the distance. -/
theorem rowKernel_mul_le {c : ℝ} (hc : 0 ≤ c) (s t : ℝ) :
    rowKernel c t * (rowKernel c s)⁻¹ ≤ exp (c * log 2) * exp (-(c * (|t| - |s|))) := by
  rw [rowKernel, rowKernel, ← exp_neg, ← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  have h1 := (log_cosh_mem_Icc t).1
  have h2 := (log_cosh_mem_Icc s).2
  nlinarith

/-- The solutions of the row without right hand side are multiples of one. -/
theorem eq_mul_rowKernel {c : ℝ} {v : ℝ → ℝ}
    (hv : ∀ t, HasDerivAt v (-(c * tanh t) * v t) t) (t : ℝ) : v t = v 0 * rowKernel c t := by
  have hq : ∀ s, HasDerivAt (fun r => v r * exp (c * log (cosh r))) 0 s := fun s =>
    ((hv s).mul ((hasDerivAt_log_cosh s).const_mul c).exp).congr_deriv (by ring)
  have h := is_const_of_deriv_eq_zero (fun s => (hq s).differentiableAt)
    (fun s => (hq s).deriv) t 0
  simp only [cosh_zero, log_one, mul_zero, exp_zero, mul_one] at h
  rw [← h, rowKernel, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- **The row with a right hand side**: a bounded solution operator with values zero at `0`. -/
theorem exists_tanhRow {c : ℝ} (hc : 0 < c) :
    ∃ P : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ), ∀ f, P f 0 = 0 ∧
      ∀ t, HasDerivAt (P f) (f t - c * tanh t * P f t) t := by
  let k := rowKernel c
  have hk0 : ∀ t, 0 < k t := fun t => exp_pos _
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_rowKernel c t).continuousAt
  let I : (ℝ →ᵇ ℝ) → ℝ → ℝ := fun f t => k t * ∫ s in (0 : ℝ)..t, (k s)⁻¹ * f s
  have hint : ∀ f : ℝ →ᵇ ℝ, Continuous fun s => (k s)⁻¹ * f s := fun f =>
    (hkc.inv₀ fun s => (hk0 s).ne').mul f.continuous
  have hd : ∀ (f : ℝ →ᵇ ℝ) t, HasDerivAt (I f) (f t - c * tanh t * I f t) t := fun f t => by
    refine ((hasDerivAt_rowKernel c t).mul ((hint f).integral_hasStrictDerivAt 0 t).hasDerivAt
      ).congr_deriv ?_
    simp only [I, k]
    rw [← mul_assoc (rowKernel c t), mul_inv_cancel₀ (hk0 t).ne', one_mul]
    ring
  have hb : ∀ (f : ℝ →ᵇ ℝ) t, ‖I f t‖ ≤ exp (c * log 2) / c * ‖f‖ := fun f t => by
    have key : ∀ T, 0 ≤ T → ∀ σ : ℝ, |σ| = 1 →
        ‖k (σ * T) * ∫ s in (0 : ℝ)..T, (k (σ * s))⁻¹ * f (σ * s)‖ ≤
          exp (c * log 2) / c * ‖f‖ := by
      intro T hT σ hσ
      rw [← intervalIntegral.integral_const_mul]
      have hint' : IntervalIntegrable
          (fun s => exp (c * log 2) * exp (-(c * (T - s))) * ‖f‖) volume 0 T :=
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      refine (intervalIntegral.norm_integral_le_of_norm_le hT (ae_of_all _ fun s hs => ?_)
        hint').trans ?_
      · rw [norm_mul, norm_mul, Real.norm_of_nonneg (hk0 _).le,
          Real.norm_of_nonneg (inv_nonneg.2 (hk0 _).le), ← mul_assoc]
        have h := rowKernel_mul_le hc.le (σ * s) (σ * T)
        rw [abs_mul, abs_mul, hσ, one_mul, one_mul, abs_of_nonneg hs.1.le,
          abs_of_nonneg hT] at h
        exact mul_le_mul h (f.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
      · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
        have he : ∀ s, HasDerivAt (fun r => exp (-(c * (T - r))) / c) (exp (-(c * (T - s)))) s :=
          fun s => ((((hasDerivAt_id s).const_sub T).const_mul c).neg.exp.div_const c).congr_deriv
            (by field_simp [hc.ne']; simp)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [div_eq_mul_one_div (exp (c * log 2))]
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        simp only [sub_self, mul_zero, neg_zero, exp_zero]
        linarith [div_nonneg (exp_pos (-(c * (T - 0)))).le hc.le]
    rcases le_total 0 t with ht | ht
    · simpa [I] using key t ht 1 (by simp)
    · have h := key (-t) (by linarith) (-1) (by simp)
      simp only [neg_mul, one_mul, neg_neg] at h
      have hflip : ∫ s in (0 : ℝ)..t, (k s)⁻¹ * f s =
          -∫ s in (0 : ℝ)..(-t), (k (-s))⁻¹ * f (-s) := by
        have h' := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -t)
          (fun s => (k s)⁻¹ * f s)
        simp only [neg_neg, neg_zero] at h'
        rw [h', intervalIntegral.integral_symm]
      simpa [I, hflip] using h
  let v : (ℝ →ᵇ ℝ) → ℝ →ᵇ ℝ := fun f => BoundedContinuousFunction.ofNormedAddCommGroup (I f)
    (continuous_iff_continuousAt.2 fun t => (hd f t).continuousAt) _ (hb f)
  let L : (ℝ →ᵇ ℝ) →ₗ[ℝ] (ℝ →ᵇ ℝ) :=
    { toFun := v
      map_add' := fun f g => BoundedContinuousFunction.ext fun t => by
        simp only [v, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
          BoundedContinuousFunction.coe_add, Pi.add_apply, I, mul_add]
        rw [intervalIntegral.integral_add ((hint f).intervalIntegrable _ _)
          ((hint g).intervalIntegrable _ _), mul_add]
      map_smul' := fun r f => BoundedContinuousFunction.ext fun t => by
        simp only [v, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
          BoundedContinuousFunction.coe_smul, RingHom.id_apply, I, smul_eq_mul]
        simp only [← intervalIntegral.integral_const_mul, mul_left_comm r] }
  refine ⟨L.mkContinuous (exp (c * log 2) / c) fun f =>
    (BoundedContinuousFunction.norm_le (by positivity)).2 (hb f), fun f => ⟨?_, hd f⟩⟩
  show I f 0 = 0
  simp [I]

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- The test vectors of paths with one more component. -/
def rowTest (i : S →ₗ[ℝ] H) : S × ℝ →ₗ[ℝ] WithLp 2 (H × ℝ) :=
  (WithLp.linearEquiv 2 ℝ (H × ℝ)).symm.toLinearMap ∘ₗ i.prodMap LinearMap.id

/-- The operator of paths with one more component, zero on it. -/
def rowOperator (A : ℝ → S →ₗ[ℝ] H) (t : ℝ) : S × ℝ →ₗ[ℝ] WithLp 2 (H × ℝ) :=
  (WithLp.linearEquiv 2 ℝ (H × ℝ)).symm.toLinearMap ∘ₗ (A t).prodMap 0

/-- **The equation with one more component** is the equation of the first and an ordinary one of
the second. -/
theorem isWeakPath_withRow_iff {B : ℝ → WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)}
    {f v : ℝ → WithLp 2 (H × ℝ)} :
    IsWeakPath (rowTest i) (rowOperator A) B f v ↔
      IsWeakPath i A 0 (fun t => (f t - B t (v t)).fst) (fun t => (v t).fst) ∧
        ∀ t, HasDerivAt (fun s => (v s).snd) (f t - B t (v t)).snd t := by
  refine ⟨fun h => ⟨fun φ t => ?_, fun t => ?_⟩, fun h φ t => ?_⟩
  · have h' := h (φ, 0) t
    simpa [rowTest, rowOperator, WithLp.prod_inner_apply, inner_sub_left, sub_right_comm] using h'
  · have h' := h (0, 1) t
    simpa [rowTest, rowOperator, WithLp.prod_inner_apply, inner_sub_left] using h'
  · have h1 := (h.1 φ.1 t).add ((h.2 t).mul_const φ.2)
    have hfun : (fun s => ⟪v s, rowTest i φ⟫) =
        fun s => ⟪(v s).fst, i φ.1⟫ + (v s).snd * φ.2 := funext fun s => by
      simp [rowTest, WithLp.prod_inner_apply, mul_comm]
    rw [hfun]
    refine h1.congr_deriv ?_
    simp [rowTest, rowOperator, WithLp.prod_inner_apply, inner_sub_left]
    ring

/-- A vector as one with zero further component. -/
def rowLeft : H →L[ℝ] WithLp 2 (H × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ H ℝ)

/-- A number as a vector in the further component. -/
def rowRight : ℝ →L[ℝ] WithLp 2 (H × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ H ℝ)

/-- The first component of a vector. -/
@[simp] theorem fst_rowLeft (x : H) : (rowLeft x).fst = x := rfl

/-- The further component of a vector. -/
@[simp] theorem snd_rowLeft (x : H) : (rowLeft x).snd = 0 := rfl

/-- The first component of a number. -/
@[simp] theorem fst_rowRight (r : ℝ) : (rowRight r : WithLp 2 (H × ℝ)).fst = 0 := rfl

/-- The further component of a number. -/
@[simp] theorem snd_rowRight (r : ℝ) : (rowRight r : WithLp 2 (H × ℝ)).snd = r := rfl

/-- The two components determine a vector. -/
theorem rowLeft_add_rowRight (x : WithLp 2 (H × ℝ)) : rowLeft x.fst + rowRight x.snd = x := by
  refine (WithLp.linearEquiv 2 ℝ (H × ℝ)).injective (Prod.ext ?_ ?_) <;> simp [rowLeft, rowRight]

/-- The inclusion keeps the norm. -/
theorem norm_rowLeft (x : H) : ‖rowLeft x‖ = ‖x‖ := by simp [rowLeft]

/-- A term of order zero, zero on the further component. -/
def rowTerm (E : H →L[ℝ] H) : WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ) :=
  rowLeft.comp (E.comp (WithLp.fstL 2 ℝ H ℝ))

/-- The value of the term. -/
@[simp] theorem rowTerm_apply (E : H →L[ℝ] H) (x : WithLp 2 (H × ℝ)) :
    rowTerm E x = rowLeft (E x.fst) := rfl

/-- A parameter and a path as one path, the parameter times `κ`. -/
def rowPath (κ : ℝ →ᵇ ℝ) : ℝ × (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ WithLp 2 (H × ℝ)) :=
  (rowLeft.compLeftContinuousBounded ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →ᵇ H)) +
    (ContinuousLinearMap.fst ℝ ℝ (ℝ →ᵇ H)).smulRight (rowRight.compLeftContinuousBounded ℝ κ)

/-- The value of the path. -/
theorem rowPath_apply (κ : ℝ →ᵇ ℝ) (z : ℝ × (ℝ →ᵇ H)) (t : ℝ) :
    rowPath κ z t = rowLeft (z.2 t) + rowRight (z.1 * κ t) := by
  simp only [rowPath, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,
    BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul, Pi.add_apply,
    ContinuousLinearMap.compLeftContinuousBounded_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  rw [← map_smul, smul_eq_mul]

/-- The first component of the path. -/
@[simp] theorem fst_rowPath (κ : ℝ →ᵇ ℝ) (z : ℝ × (ℝ →ᵇ H)) (t : ℝ) :
    (rowPath κ z t).fst = z.2 t := by
  simp [rowPath_apply]

/-- The further component of the path. -/
@[simp] theorem snd_rowPath (κ : ℝ →ᵇ ℝ) (z : ℝ × (ℝ →ᵇ H)) (t : ℝ) :
    (rowPath κ z t).snd = z.1 * κ t := by
  simp [rowPath_apply]

/-- The value at `0` of the further component and the path of the first. -/
def rowParts : (ℝ →ᵇ WithLp 2 (H × ℝ)) →L[ℝ] ℝ × (ℝ →ᵇ H) :=
  ((BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)).comp
      ((WithLp.sndL 2 ℝ H ℝ).compLeftContinuousBounded ℝ)).prod
    ((WithLp.fstL 2 ℝ H ℝ).compLeftContinuousBounded ℝ)

/-- The parameter of a path. -/
@[simp] theorem rowParts_fst (v : ℝ →ᵇ WithLp 2 (H × ℝ)) : (rowParts v).1 = (v 0).snd := rfl

/-- The first component of a path. -/
@[simp] theorem rowParts_snd (v : ℝ →ᵇ WithLp 2 (H × ℝ)) (t : ℝ) :
    (rowParts v).2 t = (v t).fst := rfl

/-- The parts are at most the path. -/
theorem norm_rowParts_le (v : ℝ →ᵇ WithLp 2 (H × ℝ)) : ‖rowParts v‖ ≤ ‖v‖ :=
  max_le ((WithLp.norm_snd_le _ (v 0)).trans (v.norm_coe_le_norm 0))
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t =>
      (WithLp.norm_fst_le _ (v t)).trans (v.norm_coe_le_norm t))

/-- A parameter and a path are the parts of their path. -/
theorem rowParts_rowPath {κ : ℝ →ᵇ ℝ} (hκ : κ 0 = 1) (z : ℝ × (ℝ →ᵇ H)) :
    rowParts (rowPath κ z) = z :=
  Prod.ext (by simp [hκ]) (BoundedContinuousFunction.ext fun t => by simp)

/-- **A path whose further component solves the row** is its parameter and its first component. -/
theorem rowPath_rowParts {c : ℝ} {κ : ℝ →ᵇ ℝ} (hκ : ∀ t, κ t = rowKernel c t)
    {v : ℝ →ᵇ WithLp 2 (H × ℝ)}
    (hv : ∀ t, HasDerivAt (fun s => (v s).snd) (-(c * tanh t) * (v t).snd) t) :
    rowPath κ (rowParts v) = v := by
  refine BoundedContinuousFunction.ext fun t => ?_
  conv_rhs => rw [← rowLeft_add_rowRight (v t)]
  rw [rowPath_apply, rowParts_snd, rowParts_fst, hκ, ← eq_mul_rowKernel hv t]

end FarTopology.InstantonClosed

end
