/-
The state along the segment to the reduced propagator.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.EdgeDerivative
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Leaves
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.WickSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.Space
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Contraction

/-!
# Shifting by a kernel is contracting with its tensor

The derivative of the Feynman series along `η + s μ`, with `μ` the shift of a kernel, is one
contraction with the tensor of the kernel.  Contractions vanish order by order, so the series at
`s = 1` is the exponential of the contraction of that at `s = 0`.

## Main definitions

* `QuantisationTheory.BVBFV.segmentData`: the gauge data along the segment.

## Main results

* `QuantisationTheory.BVBFV.scaledContraction_kernelTensor`
* `QuantisationTheory.BVBFV.eq_sum_of_hasDerivAt_chain`
* `QuantisationTheory.BVBFV.eventually_coeff_feynmanState_segment`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Manifold
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- A chain of derivatives that ends in zero sums to the value at one. -/
theorem eq_sum_of_hasDerivAt_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℕ → ℝ → E) (N : ℕ) (hg : ∀ m s, HasDerivAt (g m) (g (m + 1) s) s)
    (hN : ∀ s, g N s = 0) :
    g 0 1 = ∑ m ∈ Finset.range N, ((m.factorial : ℝ)⁻¹) • g m 0 := by
  set φ : ℕ → ℝ → E := fun N s =>
    ∑ m ∈ Finset.range N, ((m.factorial : ℝ)⁻¹ * (1 - s) ^ m) • g m s with hφdef
  have hd : ∀ N s, HasDerivAt (φ (N + 1)) (((N.factorial : ℝ)⁻¹ * (1 - s) ^ N) • g (N + 1) s) s :=
    fun N s => by
    induction N with
    | zero =>
      have : φ 1 = g 0 := funext fun x => by simp [hφdef]
      rw [this]
      simpa using hg 0 s
    | succ N ih =>
      have hpow : HasDerivAt (fun x : ℝ => ((N + 1).factorial : ℝ)⁻¹ * (1 - x) ^ (N + 1))
          (-((N.factorial : ℝ)⁻¹ * (1 - s) ^ N)) s := by
        have h := (((hasDerivAt_id s).const_sub 1).pow (N + 1)).const_mul
          (((N + 1).factorial : ℝ)⁻¹)
        refine h.congr_deriv ?_
        rw [Nat.factorial_succ]
        push_cast
        field_simp
        simp
      have h := ih.add (hpow.smul (hg (N + 1) s))
      refine (h.congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_deriv ?_
      · simp only [hφdef, Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply']
      · rw [neg_smul]
        abel
  rcases N with _ | N
  · simp [hN 1]
  have hconst : φ (N + 1) 1 = φ (N + 1) 0 :=
    is_const_of_deriv_eq_zero (fun s => (hd N s).differentiableAt)
      (fun s => by rw [(hd N s).deriv, hN, smul_zero]) 1 0
  have h1 : φ (N + 1) 1 = g 0 1 := by
    simp [hφdef, Finset.sum_range_succ', zero_pow]
  rw [← h1, hconst]
  simp [hφdef]

/-- A power of `ħ` shifts the coefficients. -/
theorem seriesCoefficient_constantCoefficient_mul (z : ℂ) (d : ℤ) (K : ℕ) (e : ℤ) (a : StateRing) :
    seriesCoefficient K e (constantCoefficient z d * a) = z * seriesCoefficient K (e - d) a := by
  rw [seriesCoefficient, coeff_constantCoefficient_mul, hbarMonomial,
    ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (e - d) fun a _ =>
      ⟨fun h => by omega, fun h => by omega⟩]
  rfl

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) (K : W.Res → W.Res → ℝ)

/-- The gauge data along the segment. -/
@[reducible]
def segmentData (s : ℝ) : GaugeData n P.M P.N :=
  W.gaugeData.withForms (W.propagator + s • kernelShift W K) W.gaugeData.chi W.gaugeData.chiDual

theorem isSmoothOnTwoPoints_segmentData (s : ℝ) :
    IsSmoothOnTwoPoints P (segmentData W K s).eta := by
  have h := W.smooth_propagator.sub
    (isSmoothOnTwoPoints_of_isSmoothForm ((isSmoothForm_kernelShift W K).const_smul s).neg)
  rwa [sub_neg_eq_add] at h

variable {ι : Type} {V : Interaction n P.M ι}

/-- The integrals along the segment converge. -/
theorem feynmanStateConverges_segmentData (s : ℝ) :
    FeynmanStateConverges V (segmentData W K s) P.orientation P.boundaryOrientation := by
  intro k τ l Γ hΓ
  obtain ⟨L, ς, hL, heq⟩ := exists_graphIntegrand_eq (G := segmentData W K s)
    (fun r => (W.chi r).2.1) (fun r => (W.chiDual r).2.1) Γ hΓ
  rw [funext fun x => funext fun y => funext fun w => heq x y w]
  exact isConfigurationIntegrable_regular rfl (isSmoothOnTwoPoints_segmentData W K s) L hL ς

variable [Fintype ι]

/-- The Feynman series along the segment. -/
def segmentState (V : Interaction n P.M ι) (s : ℝ) :
    List (W.gaugeData.variables ι).Point → StateRing :=
  feynmanState V (segmentData W K s) P.orientation P.boundaryOrientation

variable {W K}

omit [Fintype ι] in
theorem segmentState_mem (s : ℝ) :
    segmentState W K V s ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
  feynmanState_mem_formalFunctionals (G := segmentData W K s) W.deg_le
    (feynmanStateConverges_segmentData W K s)

/-- **One contraction with the tensor of a kernel** puts the coordinates of the pairs in front. -/
theorem scaledContraction_kernelTensor (hK : ∀ r r', K r r' ≠ 0 → W.deg r' = W.deg r + 1)
    {X : List (W.gaugeData.variables ι).Point → StateRing}
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (l : List (W.gaugeData.variables ι).Point) :
    scaledContraction (kernelTensor ι W K) X l =
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * ∑ j, ∑ s : NeighbourPair W,
        constantCoefficient (K s.1.1 s.1.2) 0 * X (pairList l j s.1.1 s.1.2) := by
  have hswap : ∀ j r r', W.deg r' = W.deg r + 1 →
      X (coordinatePoint W (true, j, r) :: coordinatePoint W (false, j, r') :: l) =
        (-1 : ℝ) ^ (W.deg r + 1) • X (pairList l j r r') := fun j r r' h => by
    refine (hX.2.2 [] l (coordinatePoint W (true, j, r))
      (coordinatePoint W (false, j, r'))).trans ?_
    rw [FieldTheoryResults.BVBFV.koszulSign_mul_eq_smul]
    refine congrArg (· • X (pairList l j r r')) ?_
    show (((coordinateDegree W.deg (true, j, r) *
      coordinateDegree W.deg (false, j, r')).negOnePow : ℤ) : ℝ) = _
    rw [← Int.cast_negOnePow_natCast, Int.cast_inj, Units.val_inj, Int.negOnePow_eq_iff]
    simp only [coordinateDegree, if_true, Bool.false_eq_true, if_false, h]
    obtain ⟨u, hu⟩ := Int.even_mul_succ_self (W.deg r : ℤ)
    refine ⟨(W.deg r : ℤ) - u - 1, ?_⟩
    push_cast
    linear_combination -hu
  have hsum : secondOrder (kernelTensor ι W K) X l =
      (2 * (-1) ^ (n + 1) : ℝ) • ∑ j, ∑ r, ∑ r', K r r' • X (pairList l j r r') := by
    simp only [secondOrder, Fintype.sum_prod_type, Fintype.sum_bool, kernelTensor, Matrix.of_apply,
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero, zero_add, add_zero, Finset.smul_sum, smul_smul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun r' r : W.Res => ((-1 : ℝ) ^ (n + 1) * K r r') •
      X (coordinatePoint W (false, j, r') :: coordinatePoint W (true, j, r) :: l)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r' _ => ?_
    by_cases hk : K r r' = 0
    · simp [hk]
    rw [hswap j r r' (hK r r' hk), smul_smul]
    refine (add_smul _ _ _).symm.trans (congrArg (· • X (pairList l j r r')) ?_)
    have : ((-1 : ℝ) ^ W.deg r) * (-1) ^ W.deg r = 1 := by
      rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
    linear_combination ((-1 : ℝ) ^ (n + 1) * K r r') * this
  have hpairs : ∀ j, ∑ s : NeighbourPair W,
      K s.1.1 s.1.2 • X (pairList l j s.1.1 s.1.2) = ∑ r, ∑ r', K r r' • X (pairList l j r r') := by
    intro j
    rw [← Fintype.sum_prod_type']
    refine (Finset.sum_subtype (Finset.univ.filter fun s : W.Res × W.Res =>
      W.deg s.2 = W.deg s.1 + 1) (fun s => by simp)
        fun s => K s.1 s.2 • X (pairList l j s.1 s.2)).symm.trans ?_
    refine Finset.sum_filter_of_ne fun s _ h => hK _ _ fun h0 => h ?_
    rw [h0, zero_smul]
  show constantCoefficient (Complex.I / 2) 1 * secondOrder (kernelTensor ι W K) X l = _
  rw [hsum]
  simp only [← algebraMap_eq_constantCoefficient, ← Algebra.smul_def, hpairs]
  rw [Algebra.smul_def, ← mul_assoc, algebraMap_eq_constantCoefficient]
  refine congrArg (· * _) ?_
  rw [constantCoefficient, constantCoefficient, constantCoefficient, ← map_mul, hbarMonomial_mul]
  exact congrArg _ (congrArg (hbarMonomial · (1 + 0)) (by push_cast; ring))

/-- The coefficients of one contraction. -/
theorem seriesCoefficient_scaledContraction (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (F : List (W.gaugeData.variables ι).Point → StateRing)
    (l : List (W.gaugeData.variables ι).Point) (k : ℕ) (e : ℤ) :
    seriesCoefficient k e (scaledContraction c F l) = Complex.I / 2 *
      ∑ y, ∑ z, (c y z : ℂ) *
        seriesCoefficient k (e - 1) (F (coordinatePoint W y :: coordinatePoint W z :: l)) := by
  show seriesCoefficient k e (constantCoefficient (Complex.I / 2) 1 * secondOrder c F l) = _
  rw [seriesCoefficient_constantCoefficient_mul]
  refine congrArg _ ?_
  simp only [seriesCoefficient, secondOrder, map_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  simp [Complex.real_smul]

/-- The contractions of a series vanish order by order past a number that only the interaction
fixes. -/
theorem coeff_iterate_scaledContraction_segmentState_eq_zero
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (s : ℝ) (k : ℕ) (m : ℕ) :
    ∀ (res : List ((Bool × ι × W.Res) × ℝ)) (l : List (W.gaugeData.variables ι).Point),
      k * (∑ t, V.arity t) +
        (l.map fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length).sum <
          res.length + 2 * m →
      PowerSeries.coeff k ((scaledContraction c)^[m] (segmentState W K V s)
        (res.map residualVariable ++ l)) = 0 := by
  induction m with
  | zero =>
    intro res l h
    exact coeff_feynmanState_eq_zero_of_lt V (segmentData W K s) P.orientation
      P.boundaryOrientation k res l h
  | succ m ih =>
    intro res l h
    rw [Function.iterate_succ_apply']
    refine LaurentPolynomial.ext fun e => ?_
    refine (seriesCoefficient_scaledContraction c _ _ k e).trans ?_
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ =>
      mul_eq_zero_of_right _ ?_)
    have := ih ((y, 1) :: (z, 1) :: res) l (by simp only [List.length_cons]; omega)
    rw [seriesCoefficient]
    exact (congrArg (fun p : LaurentPolynomial ℂ => p.coeff (e - 1)) this).trans (by simp)



/-- **The derivative of the series along the segment is one contraction.** -/
theorem hasDerivAt_segmentState (hV : V.IsUnimodular)
    (hK : ∀ r r', K r r' ≠ 0 → W.deg r' = W.deg r + 1) (k : ℕ) (e : ℤ)
    (l : List (W.gaugeData.variables ι).Point) (s : ℝ) :
    HasDerivAt (fun t => seriesCoefficient k e (segmentState W K V t l))
      (seriesCoefficient k e (scaledContraction (kernelTensor ι W K) (segmentState W K V s) l))
      s := by
  have hd := hasDerivAt_seriesCoefficient_feynmanState (V := V) (G := segmentData W K s)
    (μ := kernelShift W K) rfl (isSmoothOnTwoPoints_segmentData W K s) (fun r => (W.chi r).2.1)
    (fun r => (W.chiDual r).2.1)
    (isSmoothOnTwoPoints_of_isSmoothForm (isSmoothForm_kernelShift W K))
    k e l
  have hshift : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
  have h := HasDerivAt.scomp s (by rwa [sub_self]) hshift
  rw [one_smul] at h
  refine (h.congr_of_eventuallyEq
    (.of_forall fun t => congrArg (seriesCoefficient k e) ?_)).congr_deriv ?_
  · show segmentState W K V t l = feynmanState V ((segmentData W K s).withForms
      ((segmentData W K s).eta + (t - s) • kernelShift W K) _ _) _ _ l
    have heq : (segmentData W K s).eta + (t - s) • kernelShift W K =
        W.propagator + t • kernelShift W K := by
      show W.propagator + s • kernelShift W K + _ = _
      rw [add_assoc, ← add_smul, add_sub_cancel]
    rw [heq]
    rfl
  · have hsum := coeff_sum_feynmanState_pairList (oM := P.orientation)
      (oN := P.boundaryOrientation) (G := segmentData W K s) (μ := kernelShift W K)
      (c := fun s : NeighbourPair W => K s.1.1 s.1.2) (r := fun s => s.1.1) (r' := fun s => s.1.2)
      hV W.deg_le (feynmanStateConverges_segmentData W K s) (fun s => s.2)
      (fun p u => kernelShift_apply W K p u) k l
    refine Eq.trans ?_ (congrArg (seriesCoefficient k e)
      (scaledContraction_kernelTensor hK (segmentState_mem s) l)).symm
    exact congrArg (fun f : LaurentPolynomial ℂ => f.coeff e) hsum.symm

/-- **The series at the end of the segment is the exponential of the contraction.** -/
theorem eventually_coeff_feynmanState_segment (hV : V.IsUnimodular)
    (hK : ∀ r r', K r r' ≠ 0 → W.deg r' = W.deg r + 1) (k : ℕ)
    (l : List (W.gaugeData.variables ι).Point) :
    ∀ᶠ N in Filter.atTop, PowerSeries.coeff k (segmentState W K V 1 l) =
      PowerSeries.coeff k (contractionExp (kernelTensor ι W K) N
        (feynmanState V W.gaugeData P.orientation P.boundaryOrientation) l) := by
  refine Filter.eventually_atTop.2 ⟨k * (∑ t, V.arity t) +
    (l.map fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length).sum + 1, fun N hN => ?_⟩
  refine LaurentPolynomial.ext fun e => ?_
  set c := kernelTensor ι W K
  have h0 : segmentState W K V 0 = feynmanState V W.gaugeData P.orientation
      P.boundaryOrientation := by
    unfold segmentState segmentData
    rw [zero_smul, add_zero]
  have hchain : ∀ (m : ℕ) (l : List (W.gaugeData.variables ι).Point) (e : ℤ) (s : ℝ),
      HasDerivAt
        (fun t => seriesCoefficient k e ((scaledContraction c)^[m] (segmentState W K V t) l))
        (seriesCoefficient k e ((scaledContraction c)^[m + 1] (segmentState W K V s) l)) s := by
    intro m
    induction m with
    | zero => exact fun l e s => hasDerivAt_segmentState hV hK k e l s
    | succ m ih =>
      intro l e s
      refine (((HasDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) => HasDerivAt.fun_sum
        fun z (_ : z ∈ Finset.univ) => (ih (coordinatePoint W y :: coordinatePoint W z :: l)
          (e - 1) s).const_mul (c y z : ℂ)).const_mul (Complex.I / 2)).congr_of_eventuallyEq
            (.of_forall fun t => ?_)).congr_deriv ?_
      · simp only [Function.iterate_succ_apply', seriesCoefficient_scaledContraction]
      · rw [show (scaledContraction c)^[m + 1 + 1] (segmentState W K V s) =
          scaledContraction c ((scaledContraction c)^[m + 1] (segmentState W K V s)) from
          Function.iterate_succ_apply' _ _ _, seriesCoefficient_scaledContraction]
  have hval := eq_sum_of_hasDerivAt_chain
    (fun m t => seriesCoefficient k e ((scaledContraction c)^[m] (segmentState W K V t) l)) N
    (fun m s => hchain m l e s) fun s => by
      show seriesCoefficient k e _ = 0
      rw [seriesCoefficient, show l = ([] : List ((Bool × ι × W.Res) × ℝ)).map residualVariable ++ l
        from rfl, coeff_iterate_scaledContraction_segmentState_eq_zero c s k N [] l
          (by simp only [List.length_nil]; omega)]
      simp
  refine hval.trans ?_
  simp only [h0, contractionExp, Finset.sum_apply, Pi.smul_apply, map_sum,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [algebraMap_eq_constantCoefficient]
  refine Eq.trans ?_ (seriesCoefficient_constantCoefficient_mul _ _ k e _).symm
  rw [sub_zero, Complex.real_smul]

end QuantisationTheory.BVBFV
