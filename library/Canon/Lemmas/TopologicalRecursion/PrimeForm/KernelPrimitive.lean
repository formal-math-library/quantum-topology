/-
The Bergman kernel as the derivative of a harmonic function with a simple pole.
-/
import Canon.Lemmas.TopologicalRecursion.PrimeForm.Theta

/-!
# Primitives of the Bergman kernel

The normalised Bergman kernel with one point `s` fixed is the differential of a function on the
surface with a simple pole at `s` plus a combination of the imaginary parts of the integrals of the
normalised holomorphic forms.

## Main result

* `TopologicalRecursion.exists_primitive_bergman`: this function.
-/

noncomputable section

open Set Filter Metric StableMappingClass.Moduli RiemannSurface
open FurtherTheory.RiemannRelations
open scoped Topology Manifold ComplexConjugate Real

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X} {η : Fin g → X → ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ}

/-- The inverse of the imaginary part of the period matrix. -/
theorem sum_inv_im_mul (h : IsPeriodData A B η τ) (k i : Fin g) :
    ∑ l, (((τ.map Complex.im)⁻¹ k l : ℝ) : ℂ) * ((τ l i).im : ℂ) = if k = i then 1 else 0 := by
  have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul (τ.map Complex.im)
    (FurtherTheory.Marking.isSymm_and_posDef h).2.det_pos.ne'.isUnit) k) i
  rw [Matrix.mul_apply, Matrix.one_apply] at h1
  simpa [apply_ite Complex.ofReal] using congrArg Complex.ofReal h1

/-- The coefficients of the conjugate of the form that represents the evaluation at `p`. -/
def evaluationCoeff (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : X) (k : Fin g) : ℂ :=
  π * ∑ l, (((τ.map Complex.im)⁻¹ k l : ℝ) : ℂ) * η l p

/-- The periods of a form that represents the evaluation of holomorphic forms at a point. -/
theorem conj_loopIntegral_eq (h : IsPeriodData A B η τ) {p : X} {ψ : atlas ℂ X → ℂ → ℂ}
    (hψ : ψ ∈ holomorphicOneForms X) (hψp : ∀ k, formPairing (fun e z => conj (ψ e z))
      (formOf (η k)) = -(π * η k p)) (k : Fin g) :
    conj (loopIntegral ψ (A k)) = -evaluationCoeff η τ p k := by
  have hg := FurtherTheory.Marking.finrank_eq h.isMarking
  have hc := FurtherTheory.Marking.isCanonicalLoopSystem h.isMarking
  have h1 : ∀ l, ∑ i, ((τ l i).im : ℂ) * conj (loopIntegral ψ (A i)) = -(π * η l p) := fun l => by
    obtain ⟨h2, h3⟩ := riemann_bilinear hg hc hψ (formOf_mem (h.holomorphic l))
    rw [hψp] at h3
    simp only [loopIntegral_formOf, h.periodA, h.periodB, Finset.sum_sub_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2 h3
    have h4 := congrArg conj (sub_eq_zero.1 h2)
    rw [← h4, map_sum, ← Finset.sum_sub_distrib] at h3
    have h5 : ∀ w : ℂ, w - conj w = 2 * Complex.I * (w.im : ℂ) := fun w => by
      apply Complex.ext <;> simp
      ring
    refine mul_left_cancel₀ (show (2 * Complex.I : ℂ) ≠ 0 by simp) (Eq.trans ?_ h3)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    linear_combination (-conj (loopIntegral ψ (A i))) * h5 (τ l i)
  have h2 : ∑ l, (((τ.map Complex.im)⁻¹ k l : ℝ) : ℂ) *
      ∑ i, ((τ l i).im : ℂ) * conj (loopIntegral ψ (A i)) = conj (loopIntegral ψ (A k)) := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_inv_im_mul h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [← h2, evaluationCoeff, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h1]
  ring

/-- The form that represents the evaluation at a point, through the normalised forms. -/
theorem eq_sum_of_formPairing (h : IsPeriodData A B η τ) {p : X} {ψ : atlas ℂ X → ℂ → ℂ}
    (hψ : ψ ∈ holomorphicOneForms X) (hψp : ∀ k, formPairing (fun e z => conj (ψ e z))
      (formOf (η k)) = -(π * η k p)) (e : atlas ℂ X) (z : ℂ) :
    conj (ψ e z) = -∑ k, evaluationCoeff η τ p k * conj (formOf (η k) e z) := by
  have hg := FurtherTheory.Marking.finrank_eq h.isMarking
  have hc := FurtherTheory.Marking.isCanonicalLoopSystem h.isMarking
  have hη : ∀ k, formOf (η k) ∈ holomorphicOneForms X := fun k => formOf_mem (h.holomorphic k)
  set θ : holomorphicOneForms X := ∑ k, loopIntegral ψ (A k) • ⟨formOf (η k), hη k⟩ with hθ
  have h1 : (⟨ψ, hψ⟩ : holomorphicOneForms X) = θ := by
    refine (loopPeriods_bijective hg hc).1 (funext fun i => ?_)
    rw [hθ, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ => congrArg (loopIntegral ψ (A k) * ·)
      ((loopIntegral_formOf (η k) (A i)).trans (h.periodA k i))).symm
    simp
    rfl
  have h2 : ψ e z = ∑ k, loopIntegral ψ (A k) * formOf (η k) e z := by
    refine (congrFun (congrFun (congrArg Subtype.val h1) e) z).trans ?_
    rw [hθ]
    simp
  rw [h2, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, conj_loopIntegral_eq h hψ hψp, neg_mul]

/-- The inverse of the imaginary part of the period matrix is symmetric. -/
theorem inv_im_comm (h : IsPeriodData A B η τ) (k l : Fin g) :
    (τ.map Complex.im)⁻¹ k l = (τ.map Complex.im)⁻¹ l k := by
  have h1 : (τ.map Complex.im).transpose = τ.map Complex.im := by
    rw [← Matrix.transpose_map, (FurtherTheory.Marking.isSymm_and_posDef h).1.eq]
  rw [← Matrix.transpose_apply (τ.map Complex.im)⁻¹, Matrix.transpose_nonsing_inv, h1]

/-- The combination of the normalised forms is symmetric in the two points. -/
theorem sum_evaluationCoeff_comm (h : IsPeriodData A B η τ) (p q : X) :
    ∑ k, evaluationCoeff η τ p k * η k q = ∑ k, evaluationCoeff η τ q k * η k p := by
  simp only [evaluationCoeff, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [inv_im_comm h l k]
  ring

/-- The linear function of the imaginary part, through the same coefficients. -/
theorem latticeForm_eq_sum (h : IsPeriodData A B η τ) (p : X) (w : Fin g → ℂ) :
    latticeForm τ (fun k => η k p) w = ∑ k, evaluationCoeff η τ p k * (w k - conj (w k)) := by
  have h1 : ∀ w : ℂ, w - conj w = 2 * Complex.I * (w.im : ℂ) := fun w => by
    apply Complex.ext <;> simp
    ring
  simp only [latticeForm, evaluationCoeff, h1, Matrix.mulVec, dotProduct, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [inv_im_comm h l k]
  ring

/-- **The Bergman kernel** is `∂` of a harmonic function with a simple pole plus a combination of
holomorphic forms. -/
theorem exists_isPolarFunction_bergman (h : IsPeriodData A B η τ) {K : X → X → ℂ}
    (hK : IsNormalised h.isMarking K) (p : X) : ∃ r u F t ψ,
      IsPolarFunction (chartMem p) (chartAt ℂ p p) r 1 (chartAt ℂ p p) u F t ψ ∧ ∀ q ≠ p,
        K p q = del (u + F) (chartMem q) (chartAt ℂ q q) +
          ∑ k, evaluationCoeff η τ p k * η k q := by
  have hs : ∀ q : X, (chartMem q).1.symm (chartAt ℂ q q) = q := fun q =>
    (chartAt ℂ q).left_inv (mem_chart_source ℂ q)
  choose r u F t ψ hu using fun p : X => exists_isPolarFunction_of_mem_nhds (chartMem p)
    (mem_chart_target ℂ p) 1 univ_mem
  let θ : X → X → ℂ := fun p => ∑ k, evaluationCoeff η τ p k • η k
  have hθ : ∀ p, IsHolomorphicForm (θ p) := fun p =>
    FurtherTheory.Marking.isHolomorphicForm_sum h.holomorphic _
  have hθ' : ∀ p q, θ p q = ∑ k, evaluationCoeff η τ p k * η k q := fun p q => by
    simp [θ]
  let W : X → X → ℂ := fun p q => del (u p + F p) (chartMem q) (chartAt ℂ q q) + θ p q
  have hW : ∀ p, HasDoublePole (W p) p 1 := fun p => (hu p).1.hasDoublePole.add (hθ p)
  have hWn : IsNormalised h.isMarking W := by
    refine ⟨fun p q => ?_, fun p q hpq => (hW q).1 p hpq, fun q => (hW q).2, fun i p hp => ?_⟩
    · obtain rfl | hpq := eq_or_ne p q
      · rfl
      · have h1 := (hu p).1.del_comm (hu q).1 (by rwa [hs, hs])
        rw [one_mul, one_mul] at h1
        exact congrArg₂ (· + ·) h1 (by rw [hθ', hθ', sum_evaluationCoeff_comm h])
    · have hA := (FurtherTheory.Marking.isCanonicalLoopSystem h.isMarking).isSimpleLoop_A i
      have hp' : ∀ t, A i t ≠ p := fun t ht => hp ⟨t, ht⟩
      have h1 := (hu p).1.hasDoublePole.integralAlong_eq_add (w' := W p) (hθ p)
        (fun q _ => (add_sub_cancel_left _ _).symm) hA.contMDiff hp'
      rw [h1, (hu p).1.integralAlong_eq hA.contMDiff (by simpa only [hs] using hp')
        (by simpa using hA.periodic 0), conj_loopIntegral_eq h (hu p).1.mem_holomorphicOneForms
        (fun k => by
          rw [(hu p).1.formPairing_conj_eq (formOf_mem (h.holomorphic k)), formOf_self, mul_one]) i,
        FurtherTheory.Marking.integralAlong_sum h.holomorphic _ hA.contMDiff]
      simp [h.periodA]
  exact ⟨r p, u p, F p, t p, ψ p, (hu p).1, fun q hq => by
    rw [← FurtherTheory.Marking.eq_of_isNormalised hK hWn hq.symm, ← hθ']⟩

/-- **Primitives of the Bergman kernel.** The kernel at `s` is the differential of a function `v`
plus a linear function of the imaginary parts of the integrals `H k` of the holomorphic forms; near
`s` this sum has a simple pole. -/
theorem exists_primitive_bergman (h : IsPeriodData A B η τ) {K : X → X → ℂ}
    (hK : IsNormalised h.isMarking K) (s : X) : ∃ v : X → ℂ,
      (∀ (y : X) (H : Fin g → ℂ → ℂ), ∀ z ∈ (chartAt ℂ y).target, (chartAt ℂ y).symm z ≠ s →
        (∀ k, HasDerivAt (H k) (chartCoeff (η k) y z) z) →
          HasDerivAt (fun w => v ((chartAt ℂ y).symm w) +
            latticeForm τ (fun k => η k s) fun k => H k w) (chartCoeff (K s) y z) z) ∧
      ∀ H : Fin g → ℂ → ℂ, (∀ᶠ z in 𝓝 (chartAt ℂ s s), ∀ k,
        HasDerivAt (H k) (chartCoeff (η k) s z) z) → ∃ F, AnalyticAt ℂ F (chartAt ℂ s s) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ s s), v ((chartAt ℂ s).symm z) +
            latticeForm τ (fun k => η k s) (fun k => H k z) = -(z - chartAt ℂ s s)⁻¹ + F z := by
  have hs : ∀ q : X, (chartAt ℂ q).symm (chartAt ℂ q q) = q := fun q =>
    (chartAt ℂ q).left_inv (mem_chart_source ℂ q)
  obtain ⟨r, u, F, t, ψ, hu, hKu⟩ := exists_isPolarFunction_bergman h hK s
  have h1 : ∀ (y : X) (H : Fin g → ℂ → ℂ), ∀ z ∈ (chartAt ℂ y).target, (chartAt ℂ y).symm z ≠ s →
      (∀ k, HasDerivAt (H k) (chartCoeff (η k) y z) z) →
        HasDerivAt (fun w => (u + F) ((chartAt ℂ y).symm w) +
          latticeForm τ (fun k => η k s) fun k => H k w) (chartCoeff (K s) y z) z := by
    intro y H z hz hzs hH
    obtain ⟨h2, h3⟩ := hu.wirtingerBar_add (chartMem y) hz (hzs.trans_eq (hs s).symm)
    set Φ : ℂ → ℂ := fun w => ∑ k, evaluationCoeff η τ s k * H k w
    set Ψ : ℂ → ℂ := fun w => ∑ k, conj (evaluationCoeff η τ s k) * H k w
    have hΦ : HasDerivAt Φ (∑ k, evaluationCoeff η τ s k * chartCoeff (η k) y z) z :=
      HasDerivAt.fun_sum fun k _ => (hH k).const_mul _
    have hΨ : HasDerivAt Ψ (∑ k, conj (evaluationCoeff η τ s k) * chartCoeff (η k) y z) z :=
      HasDerivAt.fun_sum fun k _ => (hH k).const_mul _
    have h4 := hΨ.differentiableAt.restrictScalars ℝ
    have h5 : DifferentiableAt ℝ (fun w => conj (Ψ w)) z :=
      Complex.conjCLE.differentiableAt.comp z h4
    have h6 := h2.fun_add (hΦ.differentiableAt.restrictScalars ℝ)
    have h7 := wirtinger_add h2 (hΦ.differentiableAt.restrictScalars ℝ)
    have h8 := wirtinger_add h6 (h5.const_mul (-1))
    rw [(wirtinger_const_mul (-1) h5).1, (wirtinger_const_mul (-1) h5).2, (wirtinger_conj h4).1,
      (wirtinger_conj h4).2, (wirtinger_of_differentiableAt hΨ.differentiableAt).1,
      (wirtinger_of_differentiableAt hΨ.differentiableAt).2, hΨ.deriv] at h8
    rw [(wirtinger_of_differentiableAt hΦ.differentiableAt).1,
      (wirtinger_of_differentiableAt hΦ.differentiableAt).2, hΦ.deriv, h3] at h7
    have h9 : (fun w => (u + F) ((chartAt ℂ y).symm w) +
        latticeForm τ (fun k => η k s) fun k => H k w) = fun w =>
          ((u + F) ∘ (chartMem y).1.symm) w + Φ w + -1 * conj (Ψ w) := funext fun w => by
      rw [latticeForm_eq_sum h]
      simp only [Φ, Ψ, map_sum, map_mul, Complex.conj_conj, mul_sub, Finset.sum_sub_distrib,
        neg_one_mul]
      exact (add_sub_assoc _ _ _).symm.trans (sub_eq_add_neg _ _)
    have h10 : conj (ψ (chartMem y) z) =
        -∑ k, evaluationCoeff η τ s k * conj (chartCoeff (η k) y z) := by
      rw [eq_sum_of_formPairing h hu.mem_holomorphicOneForms (fun k => by
        rw [hu.formPairing_conj_eq (formOf_mem (h.holomorphic k)), formOf_self, mul_one])]
      simp only [fun k => formOf_eq_chartCoeff (η k) hz]
    have h11 := differentiableAt_of_wirtingerBar_eq_zero (h6.fun_add (h5.const_mul (-1))) (by
      refine h8.2.trans ?_
      rw [h7.2, h10]
      simp)
    rw [h9]
    refine h11.hasDerivAt.congr_deriv ?_
    refine (wirtinger_of_differentiableAt h11).1.symm.trans (h8.1.trans ?_)
    have h12 := hu.formOf_eq (chartMem y) hz (hzs.trans_eq (hs s).symm)
    rw [formOf_eq_chartCoeff _ hz, del, indicator_of_mem hz] at h12
    rw [h7.1, map_zero, mul_zero, add_zero, ← h12]
    refine Eq.trans ?_ (congrArg (· * _) (hKu _ hzs)).symm
    rw [add_mul, Finset.sum_mul]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm)
  refine ⟨u + F, h1, fun H hH => ?_⟩
  have hc : Continuous (latticeForm τ fun k => η k s) := by
    unfold latticeForm
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  set F' : ℂ → ℂ := fun z => F ((chartAt ℂ s).symm z) +
    latticeForm τ (fun k => η k s) fun k => H k z
  have h2 : ∀ᶠ z in 𝓝 (chartAt ℂ s s), z ∈ ball (chartAt ℂ s s) (2 * r) ∧
      z ∈ (chartAt ℂ s).target := Eventually.and (ball_mem_nhds _
    (by linarith [pos_of_mem_ball hu.mem_ball]))
      ((chartAt ℂ s).open_target.mem_nhds (mem_chart_target ℂ s))
  have h3 : ∀ z ∈ ball (chartAt ℂ s s) (2 * r), (u + F) ((chartAt ℂ s).symm z) +
      latticeForm τ (fun k => η k s) (fun k => H k z) = -(z - chartAt ℂ s s)⁻¹ + F' z :=
    fun z hz => by
      have h4 := hu.eq_pole z hz
      rw [neg_div, one_div] at h4
      rw [← h4, ← add_assoc]
      rfl
  refine ⟨F', Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_,
    mem_nhdsWithin_of_mem_nhds (h2.mono fun z hz => h3 z hz.1)⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2.eventually_nhds,
      mem_nhdsWithin_of_mem_nhds hH] with z hz hz2 hzH
    have h4 := (h1 s H z hz2.self_of_nhds.2 (fun h5 => hz ((chartAt ℂ s).symm.injOn
      hz2.self_of_nhds.2 (mem_chart_target ℂ s) (h5.trans (hs s).symm))) hzH).differentiableAt
    have h5 : DifferentiableAt ℂ (fun z => (z - chartAt ℂ s s)⁻¹) z :=
      (differentiableAt_id.sub_const _).inv (sub_ne_zero.2 hz)
    refine (h4.add h5).congr_of_eventuallyEq ?_
    filter_upwards [hz2] with w hw
    have h6 := h3 w hw.1
    simp only [Pi.add_apply] at h6 ⊢
    rw [h6]
    ring
  · exact (hu.smooth.continuous.continuousAt.comp
      ((chartAt ℂ s).continuousAt_symm (mem_chart_target ℂ s))).add
        (hc.continuousAt.comp (continuousAt_pi.2 fun k => (hH.self_of_nhds k).continuousAt))

end TopologicalRecursion

end
