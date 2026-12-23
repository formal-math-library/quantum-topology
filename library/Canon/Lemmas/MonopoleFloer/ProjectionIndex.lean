/-
The index of an evolution equation with finitely many moving eigenvalues.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GapFamily
import Canon.Lemmas.SpectralFlow.RegularScale.GradedEquation
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.BoundedTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Growth

/-!
# The index of an equation with moving eigenvalues

Let the operator in the equation `x' - A x + Q x = 0` have no kernel, and let finitely many of its
eigenvalues, all equal to `-δ`, move to `δ` as the time grows.  Then the index of the equation over
the cylinder is the number of these eigenvalues.

## Main result

* `FurtherProofs.InstantonKnot.index_evolution_eq`: the index.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (RegularOperator SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Gap

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T Q : End ℝ S}

/-- A regular operator without kernel has no imaginary eigenvalue. -/
private theorem eq_zero_of_isWeakEigenvector {C : End ℝ S} (hC : RegularOperator C)
    (h0 : ∀ v, C v = 0 → v = 0) {τ : ℝ} {x y : Completion S} (h : IsWeakEigenvector C 0 τ x y) :
    x = 0 ∧ y = 0 := by
  obtain ⟨ι, b, e, lam, hb, he, -⟩ := exists_eigenBasis hC
  have hl (k : ι) : lam k ≠ 0 := fun h1 => b.orthonormal.ne_zero k (by
    rw [← hb, h0 (e k) (by rw [he, h1, zero_smul]), Completion.coe_zero])
  have h1 (k : ι) : ⟪b k, x⟫ = 0 ∧ ⟪b k, y⟫ = 0 := by
    obtain ⟨h2, h3⟩ := h (e k)
    simp only [he, Completion.coe_smul, inner_smul_right, hb, zero_mul, real_inner_comm (b k)]
      at h2 h3
    have h4 : lam k ^ 2 + τ ^ 2 ≠ 0 := by have := sq_pos_of_ne_zero (hl k); positivity
    exact ⟨(mul_eq_zero.1 (show (lam k ^ 2 + τ ^ 2) * ⟪b k, x⟫ = 0 by
      linear_combination lam k * h2 - τ * h3)).resolve_left h4,
      (mul_eq_zero.1 (show (lam k ^ 2 + τ ^ 2) * ⟪b k, y⟫ = 0 by
      linear_combination lam k * h3 + τ * h2)).resolve_left h4⟩
  have h2 {x : Completion S} (h : ∀ k, ⟪b k, x⟫ = 0) : x = 0 := b.repr.injective (by
    rw [map_zero]
    exact lp.ext (funext fun k => (b.repr_apply_apply x k).trans (h k)))
  exact ⟨h2 fun k => (h1 k).1, h2 fun k => (h1 k).2⟩

/-- **Injective symmetric operators** have a gap. -/
private theorem hasGap_zero {hT : SolvableOperator T} (hc : HasSmoothCore hT)
    (hQ : IsBoundedTerm hT Q) (hQs : Q.IsSymmetric) (h0 : ∀ v, T v = Q v → v = 0)
    {B : Completion S →L[ℝ] Completion S} (hB : ∀ v : S, B v = Q v) : HasGap T 0 B := by
  refine hasGap_of_inner_eq hB hQs fun m τ x y hm h => ?_
  obtain rfl : m = 0 := abs_nonpos_iff.1 hm
  have h1 : RegularOperator (-T + Q) := by
    have h2 := (hQ.neg.solvableOperator_add hc fun v w => by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hQs]
      ).toRegularOperator.neg
    rwa [neg_add, neg_neg] at h2
  exact eq_zero_of_isWeakEigenvector h1 (fun v hv => h0 v (by
    rw [LinearMap.add_apply, LinearMap.neg_apply] at hv
    exact (neg_add_eq_zero.1 hv))) h

section Term

variable {A Q : End ℝ S} {k : ℕ} {v : Fin k → S} {δ : ℝ}
  {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} (hB : ∀ t (w : S), B t w =
    (Q w + (2 * δ * Real.smoothTransition t) • ∑ i, ⟪v i, w⟫ • v i : S))

include hB

/-- The term on the completion. -/
private theorem apply_eq_add (t : ℝ) (x : Completion S) : B t x = B 0 x +
    (2 * δ * Real.smoothTransition t) • ∑ i, ⟪(v i : Completion S), x⟫ • (v i : Completion S) := by
  have h1 : Continuous fun x : Completion S =>
      ∑ i, ⟪(v i : Completion S), x⟫ • (v i : Completion S) :=
    continuous_finsetSum _ fun i _ => by fun_prop
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (B t).continuous ((B 0).continuous.add (h1.fun_const_smul _))
  | ih w =>
    have h1 : ((∑ i, ⟪v i, w⟫ • v i : S) : Completion S) =
        ∑ i, ⟪(v i : Completion S), (w : Completion S)⟫ • (v i : Completion S) :=
      (map_sum toCompletion _ _).trans (by simp [Completion.inner_coe])
    rw [hB, hB, Real.smoothTransition.zero, mul_zero, zero_smul, add_zero, Completion.coe_add,
      Completion.coe_smul, h1]

/-- The term at time zero is symmetric. -/
private theorem inner_apply_zero (hQs : Q.IsSymmetric) (x y : Completion S) :
    ⟪B 0 x, y⟫ = ⟪x, B 0 y⟫ := by
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v w => simp [hB, Completion.inner_coe, hQs v w]

/-- The term has gaps at both ends. -/
private theorem hasGap_ends {hA : SolvableOperator A} (hc : HasSmoothCore hA)
    (hQ : IsBoundedTerm hA Q) (hQs : Q.IsSymmetric) (h0 : Function.Injective (A - Q))
    (hv : Orthonormal ℝ v) (hδ : 0 < δ) (hvQ : ∀ i, (A - Q) (v i) = δ • v i) :
    HasGap A 0 (B 0) ∧ HasGap A 0 (B 1) := by
  set P : End ℝ S := ∑ i, SolvableOperator.lineProjection (v i) with hP
  have hP' (w : S) : P w = ∑ i, ⟪v i, w⟫ • v i := by
    simp [hP, SolvableOperator.lineProjection_apply, hv.1]
  have hPb (s : Finset (Fin k)) :
      IsBoundedTerm hA (∑ i ∈ s, SolvableOperator.lineProjection (v i)) := by
    have h1 (e : S) : IsBoundedTerm hA (SolvableOperator.lineProjection e) :=
      ⟨hA.isScaleBounded_lineProjection e 0, 0, fun n _ => hA.isScaleBounded_lineProjection e n⟩
    induction s using Finset.induction with
    | empty => simpa using (h1 0).smul 0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h1 _).add ih
  have hPs : P.IsSymmetric := fun x y => by
    simp only [hP', sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm x, mul_comm]
  refine ⟨hasGap_zero hc hQ hQs (fun v hv => h0 (by
    rw [map_zero, LinearMap.sub_apply, hv, sub_self])) fun w => by simp [hB],
    hasGap_zero hc (hQ.add ((hPb Finset.univ).smul (2 * δ))) (hQs.add fun x y => by
      rw [← hP, LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left,
        real_inner_smul_right, hPs]) (fun w hw => ?_) fun w => by simp [hB, ← hP, hP']⟩
  rw [← hP, LinearMap.add_apply, LinearMap.smul_apply, ← sub_eq_iff_eq_add',
    ← LinearMap.sub_apply] at hw
  have h1 (i : Fin k) : ⟪v i, w⟫ = 0 := by
    have h2 := (hA.isSymmetric.sub hQs) (v i) w
    have h3 : P (v i) = v i := by simp [hP', orthonormal_iff_ite.1 hv]
    rw [hvQ, hw, real_inner_smul_left, real_inner_smul_right, ← hPs, h3] at h2
    nlinarith
  exact h0 (hw.trans (by simp [hP', h1]))

end Term

end Gap

section Growth

/-- The solutions of `x' = (δ - 2 δ χ) x` decay at both ends. -/
private theorem exists_growth {δ : ℝ} (hδ : 0 < δ) : ∃ E : ℝ → ℝ, (∀ t, 0 < E t) ∧ E 0 = 1 ∧
    (∀ t, HasDerivAt E ((δ - 2 * δ * Real.smoothTransition t) * E t) t) ∧ MemLp E 2 volume := by
  have hc : Continuous Real.smoothTransition := Real.smoothTransition.continuous
  set χ := Real.smoothTransition
  set s : ℝ → ℝ := fun t => ∫ r in 0..t, χ r with hs
  have hd (t : ℝ) : HasDerivAt s (χ t) t := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hd' (t : ℝ) : HasDerivAt (fun t => Real.exp (δ * t - 2 * δ * s t))
      ((δ - 2 * δ * χ t) * Real.exp (δ * t - 2 * δ * s t)) t := by
    have h1 := ((hasDerivAt_const_mul δ).fun_sub ((hd t).const_mul (2 * δ))).exp
    exact h1.congr_deriv (mul_comm _ _)
  have hcE : Continuous fun t => Real.exp (δ * t - 2 * δ * s t) :=
    continuous_iff_continuousAt.2 fun t => (hd' t).continuousAt
  refine ⟨_, fun t => Real.exp_pos _, by simp [hs], hd', ?_⟩
  have h1 (t : ℝ) : t ≤ 0 → s t = 0 := fun ht =>
    (intervalIntegral.integral_congr (g := fun _ => 0) fun r hr => by
      rw [uIcc_of_ge ht] at hr
      exact Real.smoothTransition.zero_of_nonpos hr.2).trans (by simp)
  have h2 (t : ℝ) (ht : 0 ≤ t) : t - 1 ≤ s t := by
    rcases le_total t 1 with h | h
    · exact (sub_nonpos.2 h).trans
        (intervalIntegral.integral_nonneg ht fun r _ => Real.smoothTransition.nonneg r)
    · have h3 : s t = (∫ r in 0..1, χ r) + ∫ r in 1..t, χ r :=
        (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _)).symm
      have h4 : ∫ r in 1..t, χ r = t - 1 :=
        (intervalIntegral.integral_congr (g := fun _ => 1) fun r hr => by
          rw [uIcc_of_le h] at hr
          exact Real.smoothTransition.one_of_one_le hr.1).trans (by simp)
      have h5 : 0 ≤ ∫ r in 0..1, χ r := intervalIntegral.integral_nonneg zero_le_one
        fun r _ => Real.smoothTransition.nonneg r
      linarith
  have h3 (t : ℝ) : Real.exp (δ * t - 2 * δ * s t) ≤ Real.exp (2 * δ) * Real.exp (-δ * |t|) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rcases le_total t 0 with h | h
    · rw [h1 t h, abs_of_nonpos h]
      linarith
    · rw [abs_of_nonneg h]
      nlinarith [h2 t h]
  refine (memLp_two_iff_integrable_sq hcE.aestronglyMeasurable).2
    (((integrable_exp_neg_abs_time (δ := 2 * δ) (by positivity)).const_mul
      (Real.exp (2 * δ) ^ 2)).mono' (hcE.pow 2).aestronglyMeasurable (.of_forall fun t => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le (h3 t) 2).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul (-δ * |t|)]
  congr 2
  push_cast
  ring

end Growth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [Nonempty N] [MeasurableSpace N] [BorelSpace N] {n : ℕ}
  {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
  (hβ : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)

section Sections

variable (hsym : (-hβ.operator).IsSymmetric)
  {B : ℝ →ᵇ (Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}

include hs hcl hsym

omit [Nonempty N] in
/-- Multiples of an eigenvector which solve an equation for functions. -/
private theorem exists_jet_smul {w : SmoothSection F} {a : ℝ → ℝ}
    (ha : ∀ t, B t w = ((-hβ.operator) w - a t • w : SmoothSection F)) {φ f : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (a t * φ t + f t) t) (hφ2 : MemLp φ 2 volume) (hf : Continuous f)
    (hf2 : MemLp f 2 volume) :
    ∃ J : F.cylinder.jets, (∀ t, F.slicePath J t = φ t • (w : Completion (SmoothSection F))) ∧
      F.sliceEquiv (F.evolution β B J) =ᵐ[volume]
        fun t => f t • (w : Completion (SmoothSection F)) := by
  have h1 {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
      MemLp (fun t => f t • (w : Completion (SmoothSection F))) 2 volume :=
    (ContinuousLinearMap.toSpanSingleton ℝ (w : Completion (SmoothSection F))).comp_memLp' hf
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  obtain ⟨J, hJ, hJ'⟩ := (hβ.isTimeOperator hs hcl).exists_jet_of_isWeak (B := B)
    (f := fun t => f t • (w : Completion (SmoothSection F)))
    (x := fun t => φ t • (w : Completion (SmoothSection F)))
    (by fun_prop) (h1 hf2) (by fun_prop) (h1 hφ2) fun v t => by
      simp only [real_inner_smul_left, map_smul, ha, toCompletion_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, inner_neg_right, Completion.inner_coe, inner_sub_left]
      refine ((hφ t).mul_const _).congr_deriv ?_
      have h2 := hsym w v
      simp only [LinearMap.neg_apply, inner_neg_right] at h2
      rw [h2]
      ring
  exact ⟨J, congrFun hJ, hJ'⟩

omit [Nonempty N] in
/-- Solutions grow in the direction of a moving eigenvector. -/
private theorem inner_slicePath_eq {w : SmoothSection F} {E a : ℝ → ℝ} (hE : ∀ t, 0 < E t)
    (hE0 : E 0 = 1) (hEd : ∀ t, HasDerivAt E (a t * E t) t)
    (hBs : ∀ t x y, ⟪B t x, y⟫ = ⟪x, B t y⟫)
    (ha : ∀ t, B t w = ((-hβ.operator) w - a t • w : SmoothSection F)) {J : F.cylinder.jets}
    (hJ : F.evolution β B J = 0) (t : ℝ) :
    ⟪(w : Completion (SmoothSection F)), F.slicePath J t⟫ =
      E t * ⟪(w : Completion (SmoothSection F)), F.slicePath J 0⟫ := by
  have h1 := (hβ.isTimeOperator hs hcl).isWeak hsym (B := B) (J := J) (f := fun _ => 0)
    continuous_const (by
      change ⇑(F.sliceEquiv (F.evolution β B J)) =ᵐ[volume] _
      rw [hJ, map_zero]
      exact Lp.coeFn_zero _ _ _) w
  have h2 (t : ℝ) : HasDerivAt (fun t => (E t)⁻¹ * ⟪F.slicePath J t, toCompletion w⟫) 0 t := by
    refine (((hEd t).inv (hE t).ne').mul (h1 t)).congr_deriv ?_
    have h3 := (hE t).ne'
    rw [hBs, toCompletion_apply, ha, inner_zero_left, Completion.coe_sub, Completion.coe_smul,
      inner_sub_right, inner_smul_right, LinearMap.neg_apply, LinearMap.comp_apply,
      toCompletion_apply, inner_neg_right, Pi.inv_apply]
    field_simp
    ring
  have h3 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv)
    t 0
  rw [hE0, inv_one, one_mul, inv_mul_eq_iff_eq_mul₀ (hE t).ne'] at h3
  rwa [real_inner_comm, real_inner_comm (F.slicePath J 0)]

omit [Nonempty N] in
/-- **The index** for a term with moving eigenvalues. -/
private theorem index_eq {k : ℕ} {w : Fin k → SmoothSection F} (hw : Orthonormal ℝ w) {δ : ℝ}
    (hδ : 0 < δ) {B₀ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hB₀ : ∀ i, B₀ (w i) = ((-hβ.operator) (w i) - δ • w i : SmoothSection F))
    (hB₀s : ∀ x y, ⟪B₀ x, y⟫ = ⟪x, B₀ y⟫) (hB : ∀ t x, B t x = B₀ x +
      (2 * δ * Real.smoothTransition t) • ∑ i, ⟪(w i : Completion (SmoothSection F)), x⟫ •
        (w i : Completion (SmoothSection F)))
    (h₀ : (F.evolution β (.const ℝ B₀)).IsInvertible) (hF : (F.evolution β B).IsFredholm) :
    (F.evolution β B).toLinearMap.index = k := by
  obtain ⟨E, hE, hE0, hEd, hE2⟩ := exists_growth hδ
  set D := F.evolution β B with hD
  set D₀ := F.evolution β (.const ℝ B₀) with hD₀
  have hww (i j : Fin k) : ⟪(w i : Completion (SmoothSection F)), w j⟫ = if i = j then 1 else 0 :=
    (Completion.inner_coe _ _).trans (orthonormal_iff_ite.1 hw i j)
  have ha (i : Fin k) (t : ℝ) : B t (w i) = ((-hβ.operator) (w i) -
      (δ - 2 * δ * Real.smoothTransition t) • w i : SmoothSection F) := by
    simp only [hB, hB₀, hww, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Completion.coe_sub, Completion.coe_smul]
    module
  set Λ : Fin k → Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp V 2 T.cylinder.volume := fun i =>
    (F.sliceEquiv.symm.toContinuousLinearEquiv : _ →L[ℝ] _) ∘L (ContinuousLinearMap.toSpanSingleton
      ℝ (w i : Completion (SmoothSection F))).compLpL 2 volume
  have hΛ (i : Fin k) (f : Lp ℝ 2 (volume : Measure ℝ)) : F.sliceEquiv (Λ i f) =ᵐ[volume]
      fun t => f t • (w i : Completion (SmoothSection F)) := by
    have h1 : F.sliceEquiv (Λ i f) = (ContinuousLinearMap.toSpanSingleton ℝ
      (w i : Completion (SmoothSection F))).compLp f := F.sliceEquiv.apply_symm_apply _
    rw [h1]
    exact ContinuousLinearMap.coeFn_compLp _ f
  have h1 (i : Fin k) (f : Lp ℝ 2 (volume : Measure ℝ)) : Λ i f ∈ D.range := by
    refine (hF.isClosed_range.preimage (Λ i).continuous).closure_subset_iff.2 ?_
      (Lp.dense_hasCompactSupport_contDiff (by simp) f)
    rintro f ⟨g, hfg, hg, hg'⟩
    have hEc : Continuous E := continuous_iff_continuousAt.2 fun t => (hEd t).continuousAt
    have hc : Continuous fun t => (E t)⁻¹ * g t :=
      (hEc.inv₀ fun t => (hE t).ne').mul hg'.continuous
    have hi : Integrable fun t => (E t)⁻¹ * g t := hc.integrable_of_hasCompactSupport hg.mul_left
    have hd (t : ℝ) := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
    obtain ⟨J, -, hJ⟩ := exists_jet_smul hβ hs hcl hsym (ha i)
      (φ := fun t => E t * ∫ s in 0..t, (E s)⁻¹ * g s) (f := g) (fun t => by
        refine ((hEd t).mul (hd t)).congr_deriv ?_
        rw [mul_inv_cancel_left₀ (hE t).ne']
        ring) (hE2.of_le_mul (c := ∫ s, ‖(E s)⁻¹ * g s‖) (hEc.mul (continuous_iff_continuousAt.2
          fun t => (hd t).continuousAt)).aestronglyMeasurable (.of_forall fun t => by
            rw [norm_mul, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
              (setIntegral_le_integral hi.norm (.of_forall fun s => norm_nonneg _))))
      hg'.continuous (hg'.continuous.memLp_of_hasCompactSupport hg)
    refine ⟨J, F.sliceEquiv.injective (Lp.ext (hJ.trans ?_))⟩
    filter_upwards [hΛ i f, hfg] with t h1 h2
    rw [h1, h2]
  have h2 (J : F.cylinder.jets) (i : Fin k) : MemLp (fun t => 2 * δ * Real.smoothTransition t *
      ⟪(w i : Completion (SmoothSection F)), F.slicePath J t⟫) 2 volume := by
    have h1 : MemLp (F.slicePath J) 2 volume :=
      (Lp.memLp _).ae_eq (MetricBundle.coeFn_sliceEquiv_jetValue J)
    refine h1.of_le_mul (c := 2 * δ * ‖w i‖) ?_ (.of_forall fun t => ?_)
    · exact ((continuous_const.mul Real.smoothTransition.continuous).mul
        (continuous_const.inner (F.slicePath J).continuous)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t),
        Real.norm_of_nonneg (mul_pos two_pos hδ).le, mul_assoc, mul_assoc (2 * δ)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_pos two_pos hδ).le
      refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans ?_
      exact (norm_inner_le_norm _ _).trans_eq (by rw [Completion.norm_coe])
  have h3 (J : F.cylinder.jets) : D J = D₀ J + ∑ i, Λ i (h2 J i).toLp := by
    have h4 : D J - D₀ J = F.sliceTerm (B - .const ℝ B₀) (F.cylinder.jetValue J) := by
      simp [hD, hD₀, MetricBundle.evolution]
    refine (sub_eq_iff_eq_add'.1 h4).trans (congrArg _ (F.sliceEquiv.injective (Lp.ext ?_)))
    have h5 := MetricBundle.coeFn_sliceEquiv_sliceTerm (B - .const ℝ B₀) (F.cylinder.jetValue J)
    have h6 : F.sliceEquiv (∑ i, Λ i (h2 J i).toLp) =ᵐ[volume] fun t => ∑ i,
        (2 * δ * Real.smoothTransition t * ⟪(w i : Completion (SmoothSection F)),
          F.slicePath J t⟫) • (w i : Completion (SmoothSection F)) := by
      rw [map_sum]
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i => F.sliceEquiv (Λ i (h2 J i).toLp),
        ae_all_iff.2 fun i => hΛ i (h2 J i).toLp, ae_all_iff.2 fun i => (h2 J i).coeFn_toLp]
        with t h6 h7 h8
      exact h6.trans (Finset.sum_congr rfl fun i _ => by rw [h7, h8])
    filter_upwards [h5, h6, MetricBundle.coeFn_sliceEquiv_jetValue J] with t h5 h6 h7
    rw [h5, h6, h7]
    simp [hB, Finset.smul_sum, smul_smul]
  have hsurj : Function.Surjective D := fun y => by
    obtain ⟨J, rfl⟩ := h₀.surjective y
    have h4 : D₀ J = D J - ∑ i, Λ i (h2 J i).toLp := eq_sub_of_add_eq (h3 J).symm
    exact h4 ▸ D.range.sub_mem ⟨J, rfl⟩ (Submodule.sum_mem _ fun i _ => h1 i _)
  have hBs (t : ℝ) (x y : Completion (SmoothSection F)) : ⟪B t x, y⟫ = ⟪x, B t y⟫ := by
    rw [hB, hB, inner_add_left, inner_add_right, hB₀s, real_inner_smul_left, real_inner_smul_right,
      sum_inner, inner_sum]
    refine congrArg (_ + _ * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x, mul_comm]
  have h4 (J : F.cylinder.jets) (hJ : D J = 0) (i : Fin k) (t : ℝ) :
      ⟪(w i : Completion (SmoothSection F)), F.slicePath J t⟫ =
        E t * ⟪(w i : Completion (SmoothSection F)), F.slicePath J 0⟫ :=
    inner_slicePath_eq hβ hs hcl hsym hE hE0 hEd hBs (ha i) hJ t
  let ev : D.ker →ₗ[ℝ] Fin k → ℝ := LinearMap.pi fun i =>
    (innerSL ℝ (w i : Completion (SmoothSection F)) ∘L
      BoundedContinuousFunction.evalCLM ℝ (0 : ℝ) ∘L F.slicePath).toLinearMap ∘ₗ D.ker.subtype
  have hev (J : D.ker) (i : Fin k) : ev J i =
      ⟪(w i : Completion (SmoothSection F)), F.slicePath J.1 0⟫ := rfl
  have hinj : Function.Injective ev := (injective_iff_map_eq_zero ev).2 fun J hJ => by
    have h5 (i : Fin k) : (h2 J.1 i).toLp = 0 := Lp.ext ((h2 J.1 i).coeFn_toLp.trans
      ((EventuallyEq.of_eq (funext fun t => by
        rw [h4 J.1 J.2, ← hev, hJ]
        simp)).trans (Lp.coeFn_zero _ _ _).symm))
    have h6 := h3 J.1
    simp only [h5, map_zero, Finset.sum_const_zero, add_zero] at h6
    exact Subtype.ext (h₀.injective (h6.symm.trans (J.2.trans (map_zero D₀).symm)))
  have hsurj' : Function.Surjective ev := fun c => by
    choose J hJ hJ' using fun i => exists_jet_smul hβ hs hcl hsym (ha i) (φ := E) (f := fun _ => 0)
      (fun t => (hEd t).congr_deriv (add_zero _).symm) hE2 continuous_const MemLp.zero
    have h5 (i : Fin k) : J i ∈ D.ker := F.sliceEquiv.injective (Lp.ext ((hJ' i).trans (by
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero (E := Completion (SmoothSection F)) (p := 2)
        (μ := (volume : Measure ℝ))] with t ht
      rw [ht, zero_smul, Pi.zero_apply])))
    refine ⟨∑ i, c i • ⟨J i, h5 i⟩, funext fun j => ?_⟩
    simp [hev, hJ, hE0, inner_sum, inner_smul_right, hww]
  rw [LinearMap.index_of_surjective (f := D.toLinearMap) hsurj,
    (LinearEquiv.ofBijective ev ⟨hinj, hsurj'⟩).finrank_eq, finrank_fin_fun]

end Sections

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {U : S ≃ₗᵢ[ℝ] SmoothSection F}
  {A : End ℝ S} {hA : SolvableOperator A} (hc : HasSmoothCore hA)
  (hβA : ∀ v, (-hβ.operator) (U v) = U (A v))

include hβ hs hcl hc hβA

/-- **The index of an equation with moving eigenvalues.** -/
theorem index_evolution_eq {Q : End ℝ S} (hQ : IsBoundedTerm hA Q) (hQs : Q.IsSymmetric)
    (h0 : Function.Injective (A - Q)) {k : ℕ} {v : Fin k → S} (hv : Orthonormal ℝ v) {δ : ℝ}
    (hδ : 0 < δ) (hvQ : ∀ i, (A - Q) (v i) = δ • v i)
    {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} (hB : ∀ t (w : S), B t w =
      (Q w + (2 * δ * Real.smoothTransition t) • ∑ i, ⟪v i, w⟫ • v i : S)) :
    (F.evolution β (weightedTerm U (hasRates_mul 0) B)).IsFredholm ∧
      (F.evolution β (weightedTerm U (hasRates_mul 0) B)).toLinearMap.index = k := by
  have hBt {s t : ℝ} (h : Real.smoothTransition s = Real.smoothTransition t) : B s = B t :=
    ContinuousLinearMap.ext fun x => by rw [apply_eq_add hB s, apply_eq_add hB t, h]
  obtain ⟨h₀, h₁⟩ := hasGap_ends hB hc hQ hQs h0 hv hδ hvQ
  have hF := h₀.isFredholm_evolution hβ hs hcl hβA h₁ hA.toRegularOperator (B := B) (δ := 0)
    (tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun t ht => hBt (by
      rw [Real.smoothTransition.zero_of_nonpos ht, Real.smoothTransition.zero])))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun t ht => hBt (by
      rw [Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.one]))) (by simp)
  refine ⟨hF, index_eq hβ hs hcl (fun v w => ?_) (hv.comp_linearIsometryEquiv U) hδ
    (B₀ := termCongr U (B 0)) (fun i => ?_) (fun x y => ?_) (fun t x => ?_) ?_ hF⟩
  · obtain ⟨v, rfl⟩ := U.surjective v
    obtain ⟨w, rfl⟩ := U.surjective w
    rw [hβA, hβA, U.inner_map_map, U.inner_map_map]
    exact hA.isSymmetric v w
  · rw [Function.comp_apply, hβA, ← map_smul, ← map_sub, ← hvQ, ← completionCongr_coe,
      termCongr_apply, hB, ← completionCongr_coe]
    simp
  · obtain ⟨x, rfl⟩ := (completionCongr U).surjective x
    obtain ⟨y, rfl⟩ := (completionCongr U).surjective y
    rw [termCongr_apply, termCongr_apply, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.inner_map_map, inner_apply_zero hB hQs]
  · obtain ⟨x, rfl⟩ := (completionCongr U).surjective x
    rw [weightedTerm_hasRates_mul_apply, zero_smul, sub_zero, termCongr_apply, termCongr_apply,
      apply_eq_add hB t, map_add, map_smul, map_sum]
    simp only [map_smul, Function.comp_apply, ← completionCongr_coe,
      LinearIsometryEquiv.inner_map_map]
  · simpa using h₀.isInvertible_evolution_const hβ hs hcl hβA hA.toRegularOperator (δ := 0)
      (by simp)

end FurtherProofs.InstantonKnot
