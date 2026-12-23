import Canon.Lemmas.QuantumGroup.QuantumAffine.ContourStep.LogDerivative
import Canon.Lemmas.QuantumGroup.QuantumAffine.ContourStep.ScaledIntegral

/-!
# Logarithms of matrices of functions

A matrix of functions with commuting invertible values on an open set star-shaped about `0`, with
the value `1` at `0`, has there exactly one logarithm that vanishes at `0`.

## Main definitions

* `QuantumGroup.QuantumAffine.ContourStep.IsLogarithm U M H`: `H` is this logarithm of `M` on `U`.

## Main results

* `QuantumGroup.QuantumAffine.ContourStep.exists_isLogarithm`
* `QuantumGroup.QuantumAffine.ContourStep.IsLogarithm.eqOn`
-/

noncomputable section

open Filter Topology Matrix Checks.PathResidues

namespace QuantumGroup.QuantumAffine.ContourStep

variable {m : Type*} [Fintype m] [DecidableEq m] {U : Set ℂ} {M H : ℂ → Matrix m m ℂ} {z : ℂ}

/-- The functions `H` are a logarithm of `M` on the set, and vanish at `0`. -/
structure IsLogarithm (U : Set ℂ) (M H : ℂ → Matrix m m ℂ) : Prop where
  /-- The entries are holomorphic. -/
  analyticAt (z : ℂ) (hz : z ∈ U) (s t : m) : AnalyticAt ℂ (fun w => H w s t) z
  /-- The value at `0`. -/
  map_zero : H 0 = 0
  /-- The exponential. -/
  exp_eq (z : ℂ) (hz : z ∈ U) : NormedSpace.exp (H z) = M z

open scoped Matrix.Norms.Operator

/-- A matrix of functions is the sum of its entries. -/
theorem eq_sum_entries {X : Type*} (M : X → Matrix m m ℂ) :
    M = fun w => ∑ s, ∑ t, M w s t • single s t 1 :=
  funext fun w => (matrix_eq_sum_single (M w)).trans (by simp)

/-- A matrix of analytic functions is analytic. -/
theorem analyticAt_of_entries (h : ∀ s t, AnalyticAt ℂ (fun w => M w s t) z) :
    AnalyticAt ℂ M z := by
  rw [eq_sum_entries M]
  exact Finset.analyticAt_fun_sum _ fun s _ => Finset.analyticAt_fun_sum _ fun t _ =>
    (h s t).fun_smul analyticAt_const

/-- The sum of a series of matrices, from those of the entries. -/
theorem hasSum_of_entries {f : ℕ → Matrix m m ℂ} {x : Matrix m m ℂ}
    (h : ∀ s t, HasSum (fun k => f k s t) (x s t)) : HasSum f x := by
  rw [eq_sum_entries f, congrFun (eq_sum_entries fun _ : Unit => x) ()]
  exact hasSum_sum fun s _ => hasSum_sum fun t _ => (h s t).smul_const _

/-- The derivative of a matrix of functions, from those of the entries. -/
theorem hasDerivAt_of_entries {M' : Matrix m m ℂ}
    (h : ∀ s t, HasDerivAt (fun w => M w s t) (M' s t) z) : HasDerivAt M M' z := by
  rw [eq_sum_entries M]
  exact (HasDerivAt.fun_sum fun s _ => HasDerivAt.fun_sum fun t _ =>
    (h s t).smul_const _).congr_deriv (congrFun (eq_sum_entries fun _ => M') z).symm

/-- **Logarithms are unique.** -/
theorem IsLogarithm.eqOn (hstar : StarConvex ℝ 0 U) (h0 : 0 ∈ U)
    {H' : ℂ → Matrix m m ℂ} (h : IsLogarithm U M H) (h' : IsLogarithm U M H') (hU : IsOpen U) :
    Set.EqOn H H' U := by
  have ha : ∀ {K}, IsLogarithm U M K → AnalyticOnNhd ℂ K U := fun hK z hz =>
    analyticAt_of_entries (hK.analyticAt z hz)
  have ht : ∀ {K}, IsLogarithm U M K → Tendsto K (𝓝 0) (𝓝 0) := fun {K} hK => by
    have := (ha hK 0 h0).continuousAt.tendsto
    rwa [hK.map_zero] at this
  refine (ha h).eqOn_of_preconnected_of_eventuallyEq (ha h')
    (hstar.isPathConnected h0).isConnected.isPreconnected h0
    (eventuallyEq_of_exp (ht h) (ht h') ?_)
  filter_upwards [hU.mem_nhds h0] with w hw
  exact (h.exp_eq w hw).trans (h'.exp_eq w hw).symm

/-- **Existence of the logarithm**, with its derivative. -/
theorem exists_isLogarithm (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (h0 : 0 ∈ U)
    (hM : ∀ z ∈ U, ∀ s t, AnalyticAt ℂ (fun w => M w s t) z) (hunit : ∀ z ∈ U, IsUnit (M z))
    (hc : ∀ z ∈ U, ∀ w ∈ U, Commute (M z) (M w)) (h1 : M 0 = 1) :
    ∃ H, IsLogarithm U M H ∧ (∀ z ∈ U, ∀ w ∈ U, Commute (H z) (H w)) ∧
      ∀ z ∈ U, ∀ s t, HasDerivAt (fun w => H w s t) (matrixLogDeriv M z s t) z := by
  have hpre : IsPreconnected U := (hstar.isPathConnected h0).isConnected.isPreconnected
  -- a curve of matrices commutes with the same matrices as its derivative
  have hconst : ∀ {G : ℂ → Matrix m m ℂ} {G' : ℂ → Matrix m m ℂ} {B : Matrix m m ℂ},
      (∀ z ∈ U, HasDerivAt G (G' z) z) → (∀ z ∈ U, Commute (G' z) B) → Commute (G 0) B →
      ∀ z ∈ U, Commute (G z) B := fun {G G' B} hG hG' hG0 z hz => by
    have hd : ∀ z ∈ U, HasDerivAt (fun w => G w * B - B * G w) 0 z := fun z hz =>
      (((hG z hz).mul_const B).sub ((hG z hz).const_mul B)).congr_deriv (sub_eq_zero.2 (hG' z hz))
    have h := hU.is_const_of_deriv_eq_zero hpre
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hz h0
    exact sub_eq_zero.1 (h.trans (sub_eq_zero.2 hG0))
  have hderiv : ∀ {G : ℂ → Matrix m m ℂ} {G' B : Matrix m m ℂ} {z : ℂ}, z ∈ U →
      HasDerivAt G G' z → (∀ w ∈ U, Commute (G w) B) → Commute G' B :=
    fun {G G' B z} hz hG hB => by
    refine sub_eq_zero.1 (((hG.mul_const B).sub (hG.const_mul B)).unique
      ((hasDerivAt_const z (0 : Matrix m m ℂ)).congr_of_eventuallyEq ?_))
    filter_upwards [hU.mem_nhds hz] with w hw
    exact sub_eq_zero.2 (hB w hw)
  set L := matrixLogDeriv M
  set D : ℂ → Matrix m m ℂ := fun z => .of fun s t => deriv (fun y => M y s t) z
  have hD : ∀ z ∈ U, HasDerivAt M (D z) z := fun z hz =>
    hasDerivAt_of_entries fun s t => (hM z hz s t).differentiableAt.hasDerivAt
  have hDM : ∀ z ∈ U, ∀ w ∈ U, Commute (D z) (M w) := fun z hz w hw =>
    hderiv hz (hD z hz) fun u hu => hc u hu w hw
  have hDD : ∀ z ∈ U, ∀ w ∈ U, Commute (D z) (D w) := fun z hz w hw =>
    hderiv hz (hD z hz) fun u hu => (hDM w hw u hu).symm
  have hinv : ∀ z ∈ U, ∀ {B : Matrix m m ℂ}, Commute (M z) B → Commute (M z)⁻¹ B :=
    fun z hz B hB => by
      obtain ⟨u, hu⟩ := hunit z hz
      rw [← hu] at hB ⊢
      rw [← coe_units_inv]
      exact hB.units_inv_left
  have hLc : ∀ z ∈ U, ∀ w ∈ U, Commute (L z) (L w) := fun z hz w hw =>
    .mul_left (.mul_right (hinv z hz (hinv w hw (hc w hw z hz)).symm)
      (hinv z hz (hDM w hw z hz).symm)) (.mul_right (hinv w hw (hDM z hz w hw).symm).symm
        (hDD z hz w hw))
  set H : ℂ → Matrix m m ℂ := fun w => .of fun s t =>
    w * ∫ᶜ z in Path.segment 0 1, form (fun z => L (w * z) s t) z
  have hH : ∀ z ∈ U, ∀ s t, HasDerivAt (fun w => H w s t) (L z s t) z := fun z hz s t =>
    hasDerivAt_mul_curveIntegral_segment fun y hy =>
      analyticAt_matrixLogDeriv (hM y (hstar.segment_subset hz hy))
        (hunit y (hstar.segment_subset hz hy)) s t
  have hH0 : H 0 = 0 := by
    ext s t
    simp [H]
  have hH' : ∀ z ∈ U, HasDerivAt H (L z) z := fun z hz => hasDerivAt_of_entries (hH z hz)
  have hHL : ∀ z ∈ U, ∀ w ∈ U, Commute (H z) (L w) := fun z hz w hw =>
    hconst hH' (fun u hu => hLc u hu w hw) (hH0 ▸ .zero_left _) z hz
  have hHc : ∀ z ∈ U, ∀ w ∈ U, Commute (H z) (H w) := fun z hz w hw =>
    hconst hH' (fun u hu => (hHL w hw u hu).symm) (hH0 ▸ .zero_left _) z hz
  refine ⟨H, ⟨fun z hz s t => ?_, hH0, fun z hz => ?_⟩, hHc, hH⟩
  · exact DifferentiableOn.analyticAt (s := U) (fun w hw =>
      (hH w hw s t).differentiableAt.differentiableWithinAt) (hU.mem_nhds hz)
  · let : NormedAlgebra ℚ (Matrix m m ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    have hd : ∀ z ∈ U, HasDerivAt (fun w => M w * NormedSpace.exp (-H w)) 0 z := fun z hz => by
      have h := (hD z hz).mul (hasDerivAt_exp_of_commute (hH' z hz).fun_neg (by
        filter_upwards [hU.mem_nhds hz] with w hw
        exact (hHc z hz w hw).neg_left.neg_right))
      have hML : M z * L z = D z :=
        mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (hunit z hz))
      have key : ∀ E, E * L z = L z * E → D z * E + M z * (E * -L z) = 0 := fun E hE => by
        rw [mul_neg, mul_neg, hE, ← mul_assoc, hML, add_neg_cancel]
      exact h.congr_deriv (key _ (hHL z hz z hz).neg_left.exp_left.eq)
    have h := hU.is_const_of_deriv_eq_zero hpre
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hz h0
    rw [h1, hH0, neg_zero, NormedSpace.exp_zero, one_mul] at h
    have h2 := NormedSpace.exp_add_of_commute (Commute.refl (H z)).neg_left
    rw [neg_add_cancel, NormedSpace.exp_zero] at h2
    exact (left_inv_eq_right_inv h h2.symm).symm

end QuantumGroup.QuantumAffine.ContourStep
