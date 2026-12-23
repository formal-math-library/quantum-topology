import Canon.Lemmas.QuantumGroup.GTL.InverseUnit
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PoleSet
import Canon.Lemmas.Checks.QuantumAffine.TensorContours
import Canon.Lemmas.QuantumGroup.QuantumAffine.ContourStep.CartanExpansion
import Canon.Lemmas.QuantumGroup.QuantumAffine.ContourStep.Logarithm

/-!
# The logarithms of the functions `Ψ_i`

Gautam and Toledano Laredo cut the plane along the rays that run from the poles of `Ψ_i` and of its
inverse away from `0`.  On the rest the function `Ψ_{i,0} Ψ_i(w)`, which is `1` at `0`, has exactly
one logarithm that vanishes at `0`.

## Main definitions

* `QuantumGroup.QuantumAffine.ContourStep.slitSet A`: the plane without the rays from the points of
  `A`.
* `QuantumGroup.QuantumAffine.ContourStep.psiPoles C q V i`: the poles of `Ψ_i` and of its inverse.

## Main results

* `QuantumGroup.QuantumAffine.ContourStep.exists_isLogarithm_psiField`
-/

noncomputable section

open Filter Topology Matrix

namespace QuantumGroup.QuantumAffine.ContourStep

/-- The plane without the rays from the points of the set away from `0`. -/
def slitSet (A : Set ℂ) : Set ℂ :=
  {w | ∀ a ∈ A, ∀ t : ℝ, 1 ≤ t → w ≠ t * a}

section Slit

variable {A : Set ℂ} (h0 : (0 : ℂ) ∉ A)
include h0

/-- The point `0` is on no ray. -/
theorem zero_mem_slitSet : (0 : ℂ) ∈ slitSet A := fun a ha t ht h => by
  rcases mul_eq_zero.1 h.symm with h | h
  · exact (zero_lt_one.trans_le ht).ne' (Complex.ofReal_eq_zero.1 h)
  · exact h0 (h ▸ ha)

omit h0 in
/-- The points of the set itself are on the rays. -/
theorem notMem_of_mem_slitSet {w : ℂ} (hw : w ∈ slitSet A) : w ∉ A := fun h =>
  hw w h 1 le_rfl (by simp)

/-- The set is star-shaped about `0`. -/
theorem starConvex_slitSet : StarConvex ℝ 0 (slitSet A) := by
  refine starConvex_zero_iff.2 fun w hw s hs hs1 a ha t ht h => ?_
  rcases hs.eq_or_lt with rfl | hs
  · exact zero_mem_slitSet h0 a ha t ht (by rw [← h, zero_smul])
  · refine hw a ha (t / s) ((one_le_div hs).2 (hs1.trans ht)) ?_
    rw [Complex.real_smul] at h
    rw [Complex.ofReal_div, div_mul_eq_mul_div, ← h,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hs.ne')]

/-- The set is open if there are finitely many rays. -/
theorem isOpen_slitSet (hA : A.Finite) : IsOpen (slitSet A) := by
  have e : slitSet A = ⋂ a ∈ A, {w : ℂ | (w / a).im = 0 ∧ 1 ≤ (w / a).re}ᶜ := by
    ext w
    simp only [slitSet, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    refine forall₂_congr fun a ha => ?_
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
    refine ⟨fun h h' => h _ h'.2 ?_, fun h t ht hw => h ?_⟩
    · rw [← div_eq_iff ha0]
      exact Complex.ext rfl h'.1
    · rw [hw, mul_div_cancel_right₀ _ ha0]
      exact ⟨Complex.ofReal_im t, ht⟩
  rw [e]
  have hc : ∀ a : ℂ, Continuous fun w : ℂ => w / a := fun a => continuous_id.div_const a
  exact hA.isOpen_biInter fun a _ => ((isClosed_eq (Complex.continuous_im.comp (hc a))
    continuous_const).inter (isClosed_le continuous_const
      (Complex.continuous_re.comp (hc a)))).isOpen_compl

end Slit

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

variable (C q V) in
/-- The poles of the rational function `Ψ_i` on a module and of its inverse. -/
def psiPoles (i : I) : Set ℂ :=
  RationalSeries.poles (fun n => phiOp C q V 1 i (n + 1)) ∪
    RationalSeries.poles fun n =>
      PowerSeries.coeff (n + 1) (Ring.inverse (PowerSeries.mk (phiOp C q V 1 i)))

/-- They are poles of the module. -/
theorem psiPoles_subset (i : I) : psiPoles C q V i ⊆ poleSet C q V := fun _ h =>
  Set.mem_iUnion_of_mem i (.inl h)

/-- What commutes with the modes of `Ψ_i` commutes with its values. -/
theorem commute_psiField {B : Module.End ℂ V} {i : I} (h : ∀ n, Commute B (phiOp C q V 1 i n))
    (z : ℂ) : Commute B (psiField C q V i z) := by
  refine (h 0).add_right ?_
  unfold RationalSeries.value
  split_ifs
  · exact (Commute.sum_right _ _ _ fun k _ => (Commute.sum_right _ _ _ fun r _ =>
      (h _).smul_right _).smul_right _).smul_right _
  · exact Commute.zero_right B

section Field

variable (hc : ∀ v : V, cHalf C q 1 • v = v) {i : I}
include hc

/-- Off the poles `Ψ_i` is invertible. -/
theorem isUnit_psiField [FiniteDimensional ℂ V] {z : ℂ} (hz : z ∉ psiPoles C q V i) :
    IsUnit (psiField C q V i z) := by
  rw [psiPoles, inverse_mk_phiOp] at hz
  have key := GTL.isUnit_value_iff_notMem_poles (S := phiOp C q V 1 i) (u := z)
    (Units.map (Algebra.lsmul ℂ ℂ V : QuantumAffine C q →ₐ[ℂ] Module.End ℂ V) (kUnit C q i))
    (by simp [phiOp, phi_zero, kUnit]) (fun a b => commute_lsmul_phi_phi hc 1 1 i i _ _)
    fun h => hz (.inl h)
  exact key.2 fun h => hz (.inr h)

variable (hv : (qPow C q i : ℂ) ^ 4 ≠ 1)
include hv

/-- There are finitely many, none at `0`. -/
theorem finite_psiPoles [FiniteDimensional ℂ V] :
    (psiPoles C q V i).Finite ∧ (0 : ℂ) ∉ psiPoles C q V i := by
  rw [psiPoles, inverse_mk_phiOp]
  exact ⟨(finite_poles_phiOp hc hv).1.union (finite_poles_phiOp_inv hc hv).1,
    not_or.2 ⟨(finite_poles_phiOp hc hv).2, (finite_poles_phiOp_inv hc hv).2⟩⟩

variable {m : Type*} [Fintype m] [DecidableEq m] (b : Module.Basis m ℂ V)

/-- Elsewhere the entries are analytic. -/
theorem analyticAt_toMatrix_psiField {z : ℂ} (hz : z ∉ psiPoles C q V i) (s t : m) :
    AnalyticAt ℂ (fun z => LinearMap.toMatrix b b (psiField C q V i z) s t) z := by
  have : FiniteDimensional ℂ V := b.finiteDimensional_of_finite
  have hz' : z ∉ RationalSeries.poles fun n => phiOp C q V 1 i (n + 1) := fun h => hz (.inl h)
  let L : Module.End ℂ V →ₗ[ℂ] ℂ := entryLinearMap ℂ ℂ s t ∘ₗ (LinearMap.toMatrix b b).toLinearMap
  exact Checks.QuantumAffine.analyticAt_psiField hc hv L hz'

/-- The logarithmic derivative of `Ψ_i` is analytic off the poles of the module. -/
theorem analyticAt_logDeriv {z : ℂ} (hz : z ∉ poleSet C q V) (s t : m) : AnalyticAt ℂ (fun w =>
    matrixLogDeriv (fun w => LinearMap.toMatrix b b (psiField C q V i w)) w s t) z := by
  have : FiniteDimensional ℂ V := b.finiteDimensional_of_finite
  have hz' : z ∉ psiPoles C q V i := fun h => hz (psiPoles_subset i h)
  exact analyticAt_matrixLogDeriv (analyticAt_toMatrix_psiField hc hv b hz')
    ((isUnit_psiField hc hz').map (LinearMap.toMatrixAlgEquiv b)) s t

/-- The logarithmic derivative of `Ψ_i` is meromorphic. -/
theorem meromorphicAt_logDeriv (z : ℂ) (s t : m) : MeromorphicAt (fun w =>
    matrixLogDeriv (fun w => LinearMap.toMatrix b b (psiField C q V i w)) w s t) z := by
  have : FiniteDimensional ℂ V := b.finiteDimensional_of_finite
  refine meromorphicAt_matrixLogDeriv (fun s t => ?_) s t
  let L : Module.End ℂ V →ₗ[ℂ] ℂ := entryLinearMap ℂ ℂ s t ∘ₗ (LinearMap.toMatrix b b).toLinearMap
  exact Checks.QuantumAffine.meromorphicAt_psiField hc hv L z

omit hv in
/-- **The logarithm of `Ψ_{i,0} Ψ_i(w)`**: on the cut plane there is exactly one that vanishes at
`0`. -/
theorem exists_isLogarithm_psiField [Fintype I] (hv : ∀ i, (qPow C q i : ℂ) ^ 4 ≠ 1) (i : I) :
    ∃ H, IsLogarithm (slitSet (psiPoles C q V i))
        (fun w => LinearMap.toMatrix b b (phiOp C q V 1 i 0 * psiField C q V i w)) H ∧
      ∀ H', IsLogarithm (slitSet (psiPoles C q V i))
        (fun w => LinearMap.toMatrix b b (phiOp C q V 1 i 0 * psiField C q V i w)) H' →
          Set.EqOn H' H (slitSet (psiPoles C q V i)) := by
  have : FiniteDimensional ℂ V := b.finiteDimensional_of_finite
  obtain ⟨hfin, h0⟩ := finite_psiPoles hc (hv i)
  have hU := isOpen_slitSet h0 hfin
  refine (exists_isLogarithm
    (M := fun w => LinearMap.toMatrix b b (phiOp C q V 1 i 0 * psiField C q V i w)) hU
    (starConvex_slitSet h0) (zero_mem_slitSet h0) (fun z hz s t => ?_) (fun z hz => ?_)
    (fun z _ w _ => ?_) ?_).imp fun H hH =>
      ⟨hH.1, fun H' hH' => hH'.eqOn (starConvex_slitSet h0) (zero_mem_slitSet h0) hH.1 hU⟩
  · simp only [LinearMap.toMatrix_mul, mul_apply]
    exact Finset.analyticAt_fun_sum _ fun u _ => analyticAt_const.fun_mul
      (analyticAt_toMatrix_psiField hc (hv i) b (notMem_of_mem_slitSet hz) u t)
  · have h := phiOp_zero_mul C q V (-1) i
    rw [neg_neg] at h
    exact ((⟨_, _, phiOp_zero_mul C q V 1 i, h⟩ : (Module.End ℂ V)ˣ).isUnit.mul
      (isUnit_psiField hc (notMem_of_mem_slitSet hz))).map (LinearMap.toMatrixAlgEquiv b)
  · have hphi : ∀ k l, Commute (phiOp C q V 1 i k) (phiOp C q V 1 i l) := fun k l =>
      commute_lsmul_phi_phi hc 1 1 i i _ _
    have hpsi : ∀ k z, Commute (phiOp C q V 1 i k) (psiField C q V i z) := fun k z =>
      commute_psiField (hphi k) z
    exact ((((hphi 0 0).mul_right (hpsi 0 w)).mul_left ((hpsi 0 z).symm.mul_right
      (commute_psiField (fun k => (hpsi k z).symm) w)))).map (LinearMap.toMatrixAlgEquiv b)
  · obtain ⟨G, -, hG0, hG⟩ := exists_hasSum_exp_eq b hc hv i
    have h := hG.self_of_nhds.2
    rw [hG0, NormedSpace.exp_zero] at h
    exact h.symm

open scoped Matrix.Norms.Operator in
omit hv in
/-- The expansion of a logarithm at `0`. -/
theorem IsLogarithm.eventually_hasSum [Fintype I] (hv : ∀ i, (qPow C q i : ℂ) ^ 4 ≠ 1)
    {H : ℂ → Matrix m m ℂ} (hH : IsLogarithm (slitSet (psiPoles C q V i))
      (fun w => LinearMap.toMatrix b b (phiOp C q V 1 i 0 * psiField C q V i w)) H) :
    ∀ᶠ w in 𝓝 0,
      HasSum (fun r => w ^ (r + 1) • LinearMap.toMatrix b b (logModeOp C q V (-1) i (r + 1)))
        (H w) := by
  have : FiniteDimensional ℂ V := b.finiteDimensional_of_finite
  obtain ⟨hfin, h0⟩ := finite_psiPoles hc (hv i)
  obtain ⟨G, hG, hG0, hsum⟩ := exists_hasSum_exp_eq b hc hv i
  have hH0 : ContinuousAt H 0 :=
    (analyticAt_of_entries (hH.analyticAt 0 (zero_mem_slitSet h0))).continuousAt
  filter_upwards [hsum, eventuallyEq_of_exp (hH.map_zero ▸ hH0.tendsto)
    (hG0 ▸ hG.continuousAt.tendsto) (by
      filter_upwards [hsum, (isOpen_slitSet h0 hfin).mem_nhds (zero_mem_slitSet h0)] with w hw hwU
      exact (hH.exp_eq w hwU).trans hw.2.symm)] with w hw hHG
  exact hHG ▸ hw.1

end Field

end QuantumGroup.QuantumAffine.ContourStep
