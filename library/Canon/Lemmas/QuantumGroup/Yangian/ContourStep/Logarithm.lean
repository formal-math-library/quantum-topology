/-
The logarithms of the currents of a Yangian module on the cut plane.
-/
import Canon.Lemmas.Checks.QuantumGroup.YangianContours
import Canon.Lemmas.QuantumGroup.GTL.InverseUnit
import Canon.Lemmas.QuantumGroup.GTL.Tensor.XiLog
import Canon.Lemmas.QuantumGroup.QuantumAffine.ContourStep.CutLogarithm
import Canon.Lemmas.QuantumGroup.Yangian.ContourStep.Continuation
import Canon.Lemmas.QuantumGroup.Yangian.ContourStep.Pairing

/-!
# The logarithms of the functions `ξ_i`

Gautam and Toledano Laredo cut the plane along the segments from `0` to the poles of `ξ_i` and of
its inverse.  On the rest `ξ_i` has exactly one logarithm that vanishes at infinity.

## Main definitions

* `QuantumGroup.Yangian.ContourStep.cutSet A`: the segments from `0` to the points of `A`.
* `QuantumGroup.Yangian.ContourStep.IsCutLogarithm A M T`: `T` is the logarithm of `M` off them.
* `QuantumGroup.Yangian.ContourStep.unitPoles C ħ V i`: the poles of `ξ_i` and of its inverse.

## Main results

* `QuantumGroup.Yangian.ContourStep.exists_isCutLogarithm_xiField`
* `QuantumGroup.Yangian.ContourStep.IsCutLogarithm.eqOn`
-/

noncomputable section

open Filter Topology Finset Matrix LinearMap Bornology
open QuantumGroup.QuantumAffine.ContourStep QuantumGroup.GTL

namespace QuantumGroup.Yangian.ContourStep

/-- The union of the segments from `0` to the points of a set. -/
def cutSet (A : Set ℂ) : Set ℂ :=
  ⋃ a ∈ A, segment ℝ 0 a

/-- The functions `T` are the **logarithm** of the matrix `M` of functions on the plane without the
segments from `0` to the points of `A`, and vanish at infinity. -/
structure IsCutLogarithm {m : Type*} [Fintype m] [DecidableEq m] (A : Set ℂ)
    (M T : ℂ → Matrix m m ℂ) : Prop where
  /-- The entries are holomorphic. -/
  analyticAt (u : ℂ) (hu : u ∉ cutSet A) (s t : m) : AnalyticAt ℂ (fun u => T u s t) u
  /-- The limit at infinity. -/
  tendsto_zero : Tendsto T (cocompact ℂ) (𝓝 0)
  /-- The exponential. -/
  exp_eq (u : ℂ) (hu : u ∉ cutSet A) : NormedSpace.exp (T u) = M u

/-- The inverses of the points off the segments are off the rays. -/
theorem inv_mem_slitSet_iff {A : Set ℂ} {u : ℂ} (hu : u ≠ 0) :
    u⁻¹ ∈ slitSet ((·⁻¹) '' (A \ {0})) ↔ u ∉ cutSet A := by
  simp only [slitSet, cutSet, Set.mem_iUnion, exists_prop, not_exists, not_and, Set.mem_ofPred_eq,
    Set.forall_mem_image]
  refine ⟨fun h a ha ⟨s, t, hs, ht, hst, hu'⟩ => ?_, fun h a ha t ht hua => h a ha.1 ?_⟩
  · rw [smul_zero, zero_add, Complex.real_smul] at hu'
    have ht0 : t ≠ 0 := fun h => hu (by rw [← hu', h]; simp)
    have ha0 : a ≠ 0 := fun h => hu (by rw [← hu', h, mul_zero])
    refine h ⟨ha, ha0⟩ t⁻¹ ((one_le_inv₀ (ht.lt_of_ne' ht0)).2 (by linarith)) ?_
    rw [← hu', mul_inv, Complex.ofReal_inv]
  · refine ⟨1 - t⁻¹, t⁻¹, sub_nonneg.2 (inv_le_one_of_one_le₀ ht), by positivity,
      sub_add_cancel _ _, ?_⟩
    rw [smul_zero, zero_add, Complex.real_smul, Complex.ofReal_inv, ← inv_inv u, hua, mul_inv,
      inv_inv]

variable {m : Type*} [Fintype m] [DecidableEq m] {A : Set ℂ} {M T : ℂ → Matrix m m ℂ}

open scoped Matrix.Norms.Operator in
/-- **Existence of the logarithm** of a matrix of functions with commuting values. -/
theorem exists_isCutLogarithm (hA : A.Finite)
    (hM : ∀ u ∉ A, IsUnit (M u) ∧ ∀ s t, AnalyticAt ℂ (fun u => M u s t) u)
    (hc : ∀ u ∉ A, ∀ v ∉ A, Commute (M u) (M v)) (h1 : Tendsto M (cocompact ℂ) (𝓝 1))
    (h0 : A = ∅ → ∀ u, M u = 1) :
    ∃ T, IsCutLogarithm A M T := by
  rcases A.eq_empty_or_nonempty with h | ⟨a₀, ha₀⟩
  · exact ⟨0, fun u _ s t => analyticAt_const, tendsto_const_nhds, fun u _ => by
      rw [h0 h, Pi.zero_apply, NormedSpace.exp_zero]⟩
  have hA0 : (0 : ℂ) ∈ cutSet A := Set.mem_biUnion ha₀ (left_mem_segment ℝ 0 a₀)
  have hcut {u : ℂ} (hu : u ∉ cutSet A) : u ∉ A := fun h =>
    hu (Set.mem_biUnion h (right_mem_segment ℝ 0 u))
  set S := (·⁻¹) '' (A \ {0})
  have hS0 : (0 : ℂ) ∉ S := by
    rintro ⟨a, ha, ha0⟩
    exact ha.2 (inv_eq_zero.1 ha0)
  have hinv {w : ℂ} (hw : w ∈ slitSet S) (hw0 : w ≠ 0) : w⁻¹ ∉ A := hcut
    ((inv_mem_slitSet_iff (inv_ne_zero hw0)).1 (by rwa [inv_inv]))
  set N : ℂ → Matrix m m ℂ := fun w => if w = 0 then 1 else M w⁻¹
  have hN {w : ℂ} (hw : w ≠ 0) : N w = M w⁻¹ := if_neg hw
  have hNa {w : ℂ} (hw : w ∈ slitSet S) (hw0 : w ≠ 0) (s t : m) :
      AnalyticAt ℂ (fun w => N w s t) w := by
    refine (((hM _ (hinv hw hw0)).2 s t).comp_of_eq (f := fun w : ℂ => w⁻¹) (analyticAt_id.inv hw0)
      rfl).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hw0] with v hv
    simp [hN hv]
  have hU := isOpen_slitSet hS0 (hA.sdiff.image _)
  obtain ⟨H, hH, -⟩ : ∃ H, IsLogarithm (slitSet S) N H ∧ True := by
    refine (exists_isLogarithm (U := slitSet S) (M := N) hU (starConvex_slitSet hS0)
      (zero_mem_slitSet hS0) (fun w hw s t => ?_) (fun w hw => ?_) (fun w hw v hv => ?_)
      (if_pos rfl)).imp fun H hH => ⟨hH.1, trivial⟩
    · rcases eq_or_ne w 0 with rfl | hw0
      · refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hw), self_mem_nhdsWithin] with v hv hv0
          exact (hNa hv hv0 s t).differentiableAt
        · refine continuousAt_iff_punctured_nhds.2 ?_
          have h2 : Tendsto (fun w : ℂ => M w⁻¹ s t) (𝓝[≠] 0) (𝓝 (N 0 s t)) := by
            rw [show N 0 = 1 from if_pos rfl]
            rw [← Metric.cobounded_eq_cocompact] at h1
            exact ((continuous_id.matrix_elem s t).tendsto 1).comp
              (h1.comp tendsto_inv₀_nhdsNE_zero)
          refine h2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with v hv
          rw [hN hv]
      · exact hNa hw hw0 s t
    · rcases eq_or_ne w 0 with rfl | hw0
      · simp [N]
      · rw [hN hw0]
        exact (hM _ (hinv hw hw0)).1
    · rcases eq_or_ne w 0 with rfl | hw0
      · simp [N]
      rcases eq_or_ne v 0 with rfl | hv0
      · simp [N]
      rw [hN hw0, hN hv0]
      exact hc _ (hinv hw hw0) _ (hinv hv hv0)
  have hu0 {u : ℂ} (hu : u ∉ cutSet A) : u ≠ 0 := fun h => hu (h ▸ hA0)
  refine ⟨fun u => H u⁻¹, fun u hu s t => ?_, ?_, fun u hu => ?_⟩
  · exact (hH.analyticAt _ ((inv_mem_slitSet_iff (hu0 hu)).2 hu) s t).comp_of_eq
      (f := fun w : ℂ => w⁻¹) (analyticAt_id.inv (hu0 hu)) rfl
  · have h2 : Tendsto H (𝓝 0) (𝓝 0) := by
      have := (analyticAt_of_entries (hH.analyticAt 0 (zero_mem_slitSet hS0))).continuousAt.tendsto
      rwa [hH.map_zero] at this
    rw [← Metric.cobounded_eq_cocompact]
    exact h2.comp tendsto_inv₀_cobounded
  · rw [hH.exp_eq _ ((inv_mem_slitSet_iff (hu0 hu)).2 hu), hN (inv_ne_zero (hu0 hu)), inv_inv]

/-- The segments to finitely many points are bounded. -/
theorem eventually_notMem_cutSet (hA : A.Finite) : ∀ᶠ u in cocompact ℂ, u ∉ cutSet A := by
  obtain ⟨R, hR⟩ := (hA.image norm).bddAbove
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with u hu h
  obtain ⟨a, ha, s, t, hs, ht, hst, rfl⟩ := Set.mem_iUnion₂.1 h
  refine hu.not_ge ?_
  rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg ht]
  exact (mul_le_of_le_one_left (norm_nonneg a) (by linarith)).trans (hR ⟨a, ha, rfl⟩)

open scoped Matrix.Norms.Operator in
/-- **The logarithm is unique.** -/
theorem IsCutLogarithm.eqOn (hA : A.Finite) (h : IsCutLogarithm A M T) {T' : ℂ → Matrix m m ℂ}
    (h' : IsCutLogarithm A M T') : Set.EqOn T T' (cutSet A)ᶜ := by
  intro u hu
  obtain ⟨U, hU, hU', huU, hUA⟩ : ∃ U : Set ℂ, IsPreconnected U ∧ ¬ IsBounded U ∧ u ∈ U ∧
      U ⊆ (cutSet A)ᶜ := by
    rcases eq_or_ne u 0 with rfl | hu0
    · refine ⟨Set.univ, isPreconnected_univ, NormedSpace.unbounded_univ ℝ ℂ, trivial,
        fun v _ hv => ?_⟩
      obtain ⟨a, ha, -⟩ := Set.mem_iUnion₂.1 hv
      exact hu (Set.mem_biUnion ha (left_mem_segment ℝ 0 a))
    · refine ⟨(fun t : ℝ => (t : ℂ) * u) '' Set.Ici 1, isPreconnected_Ici.image _ (by fun_prop),
        fun hb => ?_, ⟨1, Set.self_mem_Ici, by simp⟩, ?_⟩
      · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
        have h1 := hR _ ⟨max 1 (R / ‖u‖ + 1), Set.mem_Ici.2 (le_max_left 1 _), rfl⟩
        have hu' := norm_pos_iff.2 hu0
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ← le_div_iff₀ hu'] at h1
        linarith [le_max_right 1 (R / ‖u‖ + 1)]
      · rintro _ ⟨t, ht, rfl⟩ hv
        obtain ⟨a, ha, s, r, hs, hr, hsr, h1⟩ := Set.mem_iUnion₂.1 hv
        have ht0 : 0 < t := zero_lt_one.trans_le ht
        refine hu (Set.mem_biUnion ha ⟨1 - r / t, r / t, ?_, by positivity, sub_add_cancel _ _, ?_⟩)
        · rw [sub_nonneg, div_le_one ht0]
          exact (show r ≤ 1 by linarith).trans ht
        · rw [smul_zero, zero_add, Complex.real_smul] at h1 ⊢
          rw [Complex.ofReal_div, div_mul_eq_mul_div, h1,
            mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 ht0.ne')]
  have hev := eventuallyEq_of_exp h.tendsto_zero h'.tendsto_zero (by
    filter_upwards [eventually_notMem_cutSet hA] with v hv
    exact (h.exp_eq v hv).trans (h'.exp_eq v hv).symm)
  obtain ⟨z, hz, hz'⟩ := exists_mem_eventually_nhds hU' hev
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun v hv => analyticAt_of_entries (h.analyticAt v (hUA hv)))
    (fun v hv => analyticAt_of_entries (h'.analyticAt v (hUA hv))) hU hz hz' huU

/-! ### The currents -/

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] (b : Module.Basis m ℂ V)

variable (C ħ V) in
/-- The poles of the rational function `ξ_i(u)` on a module and of its inverse. -/
def unitPoles (i : I) : Set ℂ :=
  xiPoles C ħ V i ∪ RationalSeries.poles (xiInvOp C ħ V i)

/-- They are poles of the module. -/
theorem unitPoles_subset (i : I) : unitPoles C ħ V i ⊆ poleSet C ħ V := fun _ h =>
  Set.mem_iUnion_of_mem i (.inl h)

variable (C ħ) in
/-- The sum of the series of `log ξ_i(u)`, as a matrix. -/
def xiLogValue (i : I) (u : ℂ) : Matrix m m ℂ :=
  .of fun s t => logVal (fun q => toMatrix b b (xiLogOp C ħ V i q) s t) u

/-- Off these poles `ξ_i(u)` is invertible. -/
theorem isUnit_toMatrix_xiField (hħ : ħ ≠ 0) {i : I} {u : ℂ} (hu : u ∉ unitPoles C ħ V i) :
    IsUnit (toMatrix b b (xiField C ħ V i u)) := by
  have : FiniteDimensional ℂ V := b.finiteDimensional_of_finite
  exact ((isUnit_xiField_iff_notMem_poles hħ i fun h => hu (.inl h)).2 fun h => hu (.inr h)).map
    (toMatrixAlgEquiv b)

/-- Off these poles the entries of `ξ_i(u)` are analytic. -/
theorem analyticAt_toMatrix_xiField (hħ : ħ ≠ 0) {i : I} {u : ℂ} (hu : u ∉ unitPoles C ħ V i)
    (s t : m) : AnalyticAt ℂ (fun u => toMatrix b b (xiField C ħ V i u) s t) u := by
  have : FiniteDimensional ℂ V := b.finiteDimensional_of_finite
  refine Checks.YangianContours.analyticAt_xiField i
    (entryLinearMap ℂ ℂ s t ∘ₗ (toMatrix b b).toLinearMap) fun h => hu (.inl ?_)
  rwa [xiPoles, RationalSeries.poles_const_smul hħ]

/-- The logarithmic derivative of `ξ_i(u)` is analytic off the poles of the module. -/
theorem analyticAt_logDeriv (hħ : ħ ≠ 0) (i : I) {z : ℂ} (hz : z ∉ poleSet C ħ V) (s t : m) :
    AnalyticAt ℂ (fun v => matrixLogDeriv (fun v => toMatrix b b (xiField C ħ V i v)) v s t) z :=
  have hz' (h : z ∈ unitPoles C ħ V i) := hz (unitPoles_subset i h)
  analyticAt_matrixLogDeriv (analyticAt_toMatrix_xiField b hħ hz')
    (isUnit_toMatrix_xiField b hħ hz') s t

/-- The logarithmic derivative of `ξ_i(u)` is meromorphic. -/
theorem meromorphicAt_logDeriv (i : I) (z : ℂ) (s t : m) : MeromorphicAt
    (fun v => matrixLogDeriv (fun v => toMatrix b b (xiField C ħ V i v)) v s t) z := by
  have : FiniteDimensional ℂ V := b.finiteDimensional_of_finite
  exact meromorphicAt_matrixLogDeriv (fun s t => Checks.YangianContours.meromorphicAt_xiField i
    (entryLinearMap ℂ ℂ s t ∘ₗ (toMatrix b b).toLinearMap) z) s t

/-- What commutes with the `ξ_{i,r}` commutes with the values of `ξ_i(u)`. -/
theorem commute_xiField {B : Module.End ℂ V} {i : I} (h : ∀ r, Commute B (xiOp C ħ V i r))
    (u : ℂ) : Commute B (xiField C ħ V i u) := by
  refine (Commute.one_right B).add_right (Commute.smul_right ?_ ħ)
  unfold RationalSeries.value
  split_ifs
  · exact (Commute.sum_right _ _ _ fun k _ => (Commute.sum_right _ _ _ fun r _ =>
      (h _).smul_right _).smul_right _).smul_right _
  · exact Commute.zero_right B

open scoped Matrix.Norms.Operator

/-- An entry of a matrix is bounded by the norm. -/
private theorem norm_entry_le (A : Matrix m m ℂ) (s t : m) : ‖A s t‖ ≤ ‖A‖ := by
  have h : ‖A s t‖₊ ≤ ‖A‖₊ := by
    rw [linfty_opNNNorm_def]
    exact (single_le_sum (f := fun t => ‖A s t‖₊) (fun _ _ => zero_le) (mem_univ t)).trans
      (le_sup (f := fun s => ∑ t, ‖A s t‖₊) (mem_univ s))
  exact_mod_cast h

variable [Fintype I]

/-- **The series of `log ξ_i(u)`** converges for large `u`, and its derivative is the logarithmic
derivative of `ξ_i(u)`. -/
theorem exists_exp_xiLogValue : ∃ r D : ℝ, 0 < r ∧
    (∀ i s t q, ‖toMatrix b b (xiLogOp C ħ V i q) s t‖ ≤ D * r ^ q) ∧ ∀ i (z : ℂ), r < ‖z‖ →
      NormedSpace.exp (xiLogValue C ħ b i z) = toMatrix b b (xiField C ħ V i z) ∧
      HasDerivAt (xiLogValue C ħ b i)
        (matrixLogDeriv (fun z => toMatrix b b (xiField C ħ V i z)) z) z := by
  have : FiniteDimensional ℂ V := b.finiteDimensional_of_finite
  set ρ : Yangian C ħ →ₐ[ℂ] Matrix m m ℂ :=
    (toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul ℂ ℂ V)
  obtain ⟨P, K, hP, -⟩ := exists_isPoleBound ρ
  choose r D hr ht hval using fun i => hP.exists_logVal i
  set T : I → ℕ → cartan ρ := fun i q => logCoeff (unitSeries ħ (xiElt ρ i)) (q + 1)
  have hT (i : I) (q : ℕ) : (T i q : Matrix m m ℂ) = toMatrix b b (xiLogOp C ħ V i q) := by
    refine (map_logCoeff (cartan ρ).val _ _).trans ?_
    rw [xiLogOp_eq]
    refine Eq.trans ?_ (map_logCoeff (toMatrixAlgEquiv b).toAlgHom _ _).symm
    simp only [map_unitSeries]
    rfl
  have hD (i : I) : 0 ≤ D i := nonneg_of_norm_le_mul_pow (ht i)
  have hle (i : I) : r i ≤ 1 + ∑ i, r i := by
    linarith [single_le_sum (fun i _ => (hr i).le) (mem_univ i)]
  have hG (i : I) (z : ℂ) (hz : 1 + ∑ i, r i < ‖z‖) :
      ((logVal (T i) z : cartan ρ) : Matrix m m ℂ) = xiLogValue C ħ b i z := by
    ext s t
    refine ((hasSum_logVal (hr i).le (ht i) ((hle i).trans_lt hz)).mapL
      (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ s t) ∘L incl ρ)).tsum_eq.symm.trans
        (tsum_congr fun q => ?_)
    rw [map_smul]
    exact congrArg (fun M : Matrix m m ℂ => (z ^ (q + 1))⁻¹ • M s t) (hT i q)
  have hexp (i : I) (z : ℂ) (hz : 1 + ∑ i, r i < ‖z‖) :
      NormedSpace.exp (xiLogValue C ħ b i z) = toMatrix b b (xiField C ħ V i z) := by
    let : NormedAlgebra ℚ (cartan ρ) := NormedAlgebra.restrictScalars ℚ ℂ _
    let : NormedAlgebra ℚ (Matrix m m ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    obtain ⟨h1, h2⟩ := hval i z ((hle i).trans_lt hz)
    rw [hP.xiField_eq (π' := (toMatrixAlgEquiv b).symm.toAlgHom)
      (fun y => (toMatrixAlgEquiv b).symm_apply_apply _) i h1, ← coe_xiCartan, h2, ← hG i z hz]
    exact (NormedSpace.map_exp (cartan ρ).val continuous_subtype_val _).symm.trans
      ((toMatrixAlgEquiv b).apply_symm_apply _).symm
  refine ⟨1 + ∑ i, r i, ∑ i, D i, ?_, fun i s t q => ?_, fun i z hz => ⟨hexp i z hz, ?_⟩⟩
  · have := sum_nonneg fun i (_ : i ∈ univ) => (hr i).le
    linarith
  · rw [← hT]
    exact (norm_entry_le _ s t).trans ((ht i q).trans (mul_le_mul
      (single_le_sum (fun i _ => hD i) (mem_univ i)) (pow_le_pow_left₀ (hr i).le (hle i) q)
        (pow_nonneg (hr i).le q) (sum_nonneg fun i _ => hD i)))
  · have hz' : ∀ᶠ w in 𝓝 z, 1 + ∑ i, r i < ‖w‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hz
    have h1 := (incl ρ).hasFDerivAt.comp_hasDerivAt z
      (analyticAt_logVal (hr i) (ht i) ((hle i).trans_lt hz)).differentiableAt.hasDerivAt
    refine (h1.congr_deriv (matrixLogDeriv_eq isUnit_one h1
      (fun x y => cartan_commute ρ _ _) ?_).symm).congr_of_eventuallyEq ?_
    · filter_upwards [hz'] with w hw
      rw [one_mul, ← hexp i w hw, ← hG i w hw]
      rfl
    · exact hz'.mono fun w hw => (hG i w hw).symm

/-- The series vanishes at infinity. -/
theorem tendsto_xiLogValue (i : I) : Tendsto (xiLogValue C ħ b i) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨r, D, hr, ht, -⟩ := exists_exp_xiLogValue (C := C) (ħ := ħ) b
  have h (s t : m) := (tendsto_jet_logVal_cobounded hr (ht i s t) 0).smul_const (single s t (1 : ℂ))
  rw [Metric.cobounded_eq_cocompact] at h
  rw [eq_sum_entries (xiLogValue C ħ b i)]
  simpa [xiLogValue] using tendsto_finsetSum univ fun s _ => tendsto_finsetSum univ fun t _ => h s t

/-- **The logarithm of `ξ_i(u)`** on the plane without the segments from `0` to the poles of `ξ_i`
and of its inverse. -/
theorem exists_isCutLogarithm_xiField (hħ : ħ ≠ 0) (i : I) : ∃ T,
    IsCutLogarithm (unitPoles C ħ V i) (fun u => toMatrix b b (xiField C ħ V i u)) T := by
  have : FiniteDimensional ℂ V := b.finiteDimensional_of_finite
  refine exists_isCutLogarithm (finite_poleSet.subset (unitPoles_subset i)) (fun u hu =>
    ⟨isUnit_toMatrix_xiField b hħ hu, analyticAt_toMatrix_xiField b hħ hu⟩) (fun u _ v _ =>
      (commute_xiField (fun r => (commute_xiField (fun r' => xiSeq_commute _ i i r r') u).symm)
        v).map (toMatrixAlgEquiv b)) ?_ (fun h u => ?_)
  · obtain ⟨r, D, -, -, hr⟩ := exists_exp_xiLogValue (C := C) (ħ := ħ) b
    let : NormedAlgebra ℚ (Matrix m m ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    have h := (NormedSpace.exp_continuous.tendsto 0).comp (tendsto_xiLogValue (C := C) (ħ := ħ) b i)
    rw [NormedSpace.exp_zero] at h
    refine h.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with u hu
    exact (hr i u hu).1
  · obtain ⟨P, K, hP, hPe⟩ := exists_isAdapted
      (Checks.YangianContours.exists_isGeneratingPoly_xiOp (C := C) (ħ := ħ) (V := V) i)
    have h1 : P = ∅ := by
      rw [← Finset.coe_eq_empty, hPe, ← RationalSeries.poles_const_smul hħ]
      exact (Set.union_empty_iff.1 h).1
    subst h1
    rw [xiField, hP.value_eq (Finset.notMem_empty u), evalSeq_resolvent, Finset.sum_empty,
      smul_zero, add_zero]
    exact map_one (toMatrixAlgEquiv b)

end QuantumGroup.Yangian.ContourStep
