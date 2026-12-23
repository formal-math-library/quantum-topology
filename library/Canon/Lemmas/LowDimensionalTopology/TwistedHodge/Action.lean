/-
Cocompact properly discontinuous groups of Moebius transformations of the upper half-plane, with a
cut-off function and an averaged weight.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Plane
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Cocompact groups acting on the upper half-plane

A group with a homomorphism to `SL(2, ℝ)` that acts properly discontinuously and cocompactly on the
upper half-plane has a smooth cut-off function whose translates sum to one.  Sums over the group of
functions with compact support are smooth, and a weighted sum of the translates of the cut-off
gives a measure in which the invariant square norms of forms are comparable with those over the
cut-off and bound those over every compact set.

## Main definitions

* `LowDimensionalTopology.TwistedHodge.IsProperCocompact`: the hypothesis on the group.
* `LowDimensionalTopology.TwistedHodge.periodize`: the sum over the group.

## Main results

* `LowDimensionalTopology.TwistedHodge.exists_cutoff`: the cut-off function.
* `LowDimensionalTopology.TwistedHodge.integral_cutoff_periodize`: unfolding.
* `LowDimensionalTopology.TwistedHodge.exists_weight`: the measure.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff ENNReal NNReal MatrixGroups

noncomputable section

namespace LowDimensionalTopology.TwistedHodge

/-- The Moebius transformation of a real matrix as a map of the plane. -/
def moebius (a : SL(2, ℝ)) (z : ℂ) : ℂ :=
  ((a 0 0 : ℂ) * z + (a 0 1 : ℂ)) / ((a 1 0 : ℂ) * z + (a 1 1 : ℂ))

/-- On the half-plane the transformation is the action of the matrix. -/
theorem moebius_coe (a : SL(2, ℝ)) (z : UpperHalfPlane) :
    moebius a z = ((a • z : UpperHalfPlane) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]; rfl

variable {a b : SL(2, ℝ)} {z : ℂ}

/-- The half-plane is invariant. -/
theorem moebius_mem (a : SL(2, ℝ)) (hz : z ∈ upperHalfPlaneSet) :
    moebius a z ∈ upperHalfPlaneSet := by
  lift z to UpperHalfPlane using hz
  rw [moebius_coe]
  exact (a • z).im_pos

/-- The unit acts as the identity. -/
theorem moebius_one (hz : z ∈ upperHalfPlaneSet) : moebius 1 z = z := by
  lift z to UpperHalfPlane using hz
  rw [moebius_coe, one_smul]

/-- The transformations compose as the matrices multiply. -/
theorem moebius_mul (a b : SL(2, ℝ)) (hz : z ∈ upperHalfPlaneSet) :
    moebius (a * b) z = moebius a (moebius b z) := by
  lift z to UpperHalfPlane using hz
  rw [moebius_coe, moebius_coe, moebius_coe, mul_smul]

/-- The inverse matrix gives the inverse transformation. -/
theorem moebius_inv_moebius (a : SL(2, ℝ)) (hz : z ∈ upperHalfPlaneSet) :
    moebius a⁻¹ (moebius a z) = z := by
  rw [← moebius_mul _ _ hz, inv_mul_cancel, moebius_one hz]

/-- The inverse matrix gives the inverse transformation. -/
theorem moebius_moebius_inv (a : SL(2, ℝ)) (hz : z ∈ upperHalfPlaneSet) :
    moebius a (moebius a⁻¹ z) = z := by
  rw [← moebius_mul _ _ hz, mul_inv_cancel, moebius_one hz]

/-- The denominator does not vanish on the half-plane. -/
theorem denom_moebius_ne_zero (a : SL(2, ℝ)) (hz : z ∈ upperHalfPlaneSet) :
    (a 1 0 : ℂ) * z + (a 1 1 : ℂ) ≠ 0 := by
  lift z to UpperHalfPlane using hz
  exact UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ a) z

/-- The derivative of the transformation. -/
theorem hasDerivAt_moebius (a : SL(2, ℝ)) (hz : z ∈ upperHalfPlaneSet) :
    HasDerivAt (moebius a) (((a 1 0 : ℂ) * z + (a 1 1 : ℂ)) ^ 2)⁻¹ z := by
  have h : (a 0 0 : ℂ) * (a 1 1 : ℂ) - (a 0 1 : ℂ) * (a 1 0 : ℂ) = 1 := by
    have := a.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  refine ((((hasDerivAt_id z).const_mul _).add_const _).div
    (((hasDerivAt_id z).const_mul _).add_const _) (denom_moebius_ne_zero a hz)).congr_deriv ?_
  rw [inv_eq_one_div]
  congr 1
  simp only [id_eq]
  linear_combination h

/-- The transformation is holomorphic on the half-plane. -/
theorem differentiableAt_moebius (a : SL(2, ℝ)) (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℂ (moebius a) z :=
  (hasDerivAt_moebius a hz).differentiableAt

/-- The transformation is holomorphic on the half-plane. -/
theorem differentiableOn_halfPlane_moebius (a : SL(2, ℝ)) :
    DifferentiableOn ℂ (moebius a) upperHalfPlaneSet :=
  fun _ hz => (differentiableAt_moebius a hz).differentiableWithinAt

/-- The transformation is smooth on the half-plane. -/
theorem contDiffOn_moebius (a : SL(2, ℝ)) : ContDiffOn ℝ ∞ (moebius a) upperHalfPlaneSet := by
  have h : ∀ c d : ℂ, ContDiffOn ℝ ∞ (fun z => c * z + d) upperHalfPlaneSet := fun c d =>
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
  exact (h _ _).mul ((h _ _).inv fun _ hz => denom_moebius_ne_zero a hz)

/-- The transformation is measurable. -/
theorem measurable_moebius (a : SL(2, ℝ)) : Measurable (moebius a) :=
  ((measurable_const.mul measurable_id).add measurable_const).div
    ((measurable_const.mul measurable_id).add measurable_const)

/-- The transformation is one-to-one on the half-plane. -/
theorem injOn_moebius (a : SL(2, ℝ)) : InjOn (moebius a) upperHalfPlaneSet := fun x hx y hy h => by
  rw [← moebius_inv_moebius a hx, h, moebius_inv_moebius a hy]

/-- The half-plane is its own image. -/
theorem image_moebius (a : SL(2, ℝ)) : moebius a '' upperHalfPlaneSet = upperHalfPlaneSet :=
  Subset.antisymm (image_subset_iff.2 fun _ hz => moebius_mem a hz)
    fun z hz => ⟨moebius a⁻¹ z, moebius_mem _ hz, moebius_moebius_inv a hz⟩

/-- The Jacobian of the transformation is the square of the absolute value of its derivative. -/
theorem abs_det_fderiv_moebius (a : SL(2, ℝ)) (hz : z ∈ upperHalfPlaneSet) :
    |(fderiv ℝ (moebius a) z).det| = ‖deriv (moebius a) z‖ ^ 2 := by
  rw [det_fderiv, (wirtinger_of_differentiableAt (differentiableAt_moebius a hz)).1,
    (wirtinger_of_differentiableAt (differentiableAt_moebius a hz)).2, map_zero, sub_zero,
    abs_of_nonneg (normSq_nonneg _), normSq_eq_norm_sq]

/-- **Change of variable** under a transformation, for the lower integral. -/
theorem setLIntegral_comp_moebius (a : SL(2, ℝ)) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z in upperHalfPlaneSet, ‖deriv (moebius a) z‖ₑ ^ 2 * f (moebius a z) =
      ∫⁻ z in upperHalfPlaneSet, f z := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      isOpen_upperHalfPlaneSet.measurableSet
    (fun z hz => ((differentiableAt_moebius a hz).restrictScalars
      ℝ).hasFDerivAt.hasFDerivWithinAt) (injOn_moebius a) f
  rw [image_moebius] at h
  rw [h]
  refine setLIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z hz => ?_
  simp only [abs_det_fderiv_moebius a hz, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Change of variable** under a transformation. -/
theorem setIntegral_comp_moebius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : SL(2, ℝ)) (f : ℂ → E) :
    ∫ z in upperHalfPlaneSet, ‖deriv (moebius a) z‖ ^ 2 • f (moebius a z) =
      ∫ z in upperHalfPlaneSet, f z := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
      isOpen_upperHalfPlaneSet.measurableSet
    (fun z hz => ((differentiableAt_moebius a hz).restrictScalars
      ℝ).hasFDerivAt.hasFDerivWithinAt) (injOn_moebius a) f
  rw [image_moebius] at h
  rw [h]
  refine setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z hz => ?_
  simp only [abs_det_fderiv_moebius a hz]

/-- The derivatives of a composite of transformations. -/
theorem deriv_moebius_mul (a b : SL(2, ℝ)) (hz : z ∈ upperHalfPlaneSet) :
    deriv (moebius (a * b)) z = deriv (moebius a) (moebius b z) * deriv (moebius b) z := by
  rw [← deriv_comp z (differentiableAt_moebius a (moebius_mem b hz))
    (differentiableAt_moebius b hz)]
  exact Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz)
    fun w hw => moebius_mul a b hw)

section Group

variable {Γ : Type*} [Group Γ] (ι : Γ →* SL(2, ℝ))

/-- The group acts on the half-plane properly discontinuously and cocompactly. -/
def IsProperCocompact : Prop :=
  (∀ K L : Set ℂ, IsCompact K → K ⊆ upperHalfPlaneSet → IsCompact L → L ⊆ upperHalfPlaneSet →
    {γ | ∃ z ∈ K, moebius (ι γ) z ∈ L}.Finite) ∧
  ∃ K : Set ℂ, IsCompact K ∧ K ⊆ upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet, ∃ γ,
      moebius (ι γ) z ∈ K

variable {ι}

/-- The half-plane is a union of a sequence of compact sets. -/
theorem exists_compact_exhaustion_halfPlane :
    ∃ L : ℕ → Set ℂ, (∀ m, IsCompact (L m) ∧ L m ⊆ upperHalfPlaneSet) ∧
      ∀ z ∈ upperHalfPlaneSet, ∃ m, z ∈ L m := by
  refine ⟨fun m => Metric.closedBall (0 : ℂ) m ∩ {z | 1 / ((m : ℝ) + 1) ≤ z.im}, fun m => ⟨?_, ?_⟩,
    fun z hz => ?_⟩
  · exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)
  · exact fun z hz => lt_of_lt_of_le (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity) hz.2
  · obtain ⟨m, hm⟩ := exists_nat_ge (max ‖z‖ (1 / z.im))
    refine ⟨m, by simpa using le_trans (le_max_left _ _) hm, ?_⟩
    have h1 : 1 / z.im ≤ (m : ℝ) + 1 := le_trans (le_max_right _ _) (hm.trans (by linarith))
    rw [mem_ofPred_eq, div_le_iff₀ (by positivity)]
    rwa [div_le_iff₀ hz, mul_comm] at h1

/-- The group is countable. -/
theorem IsProperCocompact.countable (h : IsProperCocompact ι) : Countable Γ := by
  obtain ⟨L, hL, hcov⟩ := exists_compact_exhaustion_halfPlane
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  refine countable_univ_iff.1 (Countable.mono (fun γ _ => ?_)
    (countable_iUnion fun m => (h.1 {I} (L m) isCompact_singleton (by simp [upperHalfPlaneSet])
        (hL m).1
      (hL m).2).countable))
  obtain ⟨m, hm⟩ := hcov _ (moebius_mem (ι γ) hI)
  exact mem_iUnion.2 ⟨m, I, rfl, hm⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable (ι) in
/-- The sum over the group of the translates of a family of functions. -/
def periodize (Φ : Γ → ℂ → V) (z : ℂ) : V :=
  ∑ᶠ γ, Φ γ (moebius (ι γ) z)

/-- Functions supported in one compact set: only finitely many translates meet a given compact
set. -/
theorem IsProperCocompact.exists_finset (h : IsProperCocompact ι) {K L : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ upperHalfPlaneSet) (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) :
    ∃ S : Finset Γ, ∀ z ∈ K, ∀ γ, moebius (ι γ) z ∈ L → γ ∈ S :=
  ⟨(h.1 K L hK hKU hL hLU).toFinset, fun z hz γ hγ => by simpa using ⟨z, hz, hγ⟩⟩

omit [NormedSpace ℂ V] in
/-- Near a point a sum over the group is a finite sum. -/
theorem IsProperCocompact.exists_finset_periodize (h : IsProperCocompact ι) {L : Set ℂ}
    (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) (hz : z ∈ upperHalfPlaneSet) :
    ∃ S : Finset Γ, (∀ γ, moebius (ι γ) z ∈ L → γ ∈ S) ∧
      ∀ (Φ : Γ → ℂ → V), (∀ γ, tsupport (Φ γ) ⊆ L) →
        periodize ι Φ =ᶠ[𝓝 z] fun w => ∑ γ ∈ S, Φ γ (moebius (ι γ) w) := by
  obtain ⟨K, hK, hKn, hKU⟩ := exists_compact_between (isCompact_singleton (x := z))
    isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hz)
  obtain ⟨S, hS⟩ := h.exists_finset hK hKU hL hLU
  refine ⟨S, hS z (interior_subset (hKn rfl)), fun Φ hΦ => ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 (hKn rfl)] with w hw
  refine finsum_eq_sum_of_support_subset _ fun γ hγ => hS w hw γ (hΦ γ ?_)
  exact subset_tsupport _ hγ

/-- Sums over the group of smooth functions with common compact support are smooth. -/
theorem IsProperCocompact.contDiffOn_periodize (h : IsProperCocompact ι) {L : Set ℂ}
    (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) {Φ : Γ → ℂ → V}
    {n : WithTop ℕ∞} (hn : n ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))
    (hΦ : ∀ γ, ContDiff ℝ n (Φ γ)) (hs : ∀ γ, tsupport (Φ γ) ⊆ L) :
    ContDiffOn ℝ n (periodize ι Φ) upperHalfPlaneSet := fun z hz => by
  obtain ⟨S, -, hS⟩ := h.exists_finset_periodize (V := V) hL hLU hz
  refine (ContDiffAt.congr_of_eventuallyEq ?_ (hS Φ hs)).contDiffWithinAt
  exact ContDiffAt.sum fun γ _ => (hΦ γ).contDiffAt.comp z
    (((contDiffOn_moebius _).contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).of_le hn)

/-- The derivatives of a sum over the group are the sums of the derivatives. -/
theorem IsProperCocompact.dz_periodize (h : IsProperCocompact ι) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) {Φ : Γ → ℂ → V} (hΦ : ∀ γ, ContDiff ℝ 1 (Φ γ))
    (hs : ∀ γ, tsupport (Φ γ) ⊆ L) (hz : z ∈ upperHalfPlaneSet) :
    dz (periodize ι Φ) z = ∑ᶠ γ, deriv (moebius (ι γ)) z • dz (Φ γ) (moebius (ι γ) z) ∧
      dzbar (periodize ι Φ) z =
        ∑ᶠ γ, conj (deriv (moebius (ι γ)) z) • dzbar (Φ γ) (moebius (ι γ) z) := by
  obtain ⟨S, hSz, hS⟩ := h.exists_finset_periodize (V := V) hL hLU hz
  have h0 : ∀ γ ∉ S, dz (Φ γ) (moebius (ι γ) z) = 0 ∧ dzbar (Φ γ) (moebius (ι γ) z) = 0 :=
    fun γ hγ => dz_of_notMem_tsupport fun hmem => hγ (hSz γ (hs γ hmem))
  rw [(dz_congr (hS Φ hs)).1, (dz_congr (hS Φ hs)).2,
    finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => by_contra fun hn => hγ (by
      simp [(h0 γ hn).1]),
    finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => by_contra fun hn => hγ (by
      simp [(h0 γ hn).2])]
  have hd : ∀ γ, DifferentiableAt ℝ (fun w => Φ γ (moebius (ι γ) w)) z := fun γ =>
    ((hΦ γ).differentiable one_ne_zero _).comp z
      ((differentiableAt_moebius _ hz).restrictScalars ℝ)
  refine dz_eq_of_hasFDerivAt (HasFDerivAt.fun_sum fun γ _ => (hd γ).hasFDerivAt) fun v => ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have e := dz_comp (f := Φ γ) ((hΦ γ).differentiable one_ne_zero _)
    (differentiableAt_moebius (ι γ) hz)
  rw [fderiv_apply_eq_dz, show (fun w => Φ γ (moebius (ι γ) w)) = Φ γ ∘ moebius (ι γ) from rfl,
    e.1, e.2]

omit [NormedSpace ℂ V] in
/-- A sum over the group taken at a translated point is the sum of the shifted family. -/
theorem periodize_moebius (Φ : Γ → ℂ → V) (δ : Γ) (hz : z ∈ upperHalfPlaneSet) :
    periodize ι Φ (moebius (ι δ) z) = periodize ι (fun γ => Φ (γ * δ⁻¹)) z := by
  refine finsum_eq_of_bijective (· * δ) (Group.mulRight_bijective δ) fun γ => ?_
  simp only [map_mul, moebius_mul _ _ hz, mul_inv_cancel_right]

/-- **The cut-off function**: smooth, with compact support in the half-plane, with translates
summing to one. -/
theorem IsProperCocompact.exists_cutoff (h : IsProperCocompact ι) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ upperHalfPlaneSet ∧
        (∀ z, 0 ≤ χ z) ∧
      ∀ z ∈ upperHalfPlaneSet, periodize ι (fun _ => fun w => (χ w : ℂ)) z = 1 := by
  obtain ⟨K, hK, hKU, hcov⟩ := h.2
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK isOpen_upperHalfPlaneSet hKU
  obtain ⟨ψ, hψs, hψ, hψr⟩ := (isOpen_interior (s := L)).exists_contDiff_support_eq (n := ⊤)
  have hψ0 : ∀ w, 0 ≤ ψ w := fun w => (hψr ⟨w, rfl⟩).1
  have hts : tsupport ψ ⊆ L := by
    rw [tsupport, hψs]; exact closure_minimal interior_subset hL.isClosed
  set S : ℂ → ℝ := fun w => ∑ᶠ γ, ψ (moebius (ι γ) w) with hSdef
  have hfin : ∀ w ∈ upperHalfPlaneSet, ∃ T : Finset Γ,
      S =ᶠ[𝓝 w] fun v => ∑ γ ∈ T, ψ (moebius (ι γ) v) := by
    intro w hw
    obtain ⟨W, hW, hWn, hWU⟩ := exists_compact_between (isCompact_singleton (x := w))
      isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hw)
    obtain ⟨T, hT⟩ := h.exists_finset hW hWU hL hLU
    refine ⟨T, ?_⟩
    filter_upwards [mem_interior_iff_mem_nhds.1 (hWn rfl)] with v hv
    exact finsum_eq_sum_of_support_subset _ fun γ hγ => hT v hv γ (hts (subset_tsupport _ hγ))
  have hSpos : ∀ w ∈ upperHalfPlaneSet, 0 < S w := fun w hw => by
    obtain ⟨γ, hγ⟩ := hcov w hw
    obtain ⟨T, hT⟩ := h.exists_finset (isCompact_singleton (x := w)) (by simpa using hw) hL hLU
    have hne : ψ (moebius (ι γ) w) ≠ 0 := by
      rw [← Function.mem_support, hψs]; exact hKL hγ
    have : S w = ∑ γ ∈ T, ψ (moebius (ι γ) w) := finsum_eq_sum_of_support_subset _
      fun δ hδ => hT w rfl δ (hts (subset_tsupport _ hδ))
    rw [this]
    exact Finset.sum_pos' (fun δ _ => hψ0 _)
      ⟨γ, hT w rfl γ (hts (subset_tsupport _ hne)), lt_of_le_of_ne (hψ0 _) hne.symm⟩
  refine ⟨fun w => ψ w / S w, contDiff_iff_contDiffAt.2 fun w => ?_, ?_, ?_,
    fun w => div_nonneg (hψ0 w) (finsum_nonneg fun γ => hψ0 _), fun w hw => ?_⟩
  · by_cases hw : w ∈ upperHalfPlaneSet
    · obtain ⟨T, hT⟩ := hfin w hw
      refine hψ.contDiffAt.div (ContDiffAt.congr_of_eventuallyEq ?_ hT) (hSpos w hw).ne'
      exact ContDiffAt.sum fun γ _ => hψ.contDiffAt.comp w
        ((contDiffOn_moebius _).contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hw))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun hm => hw (hLU (hts hm))] with v hv
      simp [hv]
  · exact hL.of_isClosed_subset (isClosed_tsupport _)
      ((closure_mono fun w (hw : ψ w / S w ≠ 0) (hn : ψ w = 0) => hw (by simp [hn])).trans hts)
  · exact ((closure_mono fun w (hw : ψ w / S w ≠ 0) (hn : ψ w = 0) =>
      hw (by simp [hn])).trans hts).trans hLU
  · have hS : ∀ δ, S (moebius (ι δ) w) = S w := fun δ =>
      finsum_eq_of_bijective (· * δ) (Group.mulRight_bijective δ) fun γ => by
        rw [map_mul, moebius_mul _ _ hw]
    obtain ⟨T, hT⟩ := h.exists_finset (isCompact_singleton (x := w)) (by simpa using hw) hL hLU
    rw [periodize, finsum_eq_sum_of_support_subset (s := T) _ fun γ hγ => hT w rfl γ
      (hts (subset_tsupport _ fun hn => hγ (by simp [hn])))]
    simp only [hS, Complex.ofReal_div]
    rw [← Finset.sum_div, ← Complex.ofReal_sum, div_eq_one_iff_eq (by
      exact_mod_cast (hSpos w hw).ne')]
    exact congrArg _ (finsum_eq_sum_of_support_subset _
      fun δ hδ => hT w rfl δ (hts (subset_tsupport _ hδ))).symm

/-- **Unfolding.** The integral over the cut-off of the sum of the translates of a density with
compact support is the integral of the density. -/
theorem IsProperCocompact.integral_cutoff_periodize (h : IsProperCocompact ι) {χ : ℂ → ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ upperHalfPlaneSet)
    (hχ1 : ∀ z ∈ upperHalfPlaneSet, periodize ι (fun _ => fun w => (χ w : ℂ)) z = 1)
    {q : ℂ → V} (hq : Continuous q) (hqc : HasCompactSupport q)
        (hqU : tsupport q ⊆ upperHalfPlaneSet) :
    ∫ z, χ z • ∑ᶠ γ, ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) = ∫ z, q z := by
  classical
  obtain ⟨S₁, hS₁⟩ := h.exists_finset hχc.isCompact hχU hqc.isCompact hqU
  obtain ⟨S₂, hS₂⟩ := h.exists_finset hqc.isCompact hqU hχc.isCompact hχU
  set T := S₁ ∪ S₂.image (·⁻¹) with hT
  have hsum : ∀ z, χ z • ∑ᶠ γ, ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) =
      ∑ γ ∈ T, χ z • ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) := by
    intro z
    by_cases hz : χ z = 0
    · simp [hz]
    rw [finsum_eq_sum_of_support_subset (s := T) _ fun γ hγ => Finset.mem_union_left _
      (hS₁ z (subset_tsupport _ hz) γ (subset_tsupport _ fun hn => hγ (by simp [hn]))),
      Finset.smul_sum]
  have hint : ∀ γ ∈ T, Integrable fun z =>
      χ z • ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) := by
    intro γ _
    have hd : ContinuousOn (fun z => deriv (moebius (ι γ)) z) upperHalfPlaneSet :=
      ((differentiableOn_halfPlane_moebius (ι γ)).analyticOnNhd
        isOpen_upperHalfPlaneSet).deriv.continuousOn
    refine Continuous.integrable_of_hasCompactSupport ?_ hχc.smul_right
    refine ContinuousOn.continuous_of_tsupport_subset (hχ.continuousOn.smul
      ((hd.norm.pow 2).smul (hq.comp_continuousOn (contDiffOn_moebius _).continuousOn)))
      isOpen_upperHalfPlaneSet ((tsupport_smul_subset_left _ _).trans hχU)
  rw [funext hsum, integral_finsetSum _ hint]
  have hstep : ∀ γ ∈ T, ∫ z, χ z • ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) =
      ∫ z, χ (moebius (ι γ⁻¹) z) • q z := by
    intro γ _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := upperHalfPlaneSet) fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχU hm)],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := upperHalfPlaneSet)
        (f := fun z => χ (moebius (ι γ⁻¹) z) • q z) fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hqU hm)],
      ← setIntegral_comp_moebius (ι γ) fun z => χ (moebius (ι γ⁻¹) z) • q z]
    refine setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z hz => ?_
    simp only [map_inv, moebius_inv_moebius _ hz, smul_comm (χ z)]
  have hint2 : ∀ γ ∈ T, Integrable fun z => χ (moebius (ι γ⁻¹) z) • q z := fun γ _ =>
    Continuous.integrable_of_hasCompactSupport (ContinuousOn.continuous_of_tsupport_subset
      ((hχ.comp_continuousOn (contDiffOn_moebius _).continuousOn).smul hq.continuousOn)
      isOpen_upperHalfPlaneSet ((tsupport_smul_subset_right _ _).trans hqU)) hqc.smul_left
  rw [Finset.sum_congr rfl hstep, ← integral_finsetSum _ hint2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : q z = 0
  · simp [hz]
  have hzU := hqU (subset_tsupport _ hz)
  simp only [← Finset.sum_smul]
  rw [← Finset.sum_image (f := fun γ => χ (moebius (ι γ) z)) fun a _ b _ e => inv_injective e]
  suffices ∑ γ ∈ T.image (·⁻¹), χ (moebius (ι γ) z) = 1 by rw [this, one_smul]
  have e := hχ1 z hzU
  rw [periodize, finsum_eq_sum_of_support_subset (s := T.image (·⁻¹)) _ fun γ hγ => by
    refine Finset.mem_image.2 ⟨γ⁻¹, Finset.mem_union_right _ (Finset.mem_image.2
      ⟨γ, hS₂ z (subset_tsupport _ hz) γ (subset_tsupport _ fun hn => hγ (by simp [hn])), rfl⟩),
      inv_inv γ⟩] at e
  exact_mod_cast e

/-- **The weight.** A measure on the half-plane whose lower integral of an invariant density is a
finite multiple of that over the cut-off and which bounds the area on every compact set. -/
theorem IsProperCocompact.exists_weight (h : IsProperCocompact ι) {χ : ℂ → ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ upperHalfPlaneSet)
    (hχ0 : ∀ z, 0 ≤ χ z)
    (hχ1 : ∀ z ∈ upperHalfPlaneSet, periodize ι (fun _ => fun w => (χ w : ℂ)) z = 1) :
    ∃ (ν : Measure ℂ) (M : ℝ≥0∞), M ≠ ⊤ ∧ ν ≪ volume.restrict upperHalfPlaneSet ∧
      (∀ q : ℂ → ℝ≥0∞, AEMeasurable q (volume.restrict upperHalfPlaneSet) →
        (∀ γ, ∀ z ∈ upperHalfPlaneSet, ‖deriv (moebius (ι γ)) z‖ₑ ^ 2 * q (moebius (ι γ) z) = q z) →
        ∫⁻ z, q z ∂ν = M * ∫⁻ z in upperHalfPlaneSet, ENNReal.ofReal (χ z) * q z) ∧
      ∀ L, IsCompact L → L ⊆ upperHalfPlaneSet →
        ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ volume.restrict L ≤ C • ν := by
  have := h.countable
  obtain ⟨ε, hε, hεsum⟩ := ENNReal.exists_pos_sum_of_countable (ι := Γ) one_ne_zero
  set w : ℂ → ℝ≥0∞ := fun z =>
    ∑' γ, (ε γ : ℝ≥0∞) * ENNReal.ofReal (χ (moebius (ι γ) z)) with hw
  have hwm : Measurable w := Measurable.tsum fun γ =>
    (hχ.measurable.comp (measurable_moebius _)).ennreal_ofReal.const_mul _
  refine ⟨(volume.restrict upperHalfPlaneSet).withDensity w, ∑' γ, (ε γ : ℝ≥0∞),
    (hεsum.trans ENNReal.one_lt_top).ne, withDensity_absolutelyContinuous _ _, ?_, ?_⟩
  · intro q hq hinv
    rw [lintegral_withDensity_eq_lintegral_mul₀ hwm.aemeasurable hq]
    simp only [Pi.mul_apply, hw, ← ENNReal.tsum_mul_right]
    rw [lintegral_tsum (f := fun γ z => (ε γ : ℝ≥0∞) * ENNReal.ofReal (χ (moebius (ι γ) z)) * q z)
      fun γ => (((hχ.measurable.comp
      (measurable_moebius _)).ennreal_ofReal.const_mul _).aemeasurable).fun_mul hq]
    refine tsum_congr fun γ => ?_
    simp only [mul_assoc, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    congr 1
    rw [← setLIntegral_comp_moebius (ι γ⁻¹)]
    refine setLIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z hz => ?_
    simp only [map_inv, moebius_moebius_inv _ hz]
    rw [← map_inv, mul_left_comm, hinv γ⁻¹ z hz]
  · intro L hL hLU
    obtain ⟨S, hS⟩ := h.exists_finset hL hLU hχc.isCompact hχU
    classical
    set c : ℝ≥0 := (insert 1 S).inf' (Finset.insert_nonempty _ _) ε with hc
    have hcpos : 0 < c := (Finset.lt_inf'_iff _).2 fun γ _ => hε γ
    refine ⟨((c : ℝ≥0∞))⁻¹, ENNReal.inv_ne_top.2 (by exact_mod_cast hcpos.ne'),
      Measure.le_intro fun s hs _ => ?_⟩
    rw [Measure.smul_apply, withDensity_apply _ hs, smul_eq_mul, Measure.restrict_apply hs]
    have hlow : ∀ z ∈ s ∩ L, (c : ℝ≥0∞) ≤ w z := fun z hz => by
      have e := hχ1 z (hLU hz.2)
      rw [periodize, finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ =>
        hS z hz.2 γ (subset_tsupport _ fun hn => hγ (by simp [hn]))] at e
      have e' : ∑ γ ∈ S, χ (moebius (ι γ) z) = 1 := by exact_mod_cast e
      calc (c : ℝ≥0∞) = ∑ γ ∈ S, (c : ℝ≥0∞) * ENNReal.ofReal (χ (moebius (ι γ) z)) := by
            rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun γ _ => hχ0 _, e',
              ENNReal.ofReal_one, mul_one]
        _ ≤ ∑ γ ∈ S, (ε γ : ℝ≥0∞) * ENNReal.ofReal (χ (moebius (ι γ) z)) :=
            Finset.sum_le_sum fun γ hγ => by
              gcongr
              exact Finset.inf'_le _ (Finset.mem_insert_of_mem hγ)
        _ ≤ w z := ENNReal.sum_le_tsum S
    calc volume (s ∩ L)
        = (c : ℝ≥0∞)⁻¹ * ∫⁻ _ in s ∩ L, (c : ℝ≥0∞) := by
          rw [setLIntegral_const, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hcpos.ne')
            ENNReal.coe_ne_top, one_mul]
      _ ≤ (c : ℝ≥0∞)⁻¹ * ∫⁻ z in s, w z ∂volume.restrict upperHalfPlaneSet := by
          refine mul_le_mul' le_rfl ?_
          rw [Measure.restrict_restrict hs]
          refine (setLIntegral_mono' (hs.inter hL.measurableSet) hlow).trans
            (lintegral_mono_set fun z hz => ⟨hz.1, hLU hz.2⟩)

end Group

end LowDimensionalTopology.TwistedHodge
