/-
Series of forms with support in a compact part of a chart.
-/
import Canon.Lemmas.Manifold.Integral.WedgeNondegenerate
import Canon.Lemmas.Manifold.LocalCohomology.SupportedForm
import Canon.Lemmas.QuantisationTheory.BVBFV.OneFieldState
import Canon.Lemmas.RibbonGraph.Cutoff
import Canon.Lemmas.StatementNotions.BVBFV.ProductSeries.CompactSeries
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Series of forms in a chart

A smooth form with support in a compact part of the domain of a chart is the sum of a series in
multiples of finitely many forms by functions bounded by one.  The coefficients are the pairings
with smooth forms of complementary degree.

## Main results

* `StatementNotions.BVBFV.exists_dualForms`: dual families of alternating maps.
* `StatementNotions.BVBFV.integral_eq_setIntegral_formInChartB`: integrals of forms supported in a
  chart.
* `StatementNotions.BVBFV.exists_chartSeries`: **the series.**

This file contains lemmas and auxiliary definitions only.
-/

open Module MeasureTheory Set Filter Manifold Manifold.LocalCohomology
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- **Dual families** of alternating maps of complementary degrees. -/
theorem exists_dualForms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p q : ℕ} (b : Basis (Fin (p + q)) ℝ E) :
    ∃ (m : ℕ) (a : Fin m → E [⋀^Fin q]→L[ℝ] ℝ) (a' : Fin m → E [⋀^Fin p]→L[ℝ] ℝ),
      ∀ β : E [⋀^Fin q]→L[ℝ] ℝ, β = ∑ i, wedgeAt (a' i) β b • a i := by
  have : FiniteDimensional ℝ (E [⋀^Fin q]→L[ℝ] ℝ) := by
    let φ : (E [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin q => E) ℝ :=
      { toFun := fun a => a.toAlternatingMap.toMultilinearMap
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective φ fun a b h =>
      ContinuousAlternatingMap.ext fun v => DFunLike.congr_fun h v
  let B : (E [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] (E [⋀^Fin p]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun β a => wedgeAt a β b)
      (fun β β' a => by rw [WedgeAlgebra.wedgeAt_add_right]; rfl)
      (fun r β a => by rw [WedgeAlgebra.wedgeAt_smul_right]; rfl)
      (fun β a a' => by rw [WedgeAlgebra.wedgeAt_add_left]; rfl)
      (fun r β a => by rw [WedgeAlgebra.wedgeAt_smul_left]; rfl)
  have hB : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun β hβ => by_contra fun hne => ?_
    obtain ⟨a, ha⟩ := WedgeAlgebra.exists_wedgeAt_ne_zero
      (by rw [finrank_eq_card_basis b, Fintype.card_fin]) hne
    refine ha (ContinuousAlternatingMap.ext fun u => ?_)
    refine (alternatingMap_eq_det_smul b (wedgeAt a β).toAlternatingMap u).trans ?_
    exact smul_eq_zero_of_right _ (LinearMap.congr_fun hβ a)
  let w := finBasis ℝ (E [⋀^Fin q]→L[ℝ] ℝ)
  choose a' ha' using fun i => LinearMap.flip_surjective_iff₁.2 hB (w.coord i)
  refine ⟨_, w, a', fun β => ?_⟩
  conv_lhs => rw [← w.sum_repr β]
  exact Finset.sum_congr rfl fun i _ => congrArg (· • w i) (LinearMap.congr_fun (ha' i) β).symm

variable {n : ℕ} {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]

/-- **The integral of a form which is zero outside the domain of a chart.** -/
theorem integral_eq_setIntegral_formInChartB (o : Manifold.Orientation (𝓡 n) N) {k : ℕ}
    (hk : k = finrank ℝ (EuclideanSpace ℝ (Fin n))) (c : N)
    {η : (x : N) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η)
    (h0 : ∀ x ∉ (extChartAt (𝓡 n) c).source, η x = 0) :
    Manifold.integral (𝓡 n) o η = ∫ z in (extChartAt (𝓡 n) c).target,
      frameSign (o.toFun ((extChartAt (𝓡 n) c).symm z))
          (chartFrame (𝓡 n) c ((extChartAt (𝓡 n) c).symm z)) *
        formInChartB (𝓡 n) c η z (fun i => finBasis ℝ _ (Fin.cast hk i))
      ∂(finBasis ℝ (EuclideanSpace ℝ (Fin n))).addHaar := by
  have hrange : ∀ z, range (𝓡 n) ∈ 𝓝 z := fun z => by simp
  have hDg : ∀ z ∈ (extChartAt (𝓡 n) c).target,
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) c).symm z =
        tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm z)
          ((extChartAt (𝓡 n) c).symm z) := fun z hz => by
    have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n)
      (show (extChartAt (𝓡 n) c).symm z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) c).source by
        rw [← extChartAt_source (𝓡 n) c]; exact (extChartAt (𝓡 n) c).map_target hz)
    rw [(extChartAt (𝓡 n) c).right_inv hz] at h
    rw [← h, mfderivWithin_of_mem_nhds (hrange z)]
  rw [integral_eq_setIntegral_of_null (𝓡 n) o hη.continuousInCharts hk (finBasis ℝ _)
    (isOpen_extChartAt_target c).measurableSet
    (fun z hz => (mdifferentiableWithinAt_extChartAt_symm hz).mdifferentiableAt (hrange z))
    (extChartAt (𝓡 n) c).symm.injOn fun x => ?_]
  · refine setIntegral_congr_fun (isOpen_extChartAt_target c).measurableSet fun z hz => ?_
    simp only [hDg z hz]
    rw [formInChart_apply]
    rfl
  · refine measure_mono_null (fun y hy => ?_) measure_empty
    exact hy.2.1 (h0 _ fun h =>
      hy.2.2 ⟨_, (extChartAt (𝓡 n) c).map_source h, (extChartAt (𝓡 n) c).left_inv h⟩)

/-- A function which is locally constant on an open set times a smooth function supported there is
smooth. -/
theorem contDiff_mul_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {ε φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hU : tsupport φ ⊆ U)
    (hε : ∀ z ∈ U, ∀ᶠ z' in 𝓝 z, ε z' = ε z) : ContDiff ℝ ∞ fun z => ε z * φ z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ U
  · exact (contDiffAt_const.mul hφ.contDiffAt).congr_of_eventuallyEq
      ((hε z hz).mono fun z' h => congrArg (· * φ z') h)
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hU h)] with z' h
    rw [h]
    exact mul_zero _

open Classical in
/-- The form with a given reading in a chart, zero outside its domain. -/
def extendedForm {q : ℕ} (c : N)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ) (y : N) :
    TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ :=
  if y ∈ (extChartAt (𝓡 n) c).source then chartForm (𝓡 n) c ψ y else 0

omit [T2Space N] [CompactSpace N] in
/-- It has the given reading in the domain of the chart. -/
theorem extendedForm_of_mem {q : ℕ} {c y : N} (hy : y ∈ (extChartAt (𝓡 n) c).source)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ) :
    extendedForm c ψ y = chartForm (𝓡 n) c ψ y :=
  if_pos hy

omit [T2Space N] [CompactSpace N] in
/-- It is zero outside the domain of the chart. -/
theorem extendedForm_of_notMem {q : ℕ} {c y : N} (hy : y ∉ (extChartAt (𝓡 n) c).source)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ) :
    extendedForm c ψ y = 0 :=
  if_neg hy

omit [CompactSpace N] in
/-- It is smooth if the reading is smooth with compact support in the chart. -/
theorem isSmoothForm_extendedForm {q : ℕ} {c : N}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    (hCt : C ⊆ (extChartAt (𝓡 n) c).target) (h0 : ∀ z ∉ C, ψ z = 0) :
    IsSmoothForm (𝓡 n) (extendedForm c ψ) := by
  obtain ⟨η, hη, h1, h2⟩ := exists_isSmoothForm_chartForm hψ hC hCt h0
  convert hη using 1
  funext y
  by_cases hy : y ∈ (extChartAt (𝓡 n) c).source
  · rw [extendedForm_of_mem hy, (h1 y hy).1]
  · rw [extendedForm_of_notMem hy, (h2 y hy).1]

omit [T2Space N] [CompactSpace N] in
/-- Multiples of the reading. -/
theorem extendedForm_smul {q : ℕ} (c : N) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ) (y : N) :
    extendedForm c (fun z => g z • ψ z) y = g (extChartAt (𝓡 n) c y) • extendedForm c ψ y := by
  by_cases hy : y ∈ (extChartAt (𝓡 n) c).source
  · rw [extendedForm_of_mem hy, extendedForm_of_mem hy]
    rfl
  · rw [extendedForm_of_notMem hy, extendedForm_of_notMem hy, smul_zero]

omit [T2Space N] [CompactSpace N] in
/-- It has the given reading. -/
theorem formInChartB_extendedForm {q : ℕ} (c : N)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    formInChartB (𝓡 n) c (extendedForm c ψ) z = ψ z := by
  refine (ContinuousAlternatingMap.ext fun v => ?_).trans (formInChartB_chartForm c ψ hz)
  rw [formInChart_apply, formInChart_apply,
    extendedForm_of_mem ((extChartAt (𝓡 n) c).map_target hz)]

/-- **Series of forms** which are zero outside a compact part of the domain of a chart. -/
theorem exists_chartSeries (o : Manifold.Orientation (𝓡 n) N) {p q : ℕ} (hpq : p + q = n) (c : N)
    {K : Set N} (hK : IsCompact K) (hKc : K ⊆ (extChartAt (𝓡 n) c).source) :
    ∃ (m : ℕ) (θ : Fin m → (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
      (γ : Fin m → (Fin n → ℤ) × Bool → (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
      (h : (Fin n → ℤ) × Bool → N → ℝ),
      (∀ i, IsSmoothForm (𝓡 n) (θ i)) ∧ (∀ i e, IsSmoothForm (𝓡 n) (γ i e)) ∧
      (∀ e y, |h e y| ≤ 1) ∧ (∀ i e, IsSmoothForm (𝓡 n) fun y => h e y • θ i y) ∧
      ∀ β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) β →
        (∀ y ∉ K, β y = 0) →
        (∀ i, Summable fun e => |formPairing o (γ i e) β|) ∧
        (∀ i, IsSmoothForm (𝓡 n) fun y => (∑' e, formPairing o (γ i e) β * h e y) • θ i y) ∧
        ∀ y, β y = ∑ i, (∑' e, formPairing o (γ i e) β * h e y) • θ i y := by
  classical
  have hk : p + q = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rwa [finrank_euclideanSpace_fin]
  set e := extChartAt (𝓡 n) c with he
  have hC : IsCompact (e '' K) := hK.image_of_continuousOn ((continuousOn_extChartAt c).mono hKc)
  obtain ⟨L, hL, hCL, hLt⟩ := exists_compact_between hC (isOpen_extChartAt_target c)
    (e.mapsTo.mono_left hKc).image_subset
  obtain ⟨φ, hφ, -, h1, h0⟩ := exists_contDiff_one_nhds_of_subset_interior hC.isClosed hCL
  have hφ1 : ∀ z ∈ e '' K, φ z = 1 := fun z hz => h1.self_of_nhdsSet _ hz
  have hsupp : tsupport φ ⊆ L := closure_minimal (fun w hw => by_contra fun h => hw (h0 w h))
    hL.isClosed
  set b₀ := finBasis ℝ (EuclideanSpace ℝ (Fin n))
  set b : Basis (Fin (p + q)) ℝ (EuclideanSpace ℝ (Fin n)) := b₀.reindex (finCongr hk.symm)
  obtain ⟨m, a, a', ha⟩ := exists_dualForms b
  obtain ⟨t, κ, ht, ht1, hser⟩ := exists_trigSeries finrank_euclideanSpace_fin b₀.addHaar hL
  set ε : EuclideanSpace ℝ (Fin n) → ℝ := fun z =>
    frameSign (o.toFun (e.symm z)) (chartFrame (𝓡 n) c (e.symm z)) with hε
  have hεl : ∀ z ∈ e.target, ∀ᶠ z' in 𝓝 z, ε z' = ε z := fun z hz =>
    (continuousAt_extChartAt_symm'' hz).eventually
      (frameSign_chartFrame_eventuallyEq (𝓡 n) o (e.map_target hz))
  have hε1 : ∀ z, ε z * ε z = 1 := fun z => by
    simp only [hε, frameSign]
    split_ifs <;> norm_num
  set G : Fin m → (Fin n → ℤ) × Bool → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ := fun i j z => (κ * (ε z * (t j z * φ z))) • a' i
  have hG : ∀ i j, IsSmoothForm (𝓡 n) (extendedForm c (G i j)) := fun i j =>
    isSmoothForm_extendedForm ((contDiff_const.mul (contDiff_mul_of_eventuallyEq ((ht j).mul hφ)
      (((tsupport_mul_subset_right).trans hsupp).trans hLt) hεl)).smul contDiff_const) hL hLt
      fun z hz => by simp [G, h0 z hz]
  refine ⟨m, fun i => extendedForm c fun z => φ z • a i, fun i j => extendedForm c (G i j),
    fun j y => t j (e y), fun i => ?_, hG, fun j y => ht1 j _, fun i j => ?_, fun β hβ hβ0 => ?_⟩
  · exact isSmoothForm_extendedForm (hφ.smul contDiff_const) hL hLt fun z hz => by
      rw [h0 z hz, zero_smul]
  · simp only [he, ← extendedForm_smul]
    exact isSmoothForm_extendedForm ((ht j).smul (hφ.smul contDiff_const)) hL hLt fun z hz => by
      rw [h0 z hz, zero_smul, smul_zero]
  set f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ := fun i z =>
    wedgeAt (a' i) (indicator e.target (formInChartB (𝓡 n) c β) z) b with hfdef
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := fun i => by
    obtain ⟨B, hB⟩ := WedgeAlgebra.exists_continuousBilinear_wedgeAt
      (E := EuclideanSpace ℝ (Fin n)) (A := ℝ) (p := p) (q := q)
    simp only [hfdef, ← hB]
    exact (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ ⇑b).contDiff.comp
      ((B (a' i)).contDiff.comp (contDiff_indicator_formInChartB hβ hK hKc hβ0))
  have hf0 : ∀ i, ∀ z ∉ e '' K, f i z = 0 := fun i z hz => by
    have h : indicator e.target (formInChartB (𝓡 n) c β) z =
        (0 : ℝ) • indicator e.target (formInChartB (𝓡 n) c β) z := by
      rw [zero_smul]
      refine indicator_apply_eq_zero.2 fun hzt => ContinuousAlternatingMap.ext fun v => ?_
      rw [formInChart_apply, hβ0 _ fun h => hz ⟨_, h, e.right_inv hzt⟩]
      rfl
    rw [hfdef]
    dsimp only
    rw [h, WedgeAlgebra.wedgeAt_smul_right]
    exact zero_mul _
  have hφf : ∀ i z, φ z * f i z = f i z := fun i z => by
    by_cases hz : z ∈ e '' K
    · rw [hφ1 z hz, one_mul]
    · rw [hf0 i z hz, mul_zero]
  have hcoef : ∀ i j, formPairing o (extendedForm c (G i j)) β =
      κ * ∫ z, t j z * f i z ∂b₀.addHaar := fun i j => by
    rw [formPairing, integral_eq_setIntegral_formInChartB o hk c
      (WedgeAlgebra.isSmoothForm_wedgeForms (hG i j) hβ) fun y hy => ?_]
    · rw [setIntegral_congr_fun (isOpen_extChartAt_target c).measurableSet
        (g := fun z => κ * (t j z * f i z)) fun z hz => ?_,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_, integral_const_mul]
      · rw [hf0 i z, mul_zero, mul_zero]
        exact fun h => hz (hLt (interior_subset (hCL h)))
      · have h : (fun i => b₀ (Fin.cast hk i)) = ⇑b := funext fun i => by simp [b]
        have hw : wedgeAt (G i j z) (formInChartB (𝓡 n) c β z) b =
            κ * (ε z * (t j z * φ z)) * f i z := by
          rw [WedgeAlgebra.wedgeAt_smul_left, hfdef]
          dsimp only
          rw [indicator_of_mem hz]
          rfl
        dsimp only
        rw [WedgeAlgebra.formInChartB_wedgeForms, formInChartB_extendedForm c _ hz, h]
        refine (congrArg (ε z * ·) hw).trans ?_
        linear_combination (κ * t j z * φ z * f i z) * hε1 z + κ * t j z * hφf i z
    · exact (congrArg (fun a : EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ => wedgeAt a (β y))
        ((extendedForm_of_notMem hy (G i j)).trans (zero_smul ℝ 0).symm)).trans
          ((WedgeAlgebra.wedgeAt_smul_left 0 _ _).trans (zero_smul ℝ _))
  have hs := fun i => hser (f i) (hf i) fun z hz => hf0 i z fun h => hz (interior_subset (hCL h))
  have key : ∀ i y, (∑' j, formPairing o (extendedForm c (G i j)) β * t j (e y)) •
      extendedForm c (fun z => φ z • a i) y = extendedForm c (fun z => f i z • a i) y := by
    intro i y
    simp only [hcoef]
    rw [extendedForm_smul, extendedForm_smul, smul_smul]
    refine congrArg (· • extendedForm c (fun _ => a i) y) ?_
    by_cases hz : e y ∈ L
    · rw [((hs i).2 _ hz).tsum_eq, mul_comm]
      exact hφf i _
    · rw [h0 _ hz, mul_zero, hf0 i _ fun h => hz (interior_subset (hCL h))]
  refine ⟨fun i => by simpa only [hcoef] using (hs i).1, fun i => ?_, fun y => ?_⟩
  · simp only [key]
    exact isSmoothForm_extendedForm ((hf i).smul contDiff_const) hC
      (hCL.trans (interior_subset.trans hLt)) fun z hz => by rw [hf0 i z hz, zero_smul]
  · simp only [key]
    by_cases hy : y ∈ e.source
    · refine (chartForm_formInChartB c β hy).symm.trans (ContinuousAlternatingMap.ext fun v => ?_)
      have h : formInChartB (𝓡 n) c β (e y) = ∑ i, f i (e y) • a i := by
        refine (ha _).trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [hfdef]
        dsimp only
        rw [indicator_of_mem (e.map_source hy)]
      simp only [extendedForm_of_mem hy]
      rw [ContinuousAlternatingMap.sum_apply]
      refine (congrArg (fun b : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ =>
        b fun i => tangentCoordChange (𝓡 n) y c y (v i)) h).trans ?_
      rw [ContinuousAlternatingMap.sum_apply]
      rfl
    · simp [extendedForm_of_notMem hy, hβ0 y fun h => hy (hKc h)]

end StatementNotions.BVBFV
