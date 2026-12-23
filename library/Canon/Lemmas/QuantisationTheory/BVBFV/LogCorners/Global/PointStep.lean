/-
Integrating one bulk point out keeps logarithmic corners.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.BulkPoint.Fibre
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.ChartSums
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.PointWeight
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The step over one bulk point

Near given configurations the manifold is covered by finitely many charts of patches which agree
there.  So the last bulk point integrated out is a finite sum of integrals over the half space in
patches, and has logarithmic corners with the form.

## Main results

* `QuantisationTheory.BVBFV.Patch.exists_pointFibre_eq`
* `QuantisationTheory.BVBFV.IsBulkLogForm.pointFibre`
-/

open Set Filter Function MeasureTheory Manifold
open BVBFV (ConfigurationVector PolarisedManifold)
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- Finite sums. -/
theorem IsHalfSpaceLogForm.finsetSum {P : Type} [DecidableEq P] [Fintype P] {wall : Finset P}
    {n q : ℕ} {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {ι : Type*} (t : Finset ι)
    {Ω : ι → (P → EuclideanSpace ℝ (Fin (n + 1))) →
      (P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ i ∈ t, IsHalfSpaceLogForm wall U (Ω i)) :
    IsHalfSpaceLogForm wall U fun X => ∑ i ∈ t, Ω i X := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact isHalfSpaceLogForm_of_isLogSmoothOn fun 𝒯 c₀ _ _ => ⟨univ, isOpen_univ, trivial,
      (isLogSmoothOn_of_contDiffOn (contDiffOn_const (c := 0))).congr fun c _ => by
        ext; simp [ModelTree.pullbackForm]⟩
  | insert a t ha ih =>
    simpa only [Finset.sum_insert ha] using (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {n K m q : ℕ} {Q : PolarisedManifold n}
  {γ : (Fin (K + 1) → Q.M) → (Fin m → Q.N) →
    ConfigurationVector n (K + 1) m [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ}

/-- **The last bulk point integrated out in patches**: near finitely many points of a patch it is
a finite sum of integrals over the half space in patches which agree there with the given one. -/
theorem Patch.exists_pointFibre_eq (hn : 1 ≤ n) (hN : Nonempty Q.N) (hγ : IsBulkLogForm γ)
    (C : Patch Q) {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : A.Finite)
    (hAC : ∀ a ∈ A, a ∈ C.domain ∧ 0 ≤ a 0) :
    ∃ (t : Finset Q.M) (C' : t → Patch Q) (ρ : t → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (O : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      IsOpen O ∧ A ⊆ O ∧ (∀ i, O ⊆ (C' i).domain ∧ ContDiff ℝ ∞ (ρ i) ∧
        HasCompactSupport (ρ i) ∧ tsupport (ρ i) ⊆ (C' i).domain) ∧
      ∀ X : Fin K ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1)), (∀ i, X i ∈ O) →
        (∀ w, 0 < X (Sum.inl w) 0) → (∀ b, X (Sum.inr b) 0 = 0) → Injective X →
        (∀ c, IntegrableOn (fun y => ((chartPartition (𝓡∂ (n + 1)) Q.M).1 c
            ((extChartAt (𝓡∂ (n + 1)) c).symm y) *
              chartJac (𝓡∂ (n + 1)) c ((extChartAt (𝓡∂ (n + 1)) c).symm y)) •
            pointDensity γ (C.bulkPoints X) (C.boundaryPoints X)
              ((extChartAt (𝓡∂ (n + 1)) c).symm y)) (extChartAt (𝓡∂ (n + 1)) c).target volume) ∧
        C.modelForm (pointFibre γ) X = ∑ i, halfSpaceFibre (ρ i) ((C' i).splitForm γ) X := by
  classical
  choose C₁ O₁ U x₀ v hO hAO hOC hM hN' hU hUC hv hchart hp hpU using C.exists_piece hn hN hA hAC
  let W : Q.M → Set Q.M := fun p => (extChartAt (𝓡∂ (n + 1)) (x₀ p)).source ∩
    extChartAt (𝓡∂ (n + 1)) (x₀ p) ⁻¹' ((fun y => y + v p) ⁻¹' U p)
  have hW : ∀ p, IsOpen (W p) := fun p => (continuousOn_extChartAt (x₀ p)).isOpen_inter_preimage
    (isOpen_extChartAt_source (x₀ p)) ((hU p).preimage (continuous_add_const (v p)))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW fun p _ =>
    mem_iUnion.2 ⟨p, hp p, hpU p⟩
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ (n + 1)) isClosed_univ
    (fun i : t => W i) (fun i => hW i) (ht.trans fun p hp => by
      obtain ⟨i, hi, hip⟩ := mem_iUnion₂.1 hp
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hip⟩)
  choose ρ hρ hρc hρC hρX using fun i : t => (C₁ i).exists_chart_weight γ (hU i) (hUC i) (hv i)
    (hchart i) (φ i).contMDiff (hφ i)
  refine ⟨t, fun i => C₁ i, ρ, ⋂ i : t, O₁ i, isOpen_iInter_of_finite fun i => hO i,
    subset_iInter fun i => hAO i, fun i => ⟨(iInter_subset _ i).trans (hOC i), hρ i, hρc i, hρC i⟩,
    fun X hX hbulk hwall hinj => ?_⟩
  have hXi : ∀ (i : t) j, X j ∈ (C₁ i).domain := fun i j => hOC i (mem_iInter.1 (hX j) i)
  have hcong := fun i : t => C.configuration_congr (hO i) (hM i) (hN' i)
    (fun j => mem_iInter.1 (hX j) i) hwall
  have hcore := fun i : t => hρX i X (hXi i) hbulk hwall
    (integrableOn_fibreIntegrand (hρ i) (hρc i) (hρC i)
      ((C₁ i).isHalfSpaceLogForm_splitForm hγ) ((C₁ i).splitForm_wallTangent γ) (hXi i)
      (fun j hj => by
        rcases j with w | b
        · exact hbulk w
        · simp at hj)
      (fun j hj => by
        rcases j with w | b
        · simp at hj
        · exact hwall b) hinj)
  simp only [(hcong _).1, (hcong _).2.1, (hcong _).2.2] at hcore
  have hsum : ∀ p, ∑ i : t, φ i p = 1 := fun p => by
    rw [← finsum_eq_sum_of_fintype]
    exact φ.sum_eq_one (mem_univ p)
  have hsupp : ∀ i : t, support (φ i) ⊆ (extChartAt (𝓡∂ (n + 1)) (x₀ i)).source :=
    fun i p hp => (hφ i (subset_tsupport _ hp)).1
  refine ⟨fun c => ?_, ?_⟩
  · set ρc := (chartPartition (𝓡∂ (n + 1)) Q.M).1 c
    have hρs : support ρc ⊆ (extChartAt (𝓡∂ (n + 1)) c).source := by
      rw [extChartAt_source]
      exact (subset_tsupport _).trans ((chartPartition (𝓡∂ (n + 1)) Q.M).2 c)
    have hpieces := fun i : t => integrableOn_chart_congr (c := c) (c' := x₀ i)
      (f := fun p => ρc p * φ i p)
      (fun p hp => ⟨hρs (left_ne_zero_of_mul hp), hsupp i (right_ne_zero_of_mul hp)⟩)
      (integrableOn_chart_mul ρc.contMDiff.continuous (B := 1) (fun p => abs_le.2
        ⟨by linarith [(chartPartition (𝓡∂ (n + 1)) Q.M).1.nonneg c p],
          (chartPartition (𝓡∂ (n + 1)) Q.M).1.le_one c p⟩) (hcore i).1)
    refine (integrable_finsetSum Finset.univ fun i _ => hpieces i).congr (ae_of_all _ fun y => ?_)
    simp only [← Finset.sum_smul, ← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
  · have h := finsum_chartIntegral_eq_sum (μ := volume) (fun i : t => φ i) (fun i => x₀ i) hsum
      hsupp fun i => (hcore i).1
    rw [Finset.sum_congr rfl fun i _ => (hcore i).2, Patch.modelForm, BVBFV.pointFibre, h]
    refine ContinuousAlternatingMap.ext fun w => ?_
    simp

/-- **Integrating the last bulk point out keeps logarithmic corners.** -/
theorem IsBulkLogForm.pointFibre (hn : 1 ≤ n) (hN : Nonempty Q.N) (hγ : IsBulkLogForm γ) :
    IsBulkLogForm (pointFibre γ) := fun C 𝒯 c₀ hc₀ hU => by
  classical
  obtain ⟨t, C', ρ, O, hO, hcO, hC', heq⟩ := C.exists_pointFibre_eq hn hN hγ
    (finite_range (𝒯.position c₀)) (by
      rintro _ ⟨i, rfl⟩
      refine ⟨hU i, ?_⟩
      by_cases hi : i ∈ boundaryWall K m
      · exact (𝒯.position_apply_zero_of_mem hi c₀).ge
      · rw [𝒯.position_apply_zero]
        exact mul_nonneg (𝒯.ratio_nonneg hc₀.1) (hc₀.2.1 i hi).le)
  have hsum : IsHalfSpaceLogForm (boundaryWall K m) O
      fun X => ∑ i, halfSpaceFibre (ρ i) ((C' i).splitForm γ) X :=
    IsHalfSpaceLogForm.finsetSum _ fun i _ => (isHalfSpaceLogForm_halfSpaceFibre
      (C' i).isOpen_domain (hC' i).2.1 (hC' i).2.2.1 (hC' i).2.2.2
      ((C' i).isHalfSpaceLogForm_splitForm hγ) ((C' i).splitForm_wallTangent γ)).mono (hC' i).1
  refine (hsum.congr hO fun 𝒯' c hc hcO' => ?_) 𝒯 c₀ hc₀ fun i => hcO (mem_range_self i)
  simp only [ModelTree.pullbackForm]
  rw [(heq _ hcO' (fun w => 𝒯'.position_apply_zero_pos hc.1 hc.2 (by simp))
    (fun b => 𝒯'.position_apply_zero_of_mem (by simp) c) (𝒯'.position_injective hc.1 hc.2)).2]

end QuantisationTheory.BVBFV

end
