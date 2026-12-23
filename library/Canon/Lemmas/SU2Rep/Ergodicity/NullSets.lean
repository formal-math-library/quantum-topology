/-
Null sets of the Liouville measure in the charts of trace functions.
-/
import Canon.Lemmas.Casson.SymplecticOrientation
import Canon.Lemmas.SU2Rep.LiouvilleMeasure

/-!
# Null sets of the Liouville measure

In a chart of trace functions the density of the Goldman pairing is continuous and nowhere zero,
so a set of classes is null for the Liouville measure exactly when its parameters in every chart
form a set of Lebesgue measure zero.

## Main results

* `SU2Rep.continuousOn_familyDensity`
* `SU2Rep.TraceChart.familyDensity_ne_zero`
* `SU2Rep.IsStandardGenerators.exists_volume_preimage_ne_zero`: a positive set is positive in
  some chart.
* `SU2Rep.IsStandardGenerators.volume_preimage_eq_zero`: a null set is null in every chart.
-/

open Matrix MeasureTheory Set
open scoped ContDiff

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {g n : ℕ}

/-- The density of the pairing of a smooth family is continuous. -/
theorem continuousOn_familyDensity (a b : Fin g → Γ)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V) :
    ContinuousOn (familyDensity a b ρ) V := by
  have hv : ∀ γ, ContinuousOn (fun x => (ρ x γ).1) V := fun γ =>
    continuousOn_pi.2 fun p => continuousOn_pi.2 fun q => (hρ γ p q).continuousOn
  have hi : ∀ γ, ContinuousOn (fun x => (ρ x γ)⁻¹.1) V := fun γ =>
    (hv γ⁻¹).congr fun x _ => congrArg Subtype.val (map_inv (ρ x) γ).symm
  have hτ : ∀ i γ, ContinuousOn (fun x => tangentCocycle ρ x i γ) V := fun i γ => by
    refine ContinuousOn.mul (continuousOn_pi.2 fun p => continuousOn_pi.2 fun q => ?_) (hi γ)
    exact ((hρ γ p q).continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const
  have hcup : ∀ i j γ δ, ContinuousOn (fun x =>
      cupForm (ρ x) (tangentCocycle ρ x i) (tangentCocycle ρ x j) γ δ) V := fun i j γ δ => by
    refine (Complex.continuous_re.comp_continuousOn ?_).neg
    exact (continuous_id.matrix_trace).comp_continuousOn
      ((hτ i γ).mul (((hv γ).mul (hτ j δ)).mul (hi γ)))
  refine Real.continuous_sqrt.comp_continuousOn (ContinuousOn.abs ?_)
  refine (continuous_id.matrix_det).comp_continuousOn
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_)
  simp only [of_apply, goldmanForm]
  exact continuousOn_finsetSum _ fun k _ =>
    (((hcup i j _ _).sub (hcup i j _ _)).add (hcup i j _ _)).sub (hcup i j _ _)

/-- In a chart of trace functions the density of the pairing is not zero. -/
theorem TraceChart.familyDensity_ne_zero {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (c : TraceChart Γ (6 * g - 6)) {y : EuclideanSpace ℝ (Fin (6 * g - 6))} (hy : y ∈ c.V) :
    familyDensity a b c.σ y ≠ 0 := by
  have hdet := Casson.det_goldmanForm_ne_zero hab one_ne_zero hab.hasTangentCharts
    (c.isIrreducible y hy) (f := tangentCocycle c.σ y) (c.tangentCocycle_mem hy) fun v hv => by
      have h := traceTangent_eq_zero_of_mem_coboundaries c.γ hv
      simp only [map_sum, map_smul, c.traceTangent_tangentCocycle hy] at h
      funext i
      simpa [Pi.single_apply, Finset.sum_apply, Finset.sum_ite_eq] using
        congrArg (fun z : EuclideanSpace ℝ (Fin (6 * g - 6)) => z i) h
  simp only [one_mul] at hdet
  exact (Real.sqrt_pos.2 (abs_pos.2 hdet)).ne'

variable [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)] {a b : Fin g → Γ}

/-- The Liouville measure of a part of a chart. -/
theorem IsStandardGenerators.liouvilleMeasure_chart_eq_zero_iff (hab : IsStandardGenerators a b)
    (c : TraceChart Γ (6 * g - 6)) {D : Set (RepSpace Γ)} (hD : MeasurableSet D) :
    liouvilleMeasure g Γ (D ∩ c.image) = 0 ↔
      volume (c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹' D) = 0 := by
  set W := c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹' D
  have hW : MeasurableSet W := c.measurableSet_inter_preimage hD
  have hset : {x : RepSpace Γ | ∃ y ∈ W, x = RepSpace.mk (c.σ y)} = D ∩ c.image := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨hy, hyD⟩, rfl⟩
      exact ⟨hyD, c.mk_mem_image hy⟩
    · rintro ⟨hxD, y, hy, rfl⟩
      exact ⟨y, ⟨hy, hxD⟩, rfl⟩
  set κ := ((4 * Real.pi ^ 2) ^ (3 * g - 3))⁻¹
  have hκ : 0 < κ := by positivity
  rw [← hset, ((hab.isLiouvilleMeasure_iff _).1 hab.isLiouvilleMeasure_liouvilleMeasure).2 c.V c.σ
    c.isOpen_V c.contDiffOn c.isIrreducible c.injOn_mk W inter_subset_left hW]
  have hm : AEMeasurable (fun y => ENNReal.ofReal (κ * familyDensity a b c.σ y))
      (volume.restrict W) :=
    ((((continuousOn_familyDensity a b c.isOpen_V c.contDiffOn).mono inter_subset_left).const_smul
      κ).aemeasurable hW).ennreal_ofReal
  rw [lintegral_eq_zero_iff' hm]
  refine ⟨fun h => ?_, fun h => by
    rw [Measure.restrict_eq_zero.2 h, Filter.EventuallyEq, ae_zero]
    exact Filter.eventually_bot⟩
  rw [← Measure.restrict_eq_zero, ← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
  filter_upwards [h, ae_restrict_mem hW] with y hy hyW
  refine (ENNReal.ofReal_pos.2 (mul_pos hκ ?_)).ne' hy
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) (c.familyDensity_ne_zero hab hyW.1).symm

/-- A null set of classes is Lebesgue null in every chart. -/
theorem IsStandardGenerators.volume_preimage_eq_zero (hab : IsStandardGenerators a b)
    (c : TraceChart Γ (6 * g - 6)) {D : Set (RepSpace Γ)} (hD : liouvilleMeasure g Γ D = 0) :
    volume (c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹' D) = 0 := by
  refine measure_mono_null (inter_subset_inter_right _
    (preimage_mono (subset_toMeasurable (liouvilleMeasure g Γ) D)))
    ((hab.liouvilleMeasure_chart_eq_zero_iff c (measurableSet_toMeasurable _ _)).1 ?_)
  exact measure_mono_null inter_subset_left (by rwa [measure_toMeasurable])

/-- A set of classes that is not null has positive Lebesgue measure in some chart. -/
theorem IsStandardGenerators.exists_volume_preimage_ne_zero (hab : IsStandardGenerators a b)
    {D : Set (RepSpace Γ)} (hD : MeasurableSet D) (h0 : liouvilleMeasure g Γ D ≠ 0) :
    ∃ c : TraceChart Γ (6 * g - 6),
      volume (c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹' D) ≠ 0 := by
  obtain ⟨c, hc⟩ := hab.exists_atlas
  by_contra hall
  push Not at hall
  refine h0 (measure_mono_null (t := (irreducibleLocus Γ)ᶜ ∪ ⋃ m, D ∩ (c m).image) ?_ ?_)
  · intro x hx
    by_cases hxi : x ∈ irreducibleLocus Γ
    · rw [← hc] at hxi
      obtain ⟨m, hm⟩ := mem_iUnion.1 hxi
      exact Or.inr (mem_iUnion.2 ⟨m, hx, hm⟩)
    · exact Or.inl hxi
  · exact measure_union_null (liouvilleMeasure_compl_irreducibleLocus g Γ)
      (measure_iUnion_null fun m => (hab.liouvilleMeasure_chart_eq_zero_iff (c m) hD).2 (hall _))

end SU2Rep
