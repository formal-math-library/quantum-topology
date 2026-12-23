/-
Moves with smooth lifts carry null sets of classes to null sets.
-/
import Canon.Lemmas.SU2Rep.Ergodicity.DensityPoints

/-!
# Images of null sets of classes

A set of classes is null for the Liouville measure as soon as its parameters are null in every
chart, so a move that lifts to smooth families carries null sets to null sets.  The Liouville
measure is s-finite.

## Main results

* `SU2Rep.IsStandardGenerators.measure_image_eq_zero_of_liftsSmoothly`
* `SU2Rep.IsStandardGenerators.sFinite_liouvilleMeasure`
-/

open Matrix MeasureTheory Set
open scoped ContDiff Topology

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {g : ℕ} [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]
  {a b : Fin g → Γ}

/-- A set of classes with null parameters in every chart is null. -/
theorem IsStandardGenerators.measure_eq_zero_of_volume_preimage (hab : IsStandardGenerators a b)
    {D : Set (RepSpace Γ)}
    (h : ∀ c : TraceChart Γ (6 * g - 6),
      volume (c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹' D) = 0) :
    liouvilleMeasure g Γ D = 0 := by
  obtain ⟨c, hc⟩ := hab.exists_atlas
  set N := fun m => toMeasurable volume ((c m).V ∩ (fun y => RepSpace.mk ((c m).σ y)) ⁻¹' D)
  refine measure_mono_null (t := (irreducibleLocus Γ)ᶜ ∪
    ⋃ m, (c m).coord ⁻¹' N m ∩ (c m).image) ?_ ?_
  · intro x hx
    by_cases hxi : x ∈ irreducibleLocus Γ
    · rw [← hc] at hxi
      obtain ⟨m, hm⟩ := mem_iUnion.1 hxi
      refine Or.inr (mem_iUnion.2 ⟨m, subset_toMeasurable _ _ ⟨(c m).coord_mem hm, ?_⟩, hm⟩)
      show RepSpace.mk ((c m).σ ((c m).coord x)) ∈ D
      rwa [(c m).mk_coord hm]
    · exact Or.inl hxi
  · refine measure_union_null (liouvilleMeasure_compl_irreducibleLocus g Γ)
      (measure_iUnion_null fun m => (hab.liouvilleMeasure_chart_eq_zero_iff (c m)
        ((c m).continuous_coord.measurable (measurableSet_toMeasurable _ _))).2 ?_)
    refine measure_mono_null ?_ ((measure_toMeasurable _).trans (h (c m)))
    rintro y ⟨hy, hyN⟩
    simpa only [N, mem_preimage, (c m).coord_mk hy] using hyN

/-- **Smooth moves carry null sets to null sets.** -/
theorem IsStandardGenerators.measure_image_eq_zero_of_liftsSmoothly
    (hab : IsStandardGenerators a b) {U : Set (RepSpace Γ)} {Φ : RepSpace Γ → RepSpace Γ}
    (hΦ : LiftsSmoothly (6 * g - 6) U Φ) {D : Set (RepSpace Γ)}
    (hD : D ⊆ irreducibleLocus Γ ∩ U) (h0 : liouvilleMeasure g Γ D = 0) :
    liouvilleMeasure g Γ (Φ '' D) = 0 := by
  refine hab.measure_eq_zero_of_volume_preimage fun c => ?_
  obtain ⟨e, he⟩ := hab.exists_atlas
  set S := fun m => (e m).V ∩ (fun w => RepSpace.mk ((e m).σ w)) ⁻¹' D
  refine measure_mono_null
    (t := ⋃ m, (fun w => c.coord (Φ (RepSpace.mk ((e m).σ w)))) '' S m) ?_
    (measure_iUnion_null fun m => addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume (fun w hw => ((contDiffAt_coord_comp_of_lift (e m) c hΦ hw.1
        (hD hw.2).2).1.differentiableAt (by simp)).differentiableWithinAt)
      (hab.volume_preimage_eq_zero (e m) h0))
  rintro y ⟨hy, x, hx, hxy⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 (he.symm ▸ (hD hx).1 : x ∈ ⋃ m, (e m).image)
  refine mem_iUnion.2 ⟨m, (e m).coord x, ⟨(e m).coord_mem hm, ?_⟩, ?_⟩
  · show RepSpace.mk ((e m).σ ((e m).coord x)) ∈ D
    rwa [(e m).mk_coord hm]
  · simp only [(e m).mk_coord hm, hxy, c.coord_mk hy]

/-- The Liouville measure is s-finite. -/
theorem IsStandardGenerators.sFinite_liouvilleMeasure (hab : IsStandardGenerators a b) :
    SFinite (liouvilleMeasure g Γ) := by
  obtain ⟨c, hc⟩ := hab.exists_atlas
  obtain ⟨μ, hμ, hs⟩ : ∃ μ, IsLiouvilleMeasure g μ ∧ SFinite μ := by
    refine ⟨atlasMeasure _ a b c, (hab.isLiouvilleMeasure_iff _).2
      ⟨atlasMeasure_compl_irreducibleLocus _ a b c hc, fun V ρ hV hρ hirr hinj W hWV hW =>
        (atlasMeasure_family _ hab.prod_ofFn_eq_one c hc.ge hV hρ hirr hinj hWV hW).2⟩, ?_⟩
    unfold atlasMeasure TraceChart.measure
    infer_instance
  rwa [← hμ.eq_liouvilleMeasure]

end SU2Rep
