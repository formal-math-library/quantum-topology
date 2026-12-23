/-
Suitability and the count of monopoles along a bijection of configurations.
-/
import Canon.SeibergWitten.Count

/-!
# Transport of suitability and of the count

A bijection of the configurations of two framed manifolds with fields which respects the
monopoles, the gauge equivalence and non-degeneracy carries suitable perturbations to suitable
perturbations, and one which respects the signs carries counts to counts.

## Main results

* `SeibergWitten.isSuitable_iff_of_equiv`: suitability.
* `SeibergWitten.isMonopoleCount_iff_of_equiv`: the count.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [MeasurableSpace M']
  [BorelSpace M'] [BoundarylessManifold I' M']
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : M') → TangentSpace I' x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I' E ∞ e' univ}
  {u : (x : M) → TangentSpace I x} {u' : (x : M') → TangentSpace I' x}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {η' : (x : M') → TangentSpace I' x [⋀^Fin 2]→L[ℝ] ℝ}

/-- **Suitability** along a bijection of configurations. -/
theorem isSuitable_iff_of_equiv (R : Configuration he ≃ Configuration he') {k : ℕ}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I' I'.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I' M')) ∧ ∀ x, u' x ≠ 0)
    (hη : η ∈ restrictedPerturbations he u k ↔ η' ∈ restrictedPerturbations he' u' k)
    (hmon : ∀ c, IsMonopole he u η c ↔ IsMonopole he' u' η' (R c))
    (hnd : ∀ c, IsNondegenerate he u η c ↔ IsNondegenerate he' u' η' (R c))
    (hgauge : ∀ c c', GaugeEquivalent he u c c' ↔ GaugeEquivalent he' u' (R c) (R c')) :
    IsSuitable he u k η ↔ IsSuitable he' u' k η' := by
  classical
  refine and_congr hη (and_congr ⟨fun h c hc => ?_, fun h c hc => ?_⟩
    (and_congr ⟨fun h => ?_, fun h => ?_⟩ (iff_of_true hu hu')))
  · obtain ⟨c, rfl⟩ := R.surjective c
    have := (hnd c).1 (h c ((hmon c).2 hc)).2
    exact ⟨this.2.1, this⟩
  · have := (hnd c).2 (h (R c) ((hmon c).1 hc)).2
    exact ⟨this.2.1, this⟩
  · obtain ⟨S, hS⟩ := h
    refine ⟨S.image R, fun c hc => ?_⟩
    obtain ⟨c, rfl⟩ := R.surjective c
    obtain ⟨r, hr, hcr⟩ := hS c ((hmon c).2 hc)
    exact ⟨R r, Finset.mem_image_of_mem R hr, (hgauge c r).1 hcr⟩
  · obtain ⟨S, hS⟩ := h
    refine ⟨S.image R.symm, fun c hc => ?_⟩
    obtain ⟨r, hr, hcr⟩ := hS (R c) ((hmon c).1 hc)
    refine ⟨R.symm r, Finset.mem_image_of_mem R.symm hr, (hgauge c _).2 ?_⟩
    rwa [R.apply_symm_apply]

/-- A set of representatives is carried to one. -/
theorem representatives_map_of_equiv (R : Configuration he ≃ Configuration he')
    (hmon : ∀ c, IsMonopole he u η c ↔ IsMonopole he' u' η' (R c))
    (hgauge : ∀ c c', GaugeEquivalent he u c c' ↔ GaugeEquivalent he' u' (R c) (R c'))
    {S : Finset (Configuration he)} (hS : ∀ r ∈ S, IsMonopole he u η r)
    (hSu : ∀ c : Configuration he, IsMonopole he u η c →
      ∃! r, r ∈ S ∧ GaugeEquivalent he u c r) :
    (∀ r ∈ S.map R.toEmbedding, IsMonopole he' u' η' r) ∧
      ∀ c : Configuration he', IsMonopole he' u' η' c →
        ∃! r, r ∈ S.map R.toEmbedding ∧ GaugeEquivalent he' u' c r := by
  refine ⟨fun r hr => ?_, fun c hc => ?_⟩
  · obtain ⟨r, hr', rfl⟩ := Finset.mem_map.1 hr
    exact (hmon r).1 (hS r hr')
  · obtain ⟨c, rfl⟩ := R.surjective c
    obtain ⟨r, ⟨hr, hcr⟩, huniq⟩ := hSu c ((hmon c).2 hc)
    refine ⟨R r, ⟨Finset.mem_map_of_mem _ hr, (hgauge c r).1 hcr⟩, fun r' hr' => ?_⟩
    obtain ⟨r', hr'', rfl⟩ := Finset.mem_map.1 hr'.1
    exact congrArg R (huniq r' ⟨hr'', (hgauge c r').2 hr'.2⟩)

/-- A count is carried to a count. -/
theorem IsMonopoleCount.of_equiv (R : Configuration he ≃ Configuration he')
    (hu' : ContMDiff I' I'.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I' M')) ∧ ∀ x, u' x ≠ 0)
    (hmon : ∀ c, IsMonopole he u η c ↔ IsMonopole he' u' η' (R c))
    (hgauge : ∀ c c', GaugeEquivalent he u c c' ↔ GaugeEquivalent he' u' (R c) (R c'))
    (hsign : ∀ c, monopoleSign he' u' (R c) = monopoleSign he u c) {n : ℤ}
    (h : IsMonopoleCount he u η n) : IsMonopoleCount he' u' η' n := by
  have hmon' : ∀ c, IsMonopole he' u' η' c ↔ IsMonopole he u η (R.symm c) := fun c => by
    rw [hmon, R.apply_symm_apply]
  have hgauge' : ∀ c c', GaugeEquivalent he' u' c c' ↔
      GaugeEquivalent he u (R.symm c) (R.symm c') := fun c c' => by
    rw [hgauge, R.apply_symm_apply, R.apply_symm_apply]
  obtain ⟨-, ⟨S, hS, hSu⟩, hsum⟩ := h
  refine ⟨hu', ⟨S.map R.toEmbedding, representatives_map_of_equiv R hmon hgauge hS hSu⟩,
    fun T hT hTu => ?_⟩
  obtain ⟨h1, h2⟩ := representatives_map_of_equiv R.symm hmon' hgauge' hT hTu
  rw [hsum _ h1 h2, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← hsign, Equiv.coe_toEmbedding, R.apply_symm_apply]

/-- **The count** along a bijection of configurations. -/
theorem isMonopoleCount_iff_of_equiv (R : Configuration he ≃ Configuration he')
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I' I'.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I' M')) ∧ ∀ x, u' x ≠ 0)
    (hmon : ∀ c, IsMonopole he u η c ↔ IsMonopole he' u' η' (R c))
    (hgauge : ∀ c c', GaugeEquivalent he u c c' ↔ GaugeEquivalent he' u' (R c) (R c'))
    (hsign : ∀ c, monopoleSign he' u' (R c) = monopoleSign he u c) (n : ℤ) :
    IsMonopoleCount he u η n ↔ IsMonopoleCount he' u' η' n := by
  refine ⟨IsMonopoleCount.of_equiv R hu' hmon hgauge hsign,
    IsMonopoleCount.of_equiv R.symm hu (fun c => ?_) (fun c c' => ?_) fun c => ?_⟩
  · rw [hmon, R.apply_symm_apply]
  · rw [hgauge, R.apply_symm_apply, R.apply_symm_apply]
  · rw [← hsign, R.apply_symm_apply]

end SeibergWitten
