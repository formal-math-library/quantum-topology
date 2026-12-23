/-
The bicollar of the boundary of an embedded surface.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.StableMappingClass.Gluing.InwardFlow
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.PlanarPoint

/-!
# The bicollar of an embedded surface

Let `e : S → X` be an orientation-preserving closed embedding of compact surfaces whose image
misses the boundary of `X`, and let the boundary of `S` be a circle.  The orbits of the inward flow
through the image of the circle form a bicollar: on one side lies the image of `e`, on the other
the closure of its complement, and the two meet in the image of the circle.

## Main results

* `StableMappingClass.range_inter_closure_compl`: the two sides meet in the image of the boundary.
* `StableMappingClass.exists_bicollar_range`: the bicollar.
* `StableMappingClass.not_isPlanarAt_sides`: the points of the circle are not planar in the sides.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H' X]
  [IsManifold I' ∞ X] {o' : Manifold.Orientation I' X} {e : S → X}

/-- The image of an embedded surface meets the closure of its complement in the image of the
boundary. -/
theorem range_inter_closure_compl (hcl : IsClosedEmbedding e) (hes : ContMDiff (𝓡∂ 2) I' ∞ e)
    (heo : o.Preserves o' e) (hd : Disjoint (range e) (I'.boundary X)) :
    range e ∩ closure (range e)ᶜ = e '' (𝓡∂ 2).boundary S := by
  refine Subset.antisymm (fun y hy => frontier_range_subset hcl hes heo ?_) ?_
  · rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hy.1, hy.2⟩
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨⟨b, rfl⟩, ?_⟩
  obtain ⟨Θ, hΘ, hΘ0, hΘg, -, -, hin⟩ := exists_inwardFlow hcl hes heo hd
  have hlim : Tendsto (fun t : ℝ => Θ t (e b)) (𝓝[<] 0) (𝓝 (e b)) := by
    have h : Continuous fun t => Θ t (e b) :=
      hΘ.continuous.comp (continuous_id.prodMk continuous_const)
    simpa [hΘ0] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht hr
  refine hin (-t) (neg_pos.2 ht) _ hr ⟨b, hb, ?_⟩
  rw [← hΘg, neg_add_cancel, hΘ0]

/-- **The bicollar.**  Around the image of the boundary circle there is an open band whose middle
is that circle, with the image of `e` on the nonpositive side and the closure of its complement on
the nonnegative side. -/
theorem exists_bicollar_range (hcl : IsClosedEmbedding e) (hes : ContMDiff (𝓡∂ 2) I' ∞ e)
    (heo : o.Preserves o' e) (hd : Disjoint (range e) (I'.boundary X)) (c : C(Circle, S))
    (hci : Injective c) (hc : range c = (𝓡∂ 2).boundary S) :
    ∃ (U : Set X) (φ : ↥U ≃ₜ Circle × ℝ), IsOpen U ∧
      range e ∩ closure (range e)ᶜ ⊆ U ∧
      (∀ u : ↥U, (u : X) ∈ range e ↔ (φ u).2 ≤ 0) ∧
      (∀ u : ↥U, (u : X) ∈ closure (range e)ᶜ ↔ 0 ≤ (φ u).2) ∧
      ∀ z, (φ.symm (z, 0) : X) = e (c z) := by
  obtain ⟨Θ, hΘ, hΘ0, hΘg, -, hstay, hin⟩ := exists_inwardFlow hcl hes heo hd
  set E : Circle × ℝ → X := fun p => Θ (-p.2) (e (c p.1)) with hE
  have hK : ∀ z, e (c z) ∈ e '' (𝓡∂ 2).boundary S := fun z =>
    mem_image_of_mem e (hc ▸ mem_range_self z)
  have hEc : Continuous E := hΘ.continuous.comp
    ((continuous_snd.neg).prodMk (hes.continuous.comp (c.continuous.comp continuous_fst)))
  have hback : ∀ a y, Θ (-a) (Θ a y) = y := fun a y => by rw [← hΘg, neg_add_cancel, hΘ0]
  -- negative times are inside, positive ones outside
  have hneg : ∀ p, p.2 ≤ 0 → E p ∈ range e := fun p hp =>
    hstay _ (neg_nonneg.2 hp) _ ⟨c p.1, rfl⟩
  have hpos : ∀ p, 0 < p.2 → E p ∉ range e := fun p hp hr => by
    refine hin p.2 hp _ hr ?_
    have h := hK p.1
    simp only [hE]
    rwa [← hΘg, add_neg_cancel, hΘ0]
  have hEi : Injective E := by
    have key : ∀ z z' s t, E (z, s) = E (z', t) → s ≤ t → s = t := by
      intro z z' s t h hst
      by_contra hne
      refine hin (t - s) (sub_pos.2 (lt_of_le_of_ne hst hne)) (e (c z)) ⟨c z, rfl⟩ ?_
      have h1 : Θ (t - s) (e (c z)) = e (c z') := by
        have h2 := congrArg (Θ t) h
        simp only [hE] at h2
        rwa [← hΘg, ← hΘg, add_neg_cancel, hΘ0, ← sub_eq_add_neg] at h2
      rw [h1]
      exact hK z'
    rintro ⟨z, s⟩ ⟨z', t⟩ h
    obtain rfl : s = t := by
      rcases le_total s t with hst | hst
      exacts [key z z' s t h hst, (key z' z t s h.symm hst).symm]
    have h2 := congrArg (Θ s) h
    simp only [hE] at h2
    rw [← hΘg, ← hΘg, add_neg_cancel, hΘ0, hΘ0] at h2
    exact Prod.ext (hci (hcl.injective h2)) rfl
  have hEo : IsOpenEmbedding E := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hEc hEi ?_
    refine Brouwer.isOpenMap_of_continuous_of_injective
      (E := EuclideanSpace ℝ (Fin 1) × ℝ) (F := EuclideanSpace ℝ (Fin 2)) (by simp)
      I'.continuous I'.injective (fun p => ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod
        (OpenPartialHomeomorph.refl ℝ), mem_chart_source _ _, mem_univ _⟩)
      (fun q => ⟨chartAt H' q, mem_chart_source H' q⟩) hEc hEi
  let φ : ↥(range E) ≃ₜ Circle × ℝ := hEo.isEmbedding.toHomeomorph.symm
  have hφ : ∀ u : ↥(range E), E (φ u) = u := fun u =>
    congrArg Subtype.val (hEo.isEmbedding.toHomeomorph.apply_symm_apply u)
  refine ⟨range E, φ, hEo.isOpen_range, fun y hy => ?_, fun u => ?_, fun u => ?_, fun z => ?_⟩
  · rw [range_inter_closure_compl hcl hes heo hd, ← hc] at hy
    obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hy
    exact ⟨(z, 0), by simp [hE, hΘ0]⟩
  · rw [← hφ u]
    exact ⟨fun h => not_lt.1 fun h' => hpos _ h' h, hneg _⟩
  · rw [← hφ u]
    refine ⟨fun h => not_lt.1 fun h' => ?_, fun h => ?_⟩
    · refine hin _ (neg_pos.2 h') _ ⟨c (φ u).1, rfl⟩ ?_
      rw [← range_inter_closure_compl hcl hes heo hd]
      exact ⟨hneg _ h'.le, h⟩
    · rcases h.eq_or_lt with h' | h'
      · have hz : E (φ u) = e (c (φ u).1) := by simp [hE, ← h', hΘ0]
        rw [hz]
        exact (range_inter_closure_compl hcl hes heo hd).ge (hK _) |>.2
      · exact subset_closure (hpos _ h')
  · change E (z, 0) = e (c z)
    simp [hE, hΘ0]

/-- The points of the image of the boundary are planar in neither side. -/
theorem not_isPlanarAt_sides (hcl : IsClosedEmbedding e) (hes : ContMDiff (𝓡∂ 2) I' ∞ e)
    (heo : o.Preserves o' e) (hd : Disjoint (range e) (I'.boundary X)) {b : S}
    (hb : b ∈ (𝓡∂ 2).boundary S) :
    ¬ Surface.IsPlanarAt (⟨e b, b, rfl⟩ : ↥(range e)) ∧
      ∀ h : e b ∈ closure (range e)ᶜ,
        ¬ Surface.IsPlanarAt (⟨e b, h⟩ : ↥(closure (range e)ᶜ)) := by
  have hp : Surface.IsPlanarAt (e b) := Surface.isPlanarAt_of_isInteriorPoint I' (by simp) (by
    rw [I'.isInteriorPoint_iff_not_isBoundaryPoint]
    exact disjoint_left.1 hd ⟨b, rfl⟩)
  have hmem := (range_inter_closure_compl hcl hes heo hd).ge (mem_image_of_mem e hb)
  refine ⟨Surface.not_isPlanarAt_of_mem_closure_compl _ hp hmem.2, fun h =>
    Surface.not_isPlanarAt_of_mem_closure_compl h hp ?_⟩
  obtain ⟨Θ, hΘ, hΘ0, -, -, hstay, hin⟩ := exists_inwardFlow hcl hes heo hd
  have hlim : Tendsto (fun t : ℝ => Θ t (e b)) (𝓝[>] 0) (𝓝 (e b)) := by
    have h : Continuous fun t => Θ t (e b) :=
      hΘ.continuous.comp (continuous_id.prodMk continuous_const)
    simpa [hΘ0] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht hr
  exact hin t ht _ ⟨b, rfl⟩
    ((range_inter_closure_compl hcl hes heo hd).le ⟨hstay t ht.le _ ⟨b, rfl⟩, hr⟩)

end StableMappingClass
