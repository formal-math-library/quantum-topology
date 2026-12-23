/-
Link diagrams on a surface: existence of crossing charts and of surgeries in them.
-/
import Canon.Lemmas.SurfaceDiagram.Chart
import Canon.Lemmas.SurfaceDiagram.Components

/-!
# Surgery of a link diagram in a crossing chart

A crossing of a link diagram on a surface has crossing charts inside any of its neighbourhoods,
and replacing the cross in a crossing chart by a picture gives a link diagram again: this is the
construction behind the two smoothings of a crossing.

## Main results

* `Skein.SurfaceDiagram.finite_crossings`: a link diagram has finitely many crossings.
* `Skein.SurfaceDiagram.exists_isCrossingChart`: every crossing has a crossing chart inside a
  given neighbourhood.
* `Skein.SurfaceDiagram.IsCrossingChart.exists_isSurgery`: surgery in a crossing chart with a
  picture exists.
* `Skein.SurfaceDiagram.IsCrossingChart.crossings_eq`: it removes the crossing and no other.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- The crossings of a link diagram are finite in number. -/
theorem finite_crossings [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) : D.crossings.Finite :=
  (finite_setOf_isCrossingAt D.isCompact_carrier (exists_isCrossingAt_of_local_model D)).subset
    fun p hp => ⟨D.mark p, hp⟩

/-! ### Linear changes of a crossing chart -/

/-- Smooth plane coordinates centred at `p` in which the diagram is the union of the two
coordinate axes and its marked pair of corners at `p` consists of the first and the third
quadrant give a crossing chart when followed by a linear isomorphism of the plane which preserves
the cross and the union of these two quadrants, if the image then contains the closed disc of
radius `2`. -/
theorem isCrossingChart_transLinear [IsManifold (𝓡∂ 2) ∞ F] {D : SurfaceDiagram B} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hp : p ∈ e.source) (hp0 : e p = 0)
    (hK : ∀ q ∈ e.source, (q ∈ D.carrier ↔ e q 0 = 0 ∨ e q 1 = 0))
    (hm : D.mark p = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop))
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hcross : ∀ x, (L x 0 = 0 ∨ L x 1 = 0) ↔ (x 0 = 0 ∨ x 1 = 0))
    (hquad : ∀ x, 0 < L x 0 * L x 1 ↔ 0 < x 0 * x 1)
    (hball : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, L.symm y ∈ e.target) :
    IsCrossingChart D p (e.transHomeomorph L.toHomeomorph) where
  isSmoothChart := he.transLinear L
  mem_source := hp
  map_eq_zero := by
    change L (e p) = 0
    rw [hp0, map_zero]
  closedBall_subset := fun y hy => hball y hy
  mem_iff := fun q hq => (hK q hq).trans (hcross (e q)).symm
  mark_eq := by
    rw [hm]
    exact congrArg _ (funext fun q => propext (hquad (e q)).symm)

/-- A crossing chart followed by the half-turn of the plane about the origin is a crossing
chart: the half-turn exchanges the first quadrant with the third. -/
theorem IsCrossingChart.transNeg [IsManifold (𝓡∂ 2) ∞ F] {D : SurfaceDiagram B} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (h : IsCrossingChart D p e) :
    IsCrossingChart D p (e.transHomeomorph
      (ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 2))).toHomeomorph) :=
  isCrossingChart_transLinear h.isSmoothChart h.mem_source h.map_eq_zero h.mem_iff h.mark_eq _
    (fun x => by simp) (fun x => by simp) fun y hy => h.closedBall_subset (by simpa using hy)

/-- A surgery with a picture in a chart is also the surgery with the same picture in the chart
followed by the half-turn of the plane about the origin. -/
theorem IsSurgery.transNeg [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsSurgery D D' e P) (hP : IsPicture P) :
    IsSurgery D D' (e.transHomeomorph
      (ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 2))).toHomeomorph) P :=
  h.congr rfl fun q _ => hP.neg_mem_iff (e q)

/-- A crossing chart can be found inside any neighbourhood of a crossing: restrict the
coordinates of the crossing to the neighbourhood and rescale them. -/
theorem exists_isCrossingChart [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) {p : F} (hp : p ∈ D.crossings) {U : Set F}
    (hU : U ∈ 𝓝 p) :
    ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)), IsCrossingChart D p e ∧
      e.source ⊆ U := by
  obtain ⟨e₀, he₀, hp₀, hp0, hK, hm⟩ := isCrossingAt_iff.1 hp
  have hp₁ : p ∈ (e₀.restrOpen (interior U) isOpen_interior).source :=
    ⟨hp₀, mem_interior_iff_mem_nhds.2 hU⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      (e₀.restrOpen (interior U) isOpen_interior).target := by
    have h := (e₀.restrOpen (interior U) isOpen_interior).map_source hp₁
    rwa [OpenPartialHomeomorph.coe_restrOpen, hp0] at h
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((e₀.restrOpen (interior U) isOpen_interior).open_target.mem_nhds h0)
  have hc : 0 < 2 / ρ := by positivity
  have hL : ∀ x : EuclideanSpace ℝ (Fin 2),
      ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 (2 / ρ) hc.ne') x = (2 / ρ) • x :=
    fun x => rfl
  have hLi : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 (2 / ρ) hc.ne') x i = 2 / ρ * x i :=
    fun x i => rfl
  refine ⟨(e₀.restrOpen (interior U) isOpen_interior).transHomeomorph
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 (2 / ρ) hc.ne')).toHomeomorph,
    isCrossingChart_transLinear (he₀.restrOpen _ _) hp₁ hp0 (fun q hq => hK q hq.1) hm _
      (fun x => ?_) (fun x => ?_) fun y hy => hball ?_, fun q hq => interior_subset hq.2⟩
  · rw [hLi, hLi, mul_eq_zero, mul_eq_zero, or_iff_right hc.ne', or_iff_right hc.ne']
  · rw [hLi, hLi, mul_mul_mul_comm, mul_pos_iff_of_pos_left (mul_pos hc hc)]
  · have hy' : (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 (2 / ρ) hc.ne')).symm y =
        (ρ / 2) • y := by
      rw [ContinuousLinearEquiv.symm_apply_eq, hL, smul_smul]
      have : 2 / ρ * (ρ / 2) = 1 := by field_simp
      rw [this, one_smul]
    rw [hy', mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hy2 : ‖y‖ ≤ 2 := mem_closedBall_zero_iff.1 hy
    nlinarith

/-! ### Restriction of a crossing chart -/

/-- The closed disc of radius `2` of a crossing chart, seen in the surface. -/
theorem IsCrossingChart.symm_image_closedBall [IsManifold (𝓡∂ 2) ∞ F] {D : SurfaceDiagram B} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (h : IsCrossingChart D p e) :
    e.symm '' Metric.closedBall 0 2 = e.source ∩ e ⁻¹' Metric.closedBall 0 2 :=
  e.symm_image_eq_source_inter_preimage h.closedBall_subset

/-- Outside the open disc of radius `2` of a crossing chart, a picture and the diagram have the
same points. -/
theorem IsCrossingChart.mem_picture_iff [IsManifold (𝓡∂ 2) ∞ F] {D : SurfaceDiagram B} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (h : IsCrossingChart D p e)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPicture P) {q : F} (hq : q ∈ e.source)
    (hq2 : e q ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) : e q ∈ P ↔ q ∈ D.carrier :=
  (hP.mem_iff_of_notMem_ball _ hq2).trans (h.mem_iff q hq).symm

/-! ### Surgery -/

/-- Surgery in a crossing chart with a picture gives a link diagram: the cross inside the chart
is replaced by the picture and the mark is forgotten. -/
theorem IsCrossingChart.exists_isSurgery [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] {D : SurfaceDiagram B} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (h : IsCrossingChart D p e)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPicture P) :
    ∃ D' : SurfaceDiagram B, IsSurgery D D' e P := by
  classical
  -- the new curves, and the new marks
  set K' : Set F := (D.carrier \ e.source) ∪ (e.source ∩ e ⁻¹' P) with hK'
  set m' : (q : F) → Filter.Germ (𝓝 q) Prop := fun q =>
    if q ∈ e.source then ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop) else D.mark q
    with hm'
  have hin : ∀ q ∈ e.source, (q ∈ K' ↔ e q ∈ P) := fun q hq => by
    simp only [hK', mem_union, mem_sdiff, mem_inter_iff, mem_preimage, hq, not_true_eq_false,
      and_false, true_and, false_or]
  have hout : ∀ q ∉ e.source, (q ∈ K' ↔ q ∈ D.carrier) := fun q hq => by
    simp only [hK', mem_union, mem_sdiff, mem_inter_iff, mem_preimage, hq, not_false_eq_true,
      and_true, false_and, or_false]
  have hmin : ∀ q ∈ e.source,
      m' q = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop) := fun q hq => if_pos hq
  have hmout : ∀ q ∉ e.source, m' q = D.mark q := fun q hq => if_neg hq
  -- the closed disc of radius `2` of the chart is closed in the surface
  have hCc : IsClosed (e.source ∩ e ⁻¹' Metric.closedBall 0 2) := by
    rw [← h.symm_image_closedBall]
    exact ((isCompact_closedBall 0 2).image_of_continuousOn
      (e.continuousOn_symm.mono h.closedBall_subset)).isClosed
  -- off this disc the new curves are those of the diagram
  have hCK : K' ∩ (e.source ∩ e ⁻¹' Metric.closedBall 0 2)ᶜ =
      D.carrier ∩ (e.source ∩ e ⁻¹' Metric.closedBall 0 2)ᶜ := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_preimage, and_congr_left_iff]
    intro hx
    by_cases hxe : x ∈ e.source
    · rw [hin x hxe]
      exact h.mem_picture_iff hP hxe fun hx2 => hx ⟨hxe, Metric.ball_subset_closedBall hx2⟩
    · exact hout x hxe
  -- the new curves are compact
  have hcomp : IsCompact K' := by
    have h1 : IsCompact (D.carrier \ (e.source ∩ e ⁻¹' Metric.ball 0 2)) :=
      D.isCompact_carrier.diff (e.isOpen_inter_preimage Metric.isOpen_ball)
    have h2 : IsCompact (e.symm '' (P ∩ Metric.closedBall 0 2)) :=
      ((isCompact_closedBall 0 2).inter_left hP.isClosed).image_of_continuousOn
        (e.continuousOn_symm.mono (inter_subset_right.trans h.closedBall_subset))
    rw [e.symm_image_eq_source_inter_preimage (inter_subset_right.trans h.closedBall_subset)]
      at h2
    have h3 : K' = (D.carrier \ (e.source ∩ e ⁻¹' Metric.ball 0 2)) ∪
        (e.source ∩ e ⁻¹' (P ∩ Metric.closedBall 0 2)) := by
      ext x
      by_cases hxe : x ∈ e.source
      · rw [hin x hxe]
        by_cases hx2 : e x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2
        · simp only [mem_union, mem_sdiff, mem_inter_iff, mem_preimage, hxe, hx2,
            Metric.ball_subset_closedBall hx2, and_true, true_and, not_true_eq_false, and_false,
            false_or]
        · simp only [mem_union, mem_sdiff, mem_inter_iff, mem_preimage, hxe, hx2, true_and,
            and_false, not_false_eq_true, and_true, ← h.mem_picture_iff hP hxe hx2]
          tauto
      · rw [hout x hxe]
        simp only [mem_union, mem_sdiff, mem_inter_iff, mem_preimage, hxe, false_and,
          not_false_eq_true, and_true, or_false]
    rw [h3]
    exact h1.union h2
  refine ⟨{ carrier := K'
            mark := m'
            isCompact_carrier := hcomp
            local_model := fun q hqK => ?_
            mark_eq := fun q hq => ?_
            end_mem := fun q hqK hb => ?_ },
    fun q hq => ⟨hin q hq, hmin q hq⟩, fun q hq => ⟨hout q hq, hmout q hq⟩⟩
  · by_cases hqe : q ∈ e.source
    · -- inside the chart: a chart of the picture
      obtain ⟨ψ, hψ, hψ', hqψ, hψ0, hψP⟩ := hP.exists_chart (e q) ((hin q hqe).1 hqK)
      refine Or.inl (isArcAt_iff.2 ⟨e.trans ψ, h.isSmoothChart.trans
        (contMDiffOn_iff_contDiffOn.2 hψ) (contMDiffOn_iff_contDiffOn.2 hψ'), ⟨hqe, hqψ⟩, hψ0,
        fun x hx => ?_⟩)
      exact (hin x hx.1).trans ((image_inter_source_eq_iff ψ P _).1 hψP (e x) hx.2)
    · -- outside the chart: the local model of the diagram
      have hqC : q ∈ (e.source ∩ e ⁻¹' Metric.closedBall 0 2)ᶜ := fun hq => hqe hq.1
      rcases D.local_model q ((hout q hqe).1 hqK) with ha | hc | he'
      · exact Or.inl ((isArcAt_congr hCc.isOpen_compl hqC hCK).2 ha)
      · refine Or.inr (Or.inl ?_)
        rw [hmout q hqe]
        exact (isCrossingAt_congr hCc.isOpen_compl hqC hCK _).2 hc
      · exact Or.inr (Or.inr ((isEndAt_congr hCc.isOpen_compl hqC hCK).2 he'))
  · by_cases hqe : q ∈ e.source
    · exact hmin q hqe
    · have hqC : q ∈ (e.source ∩ e ⁻¹' Metric.closedBall 0 2)ᶜ := fun hq => hqe hq.1
      rw [hmout q hqe] at hq ⊢
      exact D.mark_eq q fun hc => hq ((isCrossingAt_congr hCc.isOpen_compl hqC hCK _).2 hc)
  · have hqe : q ∉ e.source := fun hqe =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint q).1
        (isInteriorPoint_of_isSmoothChart h.isSmoothChart hqe) hb
    exact D.end_mem q ((hout q hqe).1 hqK) hb

/-- Surgery in a crossing chart removes its crossing and no other: the crossings of the new
diagram are the points where it marks something, and it marks nothing inside the chart. -/
theorem IsCrossingChart.crossings_eq [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (h : IsCrossingChart D p e)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hs : IsSurgery D D' e P) :
    D'.crossings = D.crossings \ {p} := by
  ext q
  rw [mem_sdiff, mem_singleton_iff]
  by_cases hq : q ∈ e.source
  · constructor
    · intro hq'
      exact absurd (hs.1 q hq).2 ((mem_crossings_iff D').1 hq')
    · rintro ⟨hqD, hqp⟩
      exact absurd hqD (h.notMem_crossings hq hqp)
  · have hqp : q ≠ p := fun hqp => hq (hqp ▸ h.mem_source)
    rw [mem_crossings_iff, mem_crossings_iff, (hs.2 q hq).2]
    exact ⟨fun h' => ⟨h', hqp⟩, fun h' => h'.1⟩

end SurfaceDiagram

end Skein
