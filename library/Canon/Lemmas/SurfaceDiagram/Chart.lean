/-
Link diagrams on a surface: crossing charts, pictures in the plane, surgery in a chart.
-/
import Canon.Lemmas.SurfaceDiagram.Basic
import Canon.Lemmas.SurfaceDiagram.Pictures

/-!
# Crossing charts and surgery on link diagrams

The vocabulary used to smooth a crossing of a link diagram on a surface.

## Main definitions

* `Skein.SurfaceDiagram.IsPicture P`: the subset `P` of the plane is a smooth curve that agrees
  with the two coordinate axes outside the open disc of radius `2`.
* `Skein.SurfaceDiagram.IsCrossingChart D p e`: the plane chart `e` presents the crossing `p` of
  the diagram `D` as the two coordinate axes, with the first and the third quadrant marked, and
  its image contains the closed disc of radius `2`.
* `Skein.SurfaceDiagram.IsSurgery D D' e P`: the diagram `D'` is the diagram `D` with the part
  inside the chart `e` replaced by the picture `P`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace SurfaceDiagram

/-- A picture is a closed subset of the plane which is the union of the two coordinate axes
outside the open disc of radius `2`, misses the origin, is symmetric in the two coordinates and
under the half-turn about the origin, and is a smooth curve: near each of its points it is a
line in smooth local coordinates. -/
structure IsPicture (P : Set (EuclideanSpace ℝ (Fin 2))) : Prop where
  isClosed : IsClosed P
  mem_iff_of_notMem_ball : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2,
    (x ∈ P ↔ x 0 = 0 ∨ x 1 = 0)
  zero_notMem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ P
  swap_mem_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
    (!₂[x 1, x 0] : EuclideanSpace ℝ (Fin 2)) ∈ P ↔ x ∈ P
  neg_mem_iff : ∀ x : EuclideanSpace ℝ (Fin 2), -x ∈ P ↔ x ∈ P
  exists_chart : ∀ x ∈ P,
    ∃ ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧ x ∈ ψ.source ∧ ψ x = 0 ∧
        ψ '' (P ∩ ψ.source) = {y | y 1 = 0} ∩ ψ.target

/-- The first standard smoothing of the cross is a picture. -/
theorem isPicture_smoothingA : IsPicture smoothingA :=
  ⟨isClosed_smoothingA, fun _ h => mem_smoothingA_iff_of_notMem_ball h, zero_notMem_smoothingA,
    swap_mem_smoothingA_iff, neg_mem_smoothingA_iff, exists_chart_smoothingA⟩

/-- The second standard smoothing of the cross is a picture. -/
theorem isPicture_smoothingB : IsPicture smoothingB :=
  ⟨isClosed_smoothingB, fun _ h => mem_smoothingB_iff_of_notMem_ball h, zero_notMem_smoothingB,
    swap_mem_smoothingB_iff, neg_mem_smoothingB_iff, exists_chart_smoothingB⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- The plane chart `e` of the surface is a crossing chart of the link diagram `D` at the point
`p`: it is smooth, centred at `p`, its image contains the closed disc of radius `2`, the diagram
is the union of the two coordinate axes in it, and the marked pair of corners of `D` at `p`
consists of the first and the third quadrant. -/
structure IsCrossingChart [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) (p : F)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) : Prop where
  isSmoothChart : IsSmoothChart (𝓡 2) e
  mem_source : p ∈ e.source
  map_eq_zero : e p = 0
  closedBall_subset : Metric.closedBall 0 2 ⊆ e.target
  mem_iff : ∀ q ∈ e.source, (q ∈ D.carrier ↔ e q 0 = 0 ∨ e q 1 = 0)
  mark_eq : D.mark p = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop)

/-- The link diagram `D'` is obtained from the link diagram `D` by surgery in the plane chart
`e` with the subset `P` of the plane: inside the chart `D'` is the set `P` and marks nothing,
outside the chart `D'` has the curves and the marked corners of `D`. -/
def IsSurgery [IsManifold (𝓡∂ 2) ∞ F]
    (D D' : SurfaceDiagram B) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (P : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ q ∈ e.source, (q ∈ D'.carrier ↔ e q ∈ P) ∧
      D'.mark q = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop)) ∧
    ∀ q ∉ e.source, (q ∈ D'.carrier ↔ q ∈ D.carrier) ∧ D'.mark q = D.mark q

/-- The result of a surgery is unique. -/
theorem IsSurgery.unique [IsManifold (𝓡∂ 2) ∞ F] {D D₁ D₂ : SurfaceDiagram B}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Set (EuclideanSpace ℝ (Fin 2))}
    (h₁ : IsSurgery D D₁ e P) (h₂ : IsSurgery D D₂ e P) : D₁ = D₂ := by
  refine ext' (Set.ext fun q => ?_) (funext fun q => ?_)
  · by_cases hq : q ∈ e.source
    · rw [(h₁.1 q hq).1, (h₂.1 q hq).1]
    · rw [(h₁.2 q hq).1, (h₂.2 q hq).1]
  · by_cases hq : q ∈ e.source
    · rw [(h₁.1 q hq).2, (h₂.1 q hq).2]
    · rw [(h₁.2 q hq).2, (h₂.2 q hq).2]

/-- A surgery depends only on the source of the chart and on the preimage of the picture. -/
theorem IsSurgery.congr [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B}
    {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {P P' : Set (EuclideanSpace ℝ (Fin 2))} (h : IsSurgery D D' e P)
    (hs : e'.source = e.source) (hP : ∀ q ∈ e.source, (e' q ∈ P' ↔ e q ∈ P)) :
    IsSurgery D D' e' P' := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [hs] at hq
    exact ⟨(h.1 q hq).1.trans (hP q hq).symm, (h.1 q hq).2⟩
  · rw [hs] at hq
    exact h.2 q hq

/-- The crossing of a crossing chart is a crossing of the diagram. -/
theorem IsCrossingChart.mem_crossings [IsManifold (𝓡∂ 2) ∞ F] {D : SurfaceDiagram B} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (h : IsCrossingChart D p e) :
    p ∈ D.crossings :=
  isCrossingAt_iff.2 ⟨e, h.isSmoothChart, h.mem_source, h.map_eq_zero, h.mem_iff, h.mark_eq⟩

/-- In a crossing chart, the only crossing of the diagram is the centre. -/
theorem IsCrossingChart.notMem_crossings [IsManifold (𝓡∂ 2) ∞ F] {D : SurfaceDiagram B} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (h : IsCrossingChart D p e) {q : F}
    (hq : q ∈ e.source) (hqp : q ≠ p) : q ∉ D.crossings := by
  intro hq'
  have hqK : q ∈ D.carrier := D.crossings_subset hq'
  have hne : e q ≠ 0 := fun h0 => hqp (e.injOn hq h.mem_source (h0.trans h.map_eq_zero.symm))
  exact not_isCrossingAt_of_isArcAt
    (isArcAt_of_isSmoothChart_cross h.isSmoothChart h.mem_iff hq hqK hne) _ hq'

/-- In a crossing chart, the diagram marks nothing away from the centre. -/
theorem IsCrossingChart.mark_eq_false [IsManifold (𝓡∂ 2) ∞ F] {D : SurfaceDiagram B} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (h : IsCrossingChart D p e) {q : F}
    (hq : q ∈ e.source) (hqp : q ≠ p) :
    D.mark q = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop) :=
  D.mark_eq_false_of_notMem (h.notMem_crossings hq hqp)

/-- The two smoothings of a Kauffman triple are the surgeries of the diagram in a crossing chart
with the two standard smoothings of the cross. -/
theorem isKauffmanTriple_iff [IsManifold (𝓡∂ 2) ∞ F] {D DA DB : SurfaceDiagram B} :
    D.IsKauffmanTriple DA DB ↔
      ∃ (p : F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))),
        IsCrossingChart D p e ∧ IsSurgery D DA e smoothingA ∧ IsSurgery D DB e smoothingB := by
  constructor
  · rintro ⟨p, e, he, hp, hp0, hball, hD, hm, hA, hB', hAo, hBo, hmark⟩
    have hc : IsCrossingChart D p e :=
      ⟨he, hp, hp0, hball, (image_inter_source_eq_iff e _ _).1 hD, hm⟩
    have key : ∀ (D' : SurfaceDiagram B) (P : Set (EuclideanSpace ℝ (Fin 2))),
        (0 : EuclideanSpace ℝ (Fin 2)) ∉ P → e '' (D'.carrier ∩ e.source) = P ∩ e.target →
        D'.carrier \ e.source = D.carrier \ e.source → (∀ q, q ≠ p → D'.mark q = D.mark q) →
        IsSurgery D D' e P := by
      intro D' P h0 hP ho hmk
      have hP' := (image_inter_source_eq_iff e _ _).1 hP
      refine ⟨fun q hq => ⟨hP' q hq, ?_⟩, fun q hq => ⟨?_, ?_⟩⟩
      · by_cases hqp : q = p
        · subst hqp
          refine D'.mark_eq_false_of_notMem fun hq' => h0 ?_
          have := (hP' q hq).1 (D'.crossings_subset hq')
          rwa [hp0] at this
        · rw [hmk q hqp]
          exact hc.mark_eq_false hq hqp
      · have h1 : q ∈ D'.carrier \ e.source ↔ q ∈ D.carrier \ e.source := by rw [ho]
        simpa [hq] using h1
      · exact hmk q fun hqp => hq (hqp ▸ hp)
    exact ⟨p, e, hc, key DA _ zero_notMem_smoothingA hA hAo fun q hq => (hmark q hq).1,
      key DB _ zero_notMem_smoothingB hB' hBo fun q hq => (hmark q hq).2⟩
  · rintro ⟨p, e, hc, hA, hB'⟩
    have key : ∀ (D' : SurfaceDiagram B) (P : Set (EuclideanSpace ℝ (Fin 2))),
        IsSurgery D D' e P → e '' (D'.carrier ∩ e.source) = P ∩ e.target ∧
        D'.carrier \ e.source = D.carrier \ e.source ∧ ∀ q, q ≠ p → D'.mark q = D.mark q := by
      intro D' P hs
      refine ⟨(image_inter_source_eq_iff e _ _).2 fun q hq => (hs.1 q hq).1, ?_, fun q hqp => ?_⟩
      · ext q
        by_cases hq : q ∈ e.source
        · simp [hq]
        · simp [hq, (hs.2 q hq).1]
      · by_cases hq : q ∈ e.source
        · rw [(hs.1 q hq).2, hc.mark_eq_false hq hqp]
        · exact (hs.2 q hq).2
    obtain ⟨a1, a2, a3⟩ := key DA _ hA
    obtain ⟨b1, b2, b3⟩ := key DB _ hB'
    exact ⟨p, e, hc.isSmoothChart, hc.mem_source, hc.map_eq_zero, hc.closedBall_subset,
      (image_inter_source_eq_iff e _ _).2 hc.mem_iff, hc.mark_eq, a1, b1, a2, b2,
      fun q hq => ⟨a3 q hq, b3 q hq⟩⟩

end SurfaceDiagram

end Skein
