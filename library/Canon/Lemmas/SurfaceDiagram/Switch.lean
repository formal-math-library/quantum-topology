/-
Switching a crossing of a link diagram on a surface exchanges its two smoothings.
-/
import Canon.Lemmas.SurfaceDiagram.Chart
import Canon.Lemmas.SurfaceDiagram.Marks

/-!
# Switching a crossing

The mark of a crossing of a link diagram is one of the two pairs of opposite corners.  Marking
the other pair, which switches the crossing, exchanges the two smoothings: the reflection of a
crossing chart in its second axis is a crossing chart of the switched diagram, and it carries
each standard smoothing of the cross onto the other.

## Main results

* `Skein.SurfaceDiagram.IsCrossingChart.exists_switch`: the diagram with a crossing switched.
* `Skein.SurfaceDiagram.IsKauffmanTriple.exists_switch`: switching a crossing exchanges its two
  smoothings.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace SurfaceDiagram

/-- The reflection in the second axis carries the second standard smoothing of the cross onto
the first. -/
theorem reflect_mem_smoothingA_iff (x : EuclideanSpace ℝ (Fin 2)) :
    reflect x ∈ smoothingA ↔ x ∈ smoothingB := by
  rw [mem_smoothingA_iff_sq, mem_smoothingB_iff_sq, reflect_apply_zero, reflect_apply_one,
    sub_neg_eq_add, neg_add_eq_sub, add_comm]

/-- The reflection in the second axis carries the first standard smoothing of the cross onto
the second. -/
theorem reflect_mem_smoothingB_iff (x : EuclideanSpace ℝ (Fin 2)) :
    reflect x ∈ smoothingB ↔ x ∈ smoothingA := by
  rw [mem_smoothingA_iff_sq, mem_smoothingB_iff_sq, reflect_apply_zero, reflect_apply_one,
    sub_neg_eq_add, neg_add_eq_sub, add_comm (x 1) (x 0)]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- A crossing of a link diagram can be switched: there is a link diagram with the same curves
and the same marks away from the crossing `p`, whose marked pair of corners at `p` is the other
one, the union of the second and fourth quadrants of a crossing chart of the given diagram. -/
theorem IsCrossingChart.exists_switch [IsManifold (𝓡∂ 2) ∞ F] {D : SurfaceDiagram B} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (h : IsCrossingChart D p e) :
    ∃ D' : SurfaceDiagram B, D'.carrier = D.carrier ∧ (∀ q, q ≠ p → D'.mark q = D.mark q) ∧
      D'.mark p = ((fun q => e q 0 * e q 1 < 0 : F → Prop) : Filter.Germ (𝓝 p) Prop) :=
  D.exists_switch_of_isSmoothChart h.isSmoothChart h.mem_source h.map_eq_zero h.mem_iff

/-- **Switching a crossing exchanges its two smoothings.**  If `DA` and `DB` are the two
smoothings of the link diagram `D` at a crossing, there is a link diagram `D'`, different from
`D`, with the same curves as `D` and the same marks except at one point, of which `DB` and `DA`
are the two smoothings, in this order. -/
theorem IsKauffmanTriple.exists_switch [IsManifold (𝓡∂ 2) ∞ F] {D DA DB : SurfaceDiagram B}
    (h : D.IsKauffmanTriple DA DB) :
    ∃ D' : SurfaceDiagram B, D'.carrier = D.carrier ∧ D' ≠ D ∧
      (∃ p, ∀ q, q ≠ p → D'.mark q = D.mark q) ∧ D'.IsKauffmanTriple DB DA := by
  obtain ⟨p, e, hc, hA, hB⟩ := isKauffmanTriple_iff.1 h
  obtain ⟨D', hcar, hmark, hp⟩ := hc.exists_switch
  refine ⟨D', hcar, fun heq => ?_, ⟨p, hmark⟩, isKauffmanTriple_iff.2
    ⟨p, e.transHomeomorph reflect.toContinuousLinearEquiv.toHomeomorph, ?_, ?_, ?_⟩⟩
  · refine germ_mul_pos_ne_germ_mul_neg hc.mem_source hc.map_eq_zero ?_
    rw [← hc.mark_eq, ← hp, heq]
  · refine ⟨hc.isSmoothChart.transLinear _, hc.mem_source, ?_, fun y hy => ?_, fun q hq => ?_, ?_⟩
    · show reflect (e p) = 0
      rw [hc.map_eq_zero, map_zero]
    · refine hc.closedBall_subset ?_
      rw [mem_closedBall_zero_iff] at hy ⊢
      exact (reflect.symm.norm_map y).le.trans hy
    · show q ∈ D'.carrier ↔ reflect (e q) 0 = 0 ∨ reflect (e q) 1 = 0
      rw [hcar, reflect_apply_zero, reflect_apply_one, neg_eq_zero]
      exact hc.mem_iff q hq
    · rw [hp]
      refine congrArg _ (funext fun q => propext ?_)
      show e q 0 * e q 1 < 0 ↔ 0 < reflect (e q) 0 * reflect (e q) 1
      rw [reflect_apply_zero, reflect_apply_one, neg_mul, neg_pos]
  · refine ⟨fun q hq => ⟨((hB.1 q hq).1).trans (reflect_mem_smoothingA_iff (e q)).symm,
      (hB.1 q hq).2⟩, fun q hq => ⟨?_, ?_⟩⟩
    · rw [hcar]
      exact (hB.2 q hq).1
    · rw [hmark q fun hqp => hq (hqp ▸ hc.mem_source)]
      exact (hB.2 q hq).2
  · refine ⟨fun q hq => ⟨((hA.1 q hq).1).trans (reflect_mem_smoothingB_iff (e q)).symm,
      (hA.1 q hq).2⟩, fun q hq => ⟨?_, ?_⟩⟩
    · rw [hcar]
      exact (hA.2 q hq).1
    · rw [hmark q fun hqp => hq (hqp ▸ hc.mem_source)]
      exact (hA.2 q hq).2

end SurfaceDiagram

end Skein
