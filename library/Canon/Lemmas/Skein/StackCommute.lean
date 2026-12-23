/-
Stacking two stated boundary tangles with disjoint projections, whose ends lie over different
components of the end locus, does not depend on the order, up to isotopy.
-/
import Canon.Lemmas.Skein.StackAbove

/-!
# Tangles with disjoint projections commute

Two stated boundary tangles whose projections to the surface are disjoint can pass through each
other's heights.  If moreover no end of the first lies over the same connected component of the
end locus as an end of the second, the condition on the heights of the ends is not affected, and
the two stacks are isotopic.  This is so when one of the two has no point on the boundary of the
thickened surface.

## Main results

* `Skein.StatedTangle.stack_comm_isotopic_of_ends`: the stack of `T` above `U` is isotopic to
  the stack of `U` above `T`, for `T` and `U` with disjoint projections and with ends over
  different components of the end locus.
* `Skein.StatedTangle.stack_comm_isotopic`: the case of a tangle `T` without boundary points.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

open TangleStack in
/-- **Tangles with disjoint projections commute.**  Let `T` and `U` be stated boundary tangles
whose projections to the surface are disjoint, such that no boundary point of `T` lies over the
same connected component of the end locus as a boundary point of `U`.  Then the stack of `T`
above `U` is isotopic to the stack of `U` above `T`: `T` is moved down and `U` up, through each
other's heights. -/
theorem StatedTangle.stack_comm_isotopic_of_ends {X : Set S} {L : Type*}
    (T U : StatedTangle I X L) (hd : Disjoint (Prod.fst '' T.1.1) (Prod.fst '' U.1.1))
    (hends : ∀ p ∈ T.1.1, ∀ q ∈ U.1.1, p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      connectedComponentIn X p.1 ≠ connectedComponentIn X q.1) :
    (T.stack U).IsotopicB (U.stack T) := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, ht₁, hB₁, he₁⟩ := T.2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, ht₂, hB₂, he₂⟩ := U.2
  have e0 : Height.mix Height.up Height.down 0 = Height.up := funext (Height.mix_zero _ _)
  have e0' : Height.mix Height.down Height.up 0 = Height.down := funext (Height.mix_zero _ _)
  have e1 : Height.mix Height.up Height.down 1 = Height.down := funext (Height.mix_one _ _)
  have e1' : Height.mix Height.down Height.up 1 = Height.up := funext (Height.mix_one _ _)
  refine ⟨n₁ + n₂, m₁ + m₂,
    fun u => Fin.append (fun i => Prod.map (id : S → S) (Height.mix Height.up Height.down u) ∘ c₁ i)
      (fun i => Prod.map (id : S → S) (Height.mix Height.down Height.up u) ∘ c₂ i),
    fun u => Fin.append (fun j => Prod.map (id : S → S) (Height.mix Height.up Height.down u) ∘ a₁ j)
      (fun j => Prod.map (id : S → S) (Height.mix Height.down Height.up u) ∘ a₂ j),
    Fin.append σ₁ σ₂,
    isSmoothBandDeformation_append
      (isSmoothBandDeformation_push (isSmoothBandDeformation_const ht₁.1)
        (Height.contDiff_mix Height.contDiff_up Height.contDiff_down))
      (isSmoothBandDeformation_push (isSmoothBandDeformation_const ht₂.1)
        (Height.contDiff_mix Height.contDiff_down Height.contDiff_up)),
    fun u _ => isTangleParam_append_of_ends
      (isTangleParam_push ht₁ (Height.contDiff_mix_apply Height.contDiff_up Height.contDiff_down u)
        (Height.deriv_mix_pos Height.differentiable_up Height.differentiable_down
          Height.deriv_up_pos Height.deriv_down_pos u))
      (isTangleParam_push ht₂ (Height.contDiff_mix_apply Height.contDiff_down Height.contDiff_up u)
        (Height.deriv_mix_pos Height.differentiable_down Height.differentiable_up
          Height.deriv_down_pos Height.deriv_up_pos u))
      ?_ ?_, ?_, ?_⟩
  · rw [bandSystemSet_comp, bandSystemSet_comp, ← hB₁, ← hB₂]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have e1 : (Prod.map (id : S → S) (Height.mix Height.down Height.up u) q).1 =
        (Prod.map (id : S → S) (Height.mix Height.up Height.down u) p).1 := congrArg Prod.fst e
    have e1 : q.1 = p.1 := e1
    exact disjoint_left.1 hd (mem_image_of_mem Prod.fst hp) (e1 ▸ mem_image_of_mem Prod.fst hq)
  · rw [bandSystemSet_comp, bandSystemSet_comp, ← hB₁, ← hB₂]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hpq
    exact absurd hpq (hends p hp q hq (prodMap_id_mem_boundary_iff.1 hpb)
      (prodMap_id_mem_boundary_iff.1 hqb))
  · change (Prod.map id Height.up '' T.1.1 ∪ Prod.map id Height.down '' U.1.1,
      fun l => Prod.map id Height.up '' T.1.2 l ∪ Prod.map id Height.down '' U.1.2 l) = _
    rw [hB₁, hB₂, he₁, he₂]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [bandSystemSet_append, bandSystemSet_comp, e0, e0']
    · simp only [bandEnds_append, bandEnds_comp, e0, e0']
  · change (Prod.map id Height.up '' U.1.1 ∪ Prod.map id Height.down '' T.1.1,
      fun l => Prod.map id Height.up '' U.1.2 l ∪ Prod.map id Height.down '' T.1.2 l) = _
    rw [hB₁, hB₂, he₁, he₂]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [bandSystemSet_append, bandSystemSet_comp, e1, e1']
      exact union_comm _ _
    · simp only [bandEnds_append, bandEnds_comp, e1, e1']
      exact union_comm _ _

/-- The stack of a tangle `T` without boundary points, a framed link, above a tangle `U` whose
projection is disjoint from that of `T` is isotopic to the stack of `U` above `T`. -/
theorem StatedTangle.stack_comm_isotopic {X : Set S} {L : Type*} (T U : StatedTangle I X L)
    (hd : Disjoint (Prod.fst '' T.1.1) (Prod.fst '' U.1.1))
    (hT : ∀ p ∈ T.1.1, p ∉ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    (T.stack U).IsotopicB (U.stack T) :=
  T.stack_comm_isotopic_of_ends U hd fun p hp _ _ hpb _ => absurd hpb (hT p hp)

end Skein
