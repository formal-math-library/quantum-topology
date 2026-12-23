/-
The stated ends of the middle lines of the tangles of an exchange of states.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.CapCores
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.TripleBands
import Canon.Lemmas.Skein.Cut.FamilySum

/-!
# The stated ends of the tangles of an exchange

In the picture of an exchange of states the first tangle has two strands which end at the boundary,
and the third one has a cap instead, which does not meet the boundary.  So the third tangle has no
end in the picture, and the ends of the first one are those of the third and the two ends of the
strands, with the two states of the exchange.

## Main results

* `Links5.coreEnds_eq_of_addEnds`: the stated ends of the middle lines of the first tangle.
* `Links5.core_end_notMem_halfBall`: the third tangle has no end in the picture.
-/

open Set Skein
open Canon.Skein (endTime endTime_mem)
open Skein.KRel (fromEnd)
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {μ ν : ℤˣ}
  {ψ : EuclideanHalfSpace 2 → F} {f : ℝ → ℝ} {n m n₃ m₃ : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ} {c₃ : Fin n₃ → ℝ × ℝ → F × ℝ} {a₃ : Fin m₃ → ℝ × ℝ → F × ℝ}

theorem fromEnd_zero_eq_endTime (b : Bool) : fromEnd b 0 = endTime b := by
  cases b <;> simp [endTime]

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- At a common end the middle lines end at the same point. -/
theorem IsSameEnd.end_eq {q : Fin m × Bool} {q₃ : Fin m₃ × Bool} (h : IsSameEnd a q a₃ q₃) :
    a q.1 (endTime q.2, 0) = a₃ q₃.1 (endTime q₃.2, 0) := by
  obtain ⟨v, -, δ, hδ, h⟩ := h
  have h0 := h 0 ⟨le_rfl, hδ.le⟩ 0 (by norm_num)
  rwa [mul_zero, fromEnd_zero_eq_endTime, fromEnd_zero_eq_endTime] at h0

/-- **The stated ends of the first tangle of an exchange** are those of the third and the two ends
of the strands. -/
theorem coreEnds_eq_of_addEnds {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ}
    (h : KRel.IsStrandParam o ψ f c a ju jl eu el μu μl)
    (hend₃ : ∀ q₃ : Fin m₃ × Bool, ∃ q : Fin m × Bool, q ≠ (ju, eu) ∧ q ≠ (jl, el) ∧
      IsSameEnd a₃ q₃ a q)
    (hend : ∀ q : Fin m × Bool, q ≠ (ju, eu) → q ≠ (jl, el) → ∃ q₃ : Fin m₃ × Bool,
      IsSameEnd a q a₃ q₃) {σ : Fin m → Bool → ℤˣ} {σ₃ : Fin m₃ → Bool → ℤˣ}
    (hσ : bandEnds a σ = addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) μ ν) :
    coreEnds a (fun q => σ q.1 q.2) = coreEnds a₃ (fun q => σ₃ q.1 q.2) ∪
      {((ψ (halfPlanePt 0 (-1)), f 1), μ), ((ψ (halfPlanePt 0 1), f 0), ν)} := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hlab : ∀ (q : Fin m × Bool) (l : ℤˣ), a q.1 (endTime q.2, 0) ∈
      addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν l →
      σ q.1 q.2 = l := fun q l hl =>
    h.param.label_eq_of_mem_bandEnds ⟨0, h0, by cases q.2 <;> rfl⟩ (hσ ▸ hl)
  have hst : ∀ (q : Fin m × Bool) (q₃ : Fin m₃ × Bool),
      a q.1 (endTime q.2, 0) = a₃ q₃.1 (endTime q₃.2, 0) → σ q.1 q.2 = σ₃ q₃.1 q₃.2 :=
    fun q q₃ e => hlab q _ (.inl (.inl (e ▸ mem_bandEnds_of_mem_endSegment σ₃
      ⟨0, h0, by cases q₃.2 <;> rfl⟩)))
  have hu : (a ju (endTime eu, 0), σ ju eu) = ((ψ (halfPlanePt 0 (-1)), f 1), μ) := by
    have e : a ju (endTime eu, 0) = (ψ (halfPlanePt 0 (-1)), f 1) := by
      have e := h.upper 0 ⟨le_rfl, div_nonneg (by norm_num) h.speed_upper_pos.le⟩ 0 h0
      rwa [fromEnd_zero_eq_endTime, KRel.upperStrand_apply, mul_zero, sub_zero,
        Real.smoothTransition.one_of_one_le le_rfl, zero_div, add_zero] at e
    refine Prod.ext e (hlab (ju, eu) μ (.inl (.inr ⟨?_, rfl⟩)))
    exact ⟨(halfPlanePt 0 (-1), 1), by simp [halfPlanePt], e.symm⟩
  have hl : (a jl (endTime el, 0), σ jl el) = ((ψ (halfPlanePt 0 1), f 0), ν) := by
    have e : a jl (endTime el, 0) = (ψ (halfPlanePt 0 1), f 0) := by
      have e := h.lower 0 ⟨le_rfl, div_nonneg (by norm_num) h.speed_lower_pos.le⟩ 0 h0
      rwa [fromEnd_zero_eq_endTime, KRel.lowerStrand_apply, mul_zero, zero_div] at e
    refine Prod.ext e (hlab (jl, el) ν (.inr ⟨?_, rfl⟩))
    exact ⟨(halfPlanePt 0 1, 0), by simp [halfPlanePt], e.symm⟩
  refine Subset.antisymm ?_ (union_subset ?_ (insert_subset_iff.2 ⟨⟨(ju, eu), hu⟩,
    singleton_subset_iff.2 ⟨(jl, el), hl⟩⟩))
  · rintro _ ⟨q, rfl⟩
    by_cases hqu : q = (ju, eu)
    · exact .inr (.inl (hqu ▸ hu))
    by_cases hql : q = (jl, el)
    · exact .inr (.inr (hql ▸ hl))
    obtain ⟨q₃, hq⟩ := hend q hqu hql
    exact .inl ⟨q₃, (Prod.ext hq.end_eq (hst q q₃ hq.end_eq)).symm⟩
  · rintro _ ⟨q₃, rfl⟩
    obtain ⟨q, -, -, hq⟩ := hend₃ q₃
    exact ⟨q, Prod.ext hq.end_eq.symm (hst q q₃ hq.end_eq.symm)⟩

/-- **The third tangle of an exchange has no end in the picture.** -/
theorem core_end_notMem_halfBall (hψ : IsOrientedHalfDisc o ψ)
    (h₃ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c₃ a₃)
    (hcap : bandSystemSet c₃ a₃ ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endCap ∩ standardHalfBall)) (j : Fin m₃) (b : Bool) :
    a₃ j (endTime b, 0) ∉ Prod.map ψ f '' standardHalfBall := by
  intro hy
  have hp : ((endTime b, 0) : ℝ × ℝ) ∈ bandRect := ⟨endTime_mem b, by norm_num⟩
  have hb : endTime b ∈ ({0, 1} : Set ℝ) := by cases b <;> simp [endTime]
  obtain ⟨p, ⟨⟨hp1, -⟩, -⟩, e⟩ := hcap.subset ⟨.inr (mem_iUnion.2 ⟨j, _, hp, rfl⟩), hy⟩
  have h0 : p.1.1 0 = 0 := (hψ.2.2.2 p.1).1 <| by
    rw [show ψ p.1 = (a₃ j (endTime b, 0)).1 from congrArg Prod.fst e]
    exact (h₃.2.1 j _ hb 0 (by norm_num)).1
  rw [h0, Real.smoothTransition.one_of_one_le (by norm_num)] at hp1
  nlinarith [mul_self_nonneg (p.1.1 1)]

end Links5
