import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Quadrants about a singular value

Near a value `p` of a map to the plane, the image of a set lies in the quadrants that the germs of
the set at the points over `p` enter. A quadrant that none of them enters gives a connected set
off the image that meets both axes. The graph of a strictly monotone function through `p` stays in
the two quadrants of its sign of slope.

## Main definitions

* `Canon.openQuadrantAt`, `Canon.closedQuadrantAt`
* `Canon.slopeQuadrants`: the two quadrants of a sign of slope.

## Main results

* `Canon.exists_image_near_mem_quadrants`
* `Canon.exists_free_quadrant`
* `Canon.graph_mem_slopeQuadrants`
-/

open Set Metric Filter Function
open scoped Topology

namespace Canon

/-- The open quadrant about `p` to the right of it if `k.1` and above it if `k.2`. -/
def openQuadrantAt (p : ℝ × ℝ) (k : Bool × Bool) : Set (ℝ × ℝ) :=
  {q | (bif k.1 then p.1 < q.1 else q.1 < p.1) ∧ bif k.2 then p.2 < q.2 else q.2 < p.2}

/-- The closed quadrant about `p` to the right of it if `k.1` and above it if `k.2`. -/
def closedQuadrantAt (p : ℝ × ℝ) (k : Bool × Bool) : Set (ℝ × ℝ) :=
  {q | (bif k.1 then p.1 ≤ q.1 else q.1 ≤ p.1) ∧ bif k.2 then p.2 ≤ q.2 else q.2 ≤ p.2}

/-- The two quadrants about a point that the lines of positive slope through it enter, if `s`, or
those of negative slope. -/
def slopeQuadrants (s : Bool) : Set (Bool × Bool) :=
  {k | (k.1 == k.2) = s}

variable {p q : ℝ × ℝ} {k k' : Bool × Bool}

/-- A closed quadrant meets only the open quadrant of its signs. -/
theorem eq_of_mem_openQuadrantAt (h : q ∈ openQuadrantAt p k) (h' : q ∈ closedQuadrantAt p k') :
    k = k' := by
  obtain ⟨s, t⟩ := k
  obtain ⟨s', t'⟩ := k'
  cases s <;> cases t <;> cases s' <;> cases t' <;>
    simp [openQuadrantAt, closedQuadrantAt] at h h' ⊢ <;> linarith [h.1, h.2, h'.1, h'.2]

variable {X : Type*} [TopologicalSpace X] {Φ : X → ℝ × ℝ} {C : Set X} {δ₀ : ℝ}
  {Q : X → Set (Bool × Bool)}

/-- What holds near every point over a value holds at every point over the values near it. -/
theorem exists_forall_near_of_eventually {P : X → Prop} (hδ₀ : 0 < δ₀)
    (hC : IsCompact (C ∩ Φ ⁻¹' closedBall p δ₀)) (hΦ : ContinuousOn Φ C)
    (h : ∀ z ∈ C, Φ z = p → ∀ᶠ w in 𝓝[C] z, P w) :
    ∃ δ > 0, δ ≤ δ₀ ∧ ∀ w ∈ C, Φ w ∈ closedBall p δ → P w := by
  choose U hUnhds hUP using fun z hz hzp =>
    (eventually_nhdsWithin_iff.1 (h z hz hzp)).exists_mem
  set O : Set X := ⋃ (z) (hz : z ∈ C) (hzp : Φ z = p), interior (U z hz hzp)
  have hO : IsOpen O :=
    isOpen_iUnion fun z => isOpen_iUnion fun hz => isOpen_iUnion fun hzp => isOpen_interior
  have hK : IsClosed (Φ '' ((C ∩ Φ ⁻¹' closedBall p δ₀) \ O)) :=
    ((hC.diff hO).image_of_continuousOn (hΦ.mono fun w hw => hw.1.1)).isClosed
  have hp : p ∉ Φ '' ((C ∩ Φ ⁻¹' closedBall p δ₀) \ O) := fun ⟨z, ⟨⟨hz, _⟩, hzO⟩, hzp⟩ =>
    hzO (by
      simp only [O, mem_iUnion]
      exact ⟨z, hz, hzp, mem_interior_iff_mem_nhds.2 (hUnhds z hz hzp)⟩)
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hK.isOpen_compl.mem_nhds hp)
  refine ⟨min δ δ₀, lt_min hδ hδ₀, min_le_right _ _, fun w hw hwp => ?_⟩
  by_cases hwO : w ∈ O
  · simp only [O, mem_iUnion] at hwO
    obtain ⟨z, hz, hzp, hwz⟩ := hwO
    exact hUP z hz hzp w (interior_subset hwz) hw
  · exact absurd ⟨w, ⟨⟨hw, closedBall_subset_closedBall (min_le_right _ _) hwp⟩, hwO⟩, rfl⟩
      (hball (closedBall_subset_closedBall (min_le_left _ _) hwp))

/-- Near a value the image of a set lies in the quadrants entered at the points over it. -/
theorem exists_image_near_mem_quadrants (hδ₀ : 0 < δ₀)
    (hC : IsCompact (C ∩ Φ ⁻¹' closedBall p δ₀)) (hΦ : ContinuousOn Φ C)
    (hgerm : ∀ z ∈ C, Φ z = p →
      ∀ᶠ w in 𝓝[C] z, Φ w = p ∨ ∃ k ∈ Q z, Φ w ∈ openQuadrantAt p k) :
    ∃ δ > 0, ∀ w ∈ C, Φ w ∈ closedBall p δ →
      Φ w = p ∨ ∃ z ∈ C, Φ z = p ∧ ∃ k ∈ Q z, Φ w ∈ openQuadrantAt p k :=
  let ⟨δ, hδ, _, h⟩ := exists_forall_near_of_eventually hδ₀ hC hΦ fun z hz hzp =>
    (hgerm z hz hzp).mono fun _ hw => hw.imp_right fun h => ⟨z, hz, hzp, h⟩
  ⟨δ, hδ, h⟩

/-- A closed quadrant in a ball, without its corner, is connected. -/
theorem isPreconnected_closedQuadrantAt_inter (p : ℝ × ℝ) (k : Bool × Bool) (δ : ℝ) :
    IsPreconnected ((closedQuadrantAt p k ∩ closedBall p δ) \ {p}) := by
  set A := closedQuadrantAt p k ∩ closedBall p δ ∩
    {q | bif k.1 then p.1 < q.1 else q.1 < p.1}
  set B := closedQuadrantAt p k ∩ closedBall p δ ∩
    {q | bif k.2 then p.2 < q.2 else q.2 < p.2}
  obtain ⟨s, t⟩ := k
  have hfst : IsLinearMap ℝ (Prod.fst : ℝ × ℝ → ℝ) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hsnd : IsLinearMap ℝ (Prod.snd : ℝ × ℝ → ℝ) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hquad : Convex ℝ (closedQuadrantAt p (s, t)) := by
    cases s <;> cases t <;> simp only [closedQuadrantAt, cond_true, cond_false, ofPred_and]
    · exact (convex_halfSpace_le hfst _).inter (convex_halfSpace_le hsnd _)
    · exact (convex_halfSpace_le hfst _).inter (convex_halfSpace_ge hsnd _)
    · exact (convex_halfSpace_ge hfst _).inter (convex_halfSpace_le hsnd _)
    · exact (convex_halfSpace_ge hfst _).inter (convex_halfSpace_ge hsnd _)
  have hA : Convex ℝ A := by
    refine (hquad.inter (convex_closedBall p δ)).inter ?_
    cases s
    · exact convex_halfSpace_lt hfst _
    · exact convex_halfSpace_gt hfst _
  have hB : Convex ℝ B := by
    refine (hquad.inter (convex_closedBall p δ)).inter ?_
    cases t
    · exact convex_halfSpace_lt hsnd _
    · exact convex_halfSpace_gt hsnd _
  have hAB : (closedQuadrantAt p (s, t) ∩ closedBall p δ) \ {p} = A ∪ B := by
    ext q
    simp only [A, B, Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, hq⟩, hne⟩
      rcases eq_or_ne q.1 p.1 with e | e
      · refine .inr ⟨⟨⟨h₁, h₂⟩, hq⟩, ?_⟩
        have e' : q.2 ≠ p.2 := fun e' => hne (Prod.ext e e')
        cases t <;> exact lt_of_le_of_ne h₂ (by first | exact e' | exact e'.symm)
      · refine .inl ⟨⟨⟨h₁, h₂⟩, hq⟩, ?_⟩
        cases s <;> exact lt_of_le_of_ne h₁ (by first | exact e | exact e.symm)
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> refine ⟨h, ?_⟩ <;> rintro rfl
      · cases s <;> exact lt_irrefl _ h'
      · cases t <;> exact lt_irrefl _ h'
  rw [hAB]
  rcases le_or_gt δ 0 with hδ | hδ
  · have hsub : A ∪ B ⊆ (∅ : Set (ℝ × ℝ)) := by
      rintro q hq
      rw [← hAB] at hq
      exact hq.2 (dist_le_zero.1 ((mem_closedBall.1 hq.1.2).trans hδ))
    rw [subset_empty_iff.1 hsub]
    exact isPreconnected_empty
  · have hm : (p.1 + (bif s then δ else -δ), p.2 + (bif t then δ else -δ)) ∈ A ∩ B := by
      cases s <;> cases t <;>
        simp [A, B, closedQuadrantAt, Prod.dist_eq, abs_of_pos hδ, hδ, hδ.le]
    exact hA.isPreconnected.union _ hm.1 hm.2 hB.isPreconnected

/-- A quadrant that no germ at a point over `p` enters gives a connected set off the image that
meets a horizontal and a vertical half axis at `p`. -/
theorem exists_free_quadrant (hδ₀ : 0 < δ₀)
    (hC : IsCompact (C ∩ Φ ⁻¹' closedBall p δ₀)) (hΦ : ContinuousOn Φ C)
    (hgerm : ∀ z ∈ C, Φ z = p →
      ∀ᶠ w in 𝓝[C] z, Φ w = p ∨ ∃ k ∈ Q z, Φ w ∈ openQuadrantAt p k)
    (hk : ∀ z ∈ C, Φ z = p → k ∉ Q z) :
    ∃ S : Set (ℝ × ℝ), IsPreconnected S ∧ S ⊆ closedBall p δ₀ ∧ Disjoint S (Φ '' C) ∧
      (∃ q ∈ S, q.2 = p.2 ∧ q.1 ≠ p.1) ∧ ∃ q ∈ S, q.1 = p.1 ∧ q.2 ≠ p.2 := by
  obtain ⟨δ, hδ, h⟩ := exists_image_near_mem_quadrants hδ₀ hC hΦ hgerm
  set ε := min δ δ₀
  have hε : 0 < ε := lt_min hδ hδ₀
  refine ⟨(closedQuadrantAt p k ∩ closedBall p ε) \ {p},
    isPreconnected_closedQuadrantAt_inter p k ε,
    fun q hq => closedBall_subset_closedBall (min_le_right _ _) hq.1.2, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨⟨hq, hqε⟩, hqp⟩ ⟨w, hw, rfl⟩
    rcases h w hw (closedBall_subset_closedBall (min_le_left _ _) hqε) with
      e | ⟨z, hz, hzp, k', hk', hmem⟩
    · exact hqp e
    · exact hk z hz hzp (eq_of_mem_openQuadrantAt hmem hq ▸ hk')
  all_goals obtain ⟨s, t⟩ := k
  · refine ⟨(p.1 + (bif s then ε else -ε), p.2), ⟨⟨?_, ?_⟩, ?_⟩, rfl, ?_⟩ <;>
      cases s <;> cases t <;>
      simp [closedQuadrantAt, Prod.dist_eq, abs_of_pos hε, hε.le, hε.ne', Prod.ext_iff]
  · refine ⟨(p.1, p.2 + (bif t then ε else -ε)), ⟨⟨?_, ?_⟩, ?_⟩, rfl, ?_⟩ <;>
      cases s <;> cases t <;>
      simp [closedQuadrantAt, Prod.dist_eq, abs_of_pos hε, hε.le, hε.ne', Prod.ext_iff]

/-- The graph of a function rising strictly through `p`, or falling strictly through it, stays
off `p` in the two quadrants of that sign of slope. -/
theorem graph_mem_slopeQuadrants {φ : ℝ → ℝ} {A : Set ℝ} {s : Bool}
    (hφ : bif s then StrictMonoOn φ A else StrictAntiOn φ A) (hp : φ p.1 = p.2) (hpA : p.1 ∈ A)
    {u : ℝ} (hu : u ∈ A) :
    (u, φ u) = p ∨ ∃ k ∈ slopeQuadrants s, (u, φ u) ∈ openQuadrantAt p k := by
  rcases lt_trichotomy u p.1 with h | h | h
  · refine .inr ⟨(false, !s), by cases s <;> simp [slopeQuadrants], ?_⟩
    cases s <;> simp only [openQuadrantAt, cond_true, cond_false, Bool.not_true, Bool.not_false,
      mem_ofPred] at hφ ⊢ <;> exact ⟨h, hp ▸ hφ hu hpA h⟩
  · exact .inl (by rw [h, hp])
  · refine .inr ⟨(true, s), by cases s <;> simp [slopeQuadrants], ?_⟩
    cases s <;> simp only [openQuadrantAt, cond_true, cond_false, mem_ofPred] at hφ ⊢ <;>
      exact ⟨h, hp ▸ hφ hpA hu h⟩

end Canon
