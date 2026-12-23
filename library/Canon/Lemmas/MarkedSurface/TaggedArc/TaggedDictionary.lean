/-
Tagged arcs as tagged orbits of pairs of cusps.
-/
import Canon.MarkedSurface.TaggedArc.Associated
import Canon.Lemmas.MarkedSurface.TaggedArc.LoopDictionary

/-!
# Tagged arcs as tagged orbits

With arcs read as orbits of pairs of cusps and marked points as orbits of cusps, the tagged arcs
are the tagged arcs of the arc system of the Farey set, and compatibility, tagged triangulations
and associated ideal triangulations correspond.

## Main definitions and results

* `MarkedSurface.taggedOrbit`: the tagged orbit of a tagged arc; `taggedOrbit_bijective`,
  `compatible_taggedOrbit_iff`, `isTaggedTriangulation_taggedOrbit_iff`.
* `MarkedSurface.isAssociatedIdealTriangulation_iff`.
-/

open Filter Topology Set
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) 1 S]
  {M : Finset S} {G C E ι : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [FareySet.IsFareyAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}}
  {cusp : C → Filter E} (T : FareySet.IdealTriangulation G p cusp ι) (hι : T.HasEnoughEdges)

omit [FareySet.IsFareyAction G C] [IsManifold (𝓡∂ 2) 1 S] in
/-- An end point of an arc lies under an end point of its orbit, and conversely. -/
theorem markedPoint_mem_ends_iff (a : Arc (𝓡∂ 2) M) (q : FareySet.CuspOrbit C G) :
    markedPoint T q ∈ a.ends ↔ q ∈ (arcOrbit T a).ends := by
  rw [ends_eq_image_markedPoint T, (markedPoint_injective T).mem_set_image]

/-- The tagged orbit of a tagged arc. -/
noncomputable def taggedOrbit (α : TaggedArc (𝓡∂ 2) M) : (T.arcSystem hι).Tagged where
  arc := arcOrbit T α.arc
  notched := markedPoint T ⁻¹' α.notched
  notched_subset q hq := ⟨(markedPoint_mem_ends_iff T α.arc q).1 (α.notched_subset hq).1,
    (isPuncture_markedPoint_iff T q).1 (α.notched_subset hq).2⟩
  not_isEnclosing := fun ⟨o, q, h⟩ =>
    α.not_monogon ((cutsOutOncePuncturedMonogon_iff T).2 ⟨o, q, h⟩)

/-- The tagged arcs are the tagged orbits. -/
theorem taggedOrbit_bijective : Function.Bijective (taggedOrbit T hι) := by
  refine ⟨fun α β h => TaggedArc.ext
    (arcOrbit_injective T (congrArg ArcSystem.Tagged.arc h)) (Set.ext fun m => ?_), fun x => ?_⟩
  · have key : ∀ γ : TaggedArc (𝓡∂ 2) M, m ∈ γ.notched → ∃ q, markedPoint T q = m := fun γ hm =>
      exists_markedPoint_eq T (γ.notched_subset hm).2.1
    constructor <;> intro hm <;> obtain ⟨q, rfl⟩ := key _ hm
    · exact (Set.ext_iff.1 (congrArg ArcSystem.Tagged.notched h) q).1 hm
    · exact (Set.ext_iff.1 (congrArg ArcSystem.Tagged.notched h) q).2 hm
  · obtain ⟨a, ha⟩ := arcOrbit_surjective T x.arc
    refine ⟨⟨a, markedPoint T '' x.notched, ?_, fun hm => x.not_isEnclosing ?_⟩,
      ArcSystem.Tagged.ext ha (preimage_image_eq _ (markedPoint_injective T))⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨(markedPoint_mem_ends_iff T a q).2 (ha ▸ (x.notched_subset hq).1),
        (isPuncture_markedPoint_iff T q).2 (x.notched_subset hq).2⟩
    · obtain ⟨o, q, h⟩ := (cutsOutOncePuncturedMonogon_iff T).1 hm
      exact ⟨o, q, ha ▸ h⟩

/-- **Tagged arcs are compatible exactly when their tagged orbits are.** -/
theorem compatible_taggedOrbit_iff (α β : TaggedArc (𝓡∂ 2) M) :
    (taggedOrbit T hι α).Compatible (taggedOrbit T hι β) ↔ α.Compatible β := by
  refine and_congr (compatible_arcOrbit_iff T _ _)
    (and_congr (imp_congr (arcOrbit_injective T).ne_iff ?_)
      (imp_congr (arcOrbit_injective T).eq_iff ?_))
  · simp only [ends_eq_image_markedPoint T, forall_mem_image,
      (markedPoint_injective T).mem_set_image]
    rfl
  · simp only [ends_eq_image_markedPoint T, exists_mem_image]
    rfl

/-- Tagged triangulations are those of the tagged orbits. -/
theorem isTaggedTriangulation_taggedOrbit_iff (X : Set (TaggedArc (𝓡∂ 2) M)) :
    (T.arcSystem hι).IsTaggedTriangulation (taggedOrbit T hι '' X) ↔ IsTaggedTriangulation X := by
  have hb := taggedOrbit_bijective T hι
  refine and_congr ?_ ?_
  · rw [hb.1.injOn.pairwise_image]
    exact forall₅_congr fun α _ β _ _ => compatible_taggedOrbit_iff T hι α β
  · simp only [hb.2.forall, forall_mem_image, compatible_taggedOrbit_iff, hb.1.mem_set_image]

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- Ideal triangulations are those of the arc system. -/
theorem isTriangulation_arcOrbit_iff (X : Set (Arc (𝓡∂ 2) M)) :
    (T.arcSystem hι).IsTriangulation (arcOrbit T '' X) ↔ IsIdealTriangulation X :=
  (isIdealTriangulation_iff_image_arcOrbit T X).symm

/-- The paired notches correspond. -/
theorem paired_taggedOrbit {κ : Type*} (X : κ → TaggedArc (𝓡∂ 2) M) (i : κ) :
    (T.arcSystem hι).paired (fun j => taggedOrbit T hι (X j)) i =
      markedPoint T ⁻¹' pairedNotches X i := by
  ext q
  exact and_congr Iff.rfl (exists_congr fun j =>
    and_congr (markedPoint_mem_ends_iff T _ q).symm Iff.rfl)

/-- **Associated ideal triangulations are associated families of orbits.** -/
theorem isAssociatedIdealTriangulation_iff {κ : Type*} (X : κ → TaggedArc (𝓡∂ 2) M)
    (X₀ : κ → Arc (𝓡∂ 2) M) :
    IsAssociatedIdealTriangulation X X₀ ↔
      (T.arcSystem hι).IsAssociated (fun i => taggedOrbit T hι (X i))
        fun i => arcOrbit T (X₀ i) := by
  refine forall_congr' fun i => ?_
  have hsub : ∀ b ∈ pairedNotches X i, b ∈ range (markedPoint T) := fun b hb =>
    exists_markedPoint_eq T ((X i).notched_subset hb.1).2.1
  rw [paired_taggedOrbit, preimage_eq_empty_iff, disjoint_comm]
  refine and_congr (imp_congr ?_ (arcOrbit_injective T).eq_iff.symm) ⟨fun h q hq => ?_,
    fun h b hb => ?_⟩
  · exact ⟨fun h => h ▸ disjoint_empty _, fun h =>
      eq_empty_iff_forall_notMem.2 fun b hb => disjoint_right.1 h hb (hsub b hb)⟩
  · obtain ⟨q', hq', hl⟩ := (isEnclosingLoop_iff T).1 (h _ hq)
    exact markedPoint_injective T hq' ▸ hl
  · obtain ⟨q, rfl⟩ := hsub b hb
    exact (isEnclosingLoop_iff T).2 ⟨q, rfl, h q hb⟩

end MarkedSurface
