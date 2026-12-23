import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.InteriorClasses
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ManifoldTop

/-!
# Fundamental cycles of closed oriented manifolds

A closed oriented manifold of positive dimension has a fundamental cycle, and any two differ by a
boundary.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology

namespace Canon

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) 1 M]
  (o : ManifoldOrientation (𝓡 (m + 1)) M)

/-- A chain with the local classes at all points of `A`, with boundary away from `A`. -/
def HasLocalClassesOn (A : Set M) (c : singularChains M (m + 1)) : Prop :=
  IsCycleAway A c ∧ ∀ x ∈ A, HasLocalOrientationClass o x c

omit [T2Space M] in
theorem HasLocalClassesOn.mono {o : ManifoldOrientation (𝓡 (m + 1)) M} {A B : Set M}
    {c : singularChains M (m + 1)} (h : HasLocalClassesOn o B c) (hAB : A ⊆ B) :
    HasLocalClassesOn o A c :=
  ⟨h.1.mono hAB, fun x hx ↦ h.2 x (hAB hx)⟩

omit [T2Space M] in
theorem exists_hasLocalClassesOn_nhds (x : M) : ∃ W ∈ 𝓝 x, W ⊆ (chartAt
    (EuclideanSpace ℝ (Fin (m + 1))) x).source ∧ ∃ c, HasLocalClassesOn o W c := by
  obtain ⟨W, hW, c, hc, hcl⟩ := exists_nhds_hasLocalOrientationClass o finrank_euclideanSpace_fin
    (x := x) BoundarylessManifold.isInteriorPoint
  exact ⟨_, inter_mem hW ((chartAt _ x).open_source.mem_nhds (mem_chart_source _ x)),
    inter_subset_right, c, hc.mono inter_subset_left, fun y hy ↦ hcl y hy.1⟩

omit [T2Space M] in
/-- Chains with the local classes on two sets glue, when the intersection is exact. -/
theorem HasLocalClassesOn.exists_union {o : ManifoldOrientation (𝓡 (m + 1)) M} {A B : Set M}
    {a b : singularChains M (m + 1)} (ha : HasLocalClassesOn o A a) (hb : HasLocalClassesOn o B b)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : IsTopExact (m + 1) (A ∩ B)) :
    ∃ c, HasLocalClassesOn o (A ∪ B) c := by
  obtain ⟨c, hc, hca, hcb⟩ := exists_glue_of_isTopExact (t := 0) hA hB hAB
    (by rw [sub_zero]; exact isCycleAway_succ.1 ha.1)
    (by rw [sub_zero]; exact isCycleAway_succ.1 hb.1)
    fun x hx ↦ (ha.2 x hx.1).isNullAway_sub BoundarylessManifold.isInteriorPoint
      (hb.2 x hx.2)
  rw [sub_zero] at hc
  exact ⟨c, isCycleAway_succ.2 hc, fun x hx ↦ hx.elim (fun h ↦ (ha.2 x h).congr (hca x h))
    fun h ↦ (hb.2 x h).congr (hcb x h)⟩

/-- A closed oriented manifold of positive dimension has a fundamental cycle. -/
theorem exists_isFundamentalCycle [CompactSpace M] :
    ∃ c : singularChains M (m + 1), IsFundamentalCycle o c := by
  have hx : ∀ x : M, ∃ K ∈ 𝓝 x, IsCompact K ∧ K ⊆ (chartAt
      (EuclideanSpace ℝ (Fin (m + 1))) x).source ∧ ∃ c, HasLocalClassesOn o K c := fun x ↦ by
    obtain ⟨W, hW, hWs, c, hc⟩ := exists_hasLocalClassesOn_nhds o x
    obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds hW
    exact ⟨K, hK, hKc, hKW.trans hWs, c, hc.mono hKW⟩
  choose K hK hKc hKs hKl using hx
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K fun x _ ↦ hK x
  let 𝒦 : Set (Set M) := {A | IsCompact A ∧
    ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1))), A ⊆ φ.source}
  have hexact : ∀ A ∈ 𝒦, IsTopExact (m + 1) A := fun A ⟨hA, φ, hAφ⟩ ↦ by
    have := isTopExact_of_subset_source (by rw [finrank_euclideanSpace_fin]; omega) φ hA hAφ
    rwa [finrank_euclideanSpace_fin] at this
  have hmem : ∀ (x : M) (A : Set M), IsClosed A → K x ∩ A ∈ 𝒦 := fun x A hA ↦
    ⟨(hKc x).inter_right hA, _, inter_subset_left.trans (hKs x)⟩
  suffices ∀ l : List M, ∃ c, HasLocalClassesOn o (⋃ x ∈ l, K x) c by
    obtain ⟨c, hc, hloc⟩ := this t.toList
    have e : (⋃ x ∈ t.toList, K x) = univ := eq_univ_of_forall fun y ↦ by
      obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
      exact mem_iUnion₂.2 ⟨x, Finset.mem_toList.2 hx, hxy⟩
    rw [e] at hc hloc
    refine ⟨c, ?_, fun x _ ↦ ?_⟩
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, ← compl_univ]
      exact hc
    · obtain ⟨σ, s, hσ, b, hb⟩ := hloc x (mem_univ x)
      exact ⟨σ, s, b, hσ, hb⟩
  intro l
  induction l with
  | nil => exact ⟨0, by simp [IsCycleAway], by simp⟩
  | cons x l ih =>
    obtain ⟨a, ha⟩ := hKl x
    obtain ⟨b, hb⟩ := ih
    have hl : IsClosed (⋃ y ∈ l, K y) :=
      (List.finite_toSet l).isClosed_biUnion fun y _ ↦ (hKc y).isClosed
    have e : (⋃ y ∈ x :: l, K y) = K x ∪ ⋃ y ∈ l, K y := by
      simp [iUnion_or, iUnion_union_distrib]
    rw [e]
    exact ha.exists_union hb (hKc x).isClosed hl (hexact _ (hmem x _ hl))

/-- Two fundamental cycles of a closed oriented manifold differ by a boundary. -/
theorem IsFundamentalCycle.exists_eq_add_boundary [CompactSpace M]
    {o : ManifoldOrientation (𝓡 (m + 1)) M} {c c' : singularChains M (m + 1)}
    (h : IsFundamentalCycle o c) (h' : IsFundamentalCycle o c') :
    ∃ a, c' = c + singularBoundary M (m + 1) a := by
  have hx : ∀ {c : singularChains M (m + 1)}, IsFundamentalCycle o c → ∀ x,
      HasLocalOrientationClass o x c := fun hc x ↦ by
    obtain ⟨σ, s, b, hσ, hb⟩ := hc.2 x BoundarylessManifold.isInteriorPoint
    exact ⟨σ, s, hσ, b, hb⟩
  obtain ⟨a, ha⟩ := IsNullAway.exists_eq_boundary (z := c' - c)
    (isTopExact_univ (Nat.succ_ne_zero m) (m + 1) _ le_rfl (by
      rw [IsCycleAway, map_sub, h.isSingularCycle, h'.isSingularCycle, sub_zero]
      exact zero_mem _) fun _ x _ ↦ (hx h' x).isNullAway_sub
        BoundarylessManifold.isInteriorPoint (hx h x))
  exact ⟨a, by rw [ha, add_sub_cancel]⟩

end Canon

end
