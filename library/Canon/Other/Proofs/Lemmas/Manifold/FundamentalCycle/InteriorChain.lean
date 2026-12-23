import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.InteriorClasses
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ManifoldTop

/-!
# Local classes on a compact set of interior points

On a manifold with boundary a compact set of interior points is exact from the dimension on, and
one chain has all the local orientation classes there.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology

namespace Canon

variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M]

/-- A chart at an interior point, restricted to interior points, with values in Euclidean
space. -/
def interiorEuclideanChart (I : ModelWithCorners ℝ E H) (hE : finrank ℝ E = m + 1) (x : M) :
    OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1))) :=
  let φ := extChartAt I x
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  let e : OpenPartialHomeomorph M E :=
    { toFun := φ
      invFun := φ.symm
      source := φ.source ∩ φ ⁻¹' interior φ.target
      target := interior φ.target
      map_source' := fun _ h ↦ h.2
      map_target' := fun _ h ↦ ⟨φ.map_target (interior_subset h), by
        rwa [mem_preimage, φ.right_inv (interior_subset h)]⟩
      left_inv' := fun _ h ↦ φ.left_inv h.1
      right_inv' := fun _ h ↦ φ.right_inv (interior_subset h)
      open_source := (continuousOn_extChartAt x).isOpen_inter_preimage
        (isOpen_extChartAt_source x) isOpen_interior
      open_target := isOpen_interior
      continuousOn_toFun := (continuousOn_extChartAt x).mono inter_subset_left
      continuousOn_invFun := (continuousOn_extChartAt_symm x).mono interior_subset }
  e.transHomeomorph L.toHomeomorph

omit [T2Space M] in
theorem mem_interiorEuclideanChart_source (hE : finrank ℝ E = m + 1) {x : M}
    (hx : I.IsInteriorPoint x) : x ∈ (interiorEuclideanChart I hE x).source :=
  ⟨mem_extChartAt_source x, ModelWithCorners.isInteriorPoint_iff.1 hx⟩

/-- A compact set of interior points is exact from the dimension on. -/
theorem isTopExact_of_forall_isInteriorPoint (hE : finrank ℝ E = m + 1) {A : Set M}
    (hA : IsCompact A) (hi : ∀ x ∈ A, I.IsInteriorPoint x) : IsTopExact (m + 1) A := by
  have hx : ∀ x ∈ A, ∃ K ∈ 𝓝 x, IsCompact K ∧
      K ⊆ (interiorEuclideanChart I hE x).source := fun x hx ↦ by
    have : LocallyCompactSpace H := I.locallyCompactSpace
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds
      ((interiorEuclideanChart I hE x).open_source.mem_nhds
        (mem_interiorEuclideanChart_source hE (hi x hx)))
    exact ⟨K, hK, hKc, hKs⟩
  choose! K hK hKc hKs using hx
  obtain ⟨t, hts, ht⟩ := hA.elim_nhds_subcover K hK
  have hE' : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := finrank_euclideanSpace_fin
  have hex := isTopExact_biUnion (n := m + 1)
    (𝒦 := {A : Set M | IsCompact A ∧
      ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1))), A ⊆ φ.source})
    (fun A hA ↦ hA.1.isClosed)
    (fun A hA B hB ↦ ⟨hA.1.inter hB.1, hA.2.imp fun φ h ↦ inter_subset_left.trans h⟩)
    (fun A ⟨hA, φ, hAφ⟩ ↦ by
      have := isTopExact_of_subset_source (by rw [hE']; omega) φ hA hAφ
      rwa [hE'] at this)
    (t.toList.map fun x ↦ K x ∩ A) (by
      simp only [List.mem_map, Finset.mem_toList]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(hKc x (hts x hx)).inter_right hA.isClosed, _,
        inter_subset_left.trans (hKs x (hts x hx))⟩)
  convert hex using 1
  ext y
  simp only [List.mem_map, Finset.mem_toList, mem_iUnion]
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy)
    exact ⟨_, ⟨x, hx, rfl⟩, hxy, hy⟩
  · rintro ⟨_, ⟨x, -, rfl⟩, hy⟩
    exact hy.2

variable [IsManifold I 1 M]

/-- On a compact set of interior points one chain has all the local classes. -/
theorem exists_isCycleAway_hasLocalClasses (o : ManifoldOrientation I M)
    (hE : finrank ℝ E = m + 1) {A : Set M} (hA : IsCompact A)
    (hi : ∀ x ∈ A, I.IsInteriorPoint x) :
    ∃ c : singularChains M (m + 1), IsCycleAway A c ∧ ∀ x ∈ A, HasLocalOrientationClass o x c := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hx : ∀ x ∈ A, ∃ K ∈ 𝓝 x, IsCompact K ∧ ∃ c : singularChains M (m + 1),
      IsCycleAway K c ∧ ∀ y ∈ K, HasLocalOrientationClass o y c := fun x hx ↦ by
    obtain ⟨N, hN, c, hc, hcl⟩ := exists_nhds_hasLocalOrientationClass o hE (hi x hx)
    obtain ⟨K, hK, hKN, hKc⟩ := local_compact_nhds hN
    exact ⟨K, hK, hKc, c, hc.mono hKN, fun y hy ↦ hcl y (hKN hy)⟩
  choose! K hK hKc c hc hcl using hx
  obtain ⟨t, hts, ht⟩ := hA.elim_nhds_subcover K hK
  suffices ∀ l : List M, (∀ x ∈ l, x ∈ A) → ∃ c : singularChains M (m + 1),
      IsCycleAway (⋃ x ∈ l, K x ∩ A) c ∧
        ∀ y ∈ ⋃ x ∈ l, K x ∩ A, HasLocalOrientationClass o y c by
    obtain ⟨a, ha, hal⟩ := this t.toList fun x hx ↦ hts x (Finset.mem_toList.1 hx)
    have hsub : A ⊆ ⋃ x ∈ t.toList, K x ∩ A := fun y hy ↦ by
      obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion₂.2 ⟨x, Finset.mem_toList.2 hx, hxy, hy⟩
    exact ⟨a, ha.mono hsub, fun y hy ↦ hal y (hsub hy)⟩
  intro l
  induction l with
  | nil => exact fun _ ↦ ⟨0, by simp [IsCycleAway], by simp⟩
  | cons x l ih =>
    intro hl
    obtain ⟨hx, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨b, hb, hbl⟩ := ih hl
    have hP : IsClosed (⋃ y ∈ l, K y ∩ A) :=
      (List.finite_toSet l).isClosed_biUnion fun y hy ↦ ((hKc y (hl y hy)).inter hA).isClosed
    have hAP : ∀ y ∈ (K x ∩ A) ∩ ⋃ z ∈ l, K z ∩ A, y ∈ A := fun y hy ↦ hy.1.2
    obtain ⟨u, hu, hua, hub⟩ := exists_glue_of_isTopExact (t := 0)
      ((hKc x hx).inter hA).isClosed hP
      (isTopExact_of_forall_isInteriorPoint hE (((hKc x hx).inter hA).inter_right hP)
        fun y hy ↦ hi y (hAP y hy))
      (a := c x) (b := b)
      (by rw [sub_zero]; exact isCycleAway_succ.1 ((hc x hx).mono inter_subset_left))
      (by rw [sub_zero]; exact isCycleAway_succ.1 hb)
      fun y hy ↦ (hcl x hx y hy.1.1).isNullAway_sub (hi y (hAP y hy)) (hbl y hy.2)
    have e : (⋃ y ∈ x :: l, K y ∩ A) = K x ∩ A ∪ ⋃ y ∈ l, K y ∩ A := by
      simp [iUnion_or, iUnion_union_distrib]
    rw [e]
    refine ⟨u, by rwa [isCycleAway_succ, ← sub_zero (singularBoundary _ _ u)], ?_⟩
    rintro y (hy | hy)
    · exact (hcl x hx y hy.1).congr (hua y hy)
    · exact (hbl y hy).congr (hub y hy)

end Canon

end
