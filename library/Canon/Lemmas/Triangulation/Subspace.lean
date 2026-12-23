/-
Triangulations of subspaces that are unions of simplices.
-/
import Canon.Lemmas.Triangulation.RealizationSupport

/-!
# The triangulation of a subspace

A subspace of a triangulated space that is a union of simplices is triangulated by them.

## Main results

* `TriangulationB.exists_triangulation_of_isEmbedding`
-/

open Set

namespace TriangulationB

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (T : TriangulationB X)

/-- Simplices grow with the set of vertices. -/
theorem simplex_mono {s t : Finset (Fin T.numVertices)} (h : s ⊆ t) : T.simplex s ⊆ T.simplex t :=
  image_mono fun _ hx => AbstractSimplicialComplex.closedFace_mono h hx

/-- **A subspace that is a union of simplices is triangulated by them.**  The subspace is given by
an embedding `j`.  Its triangulation has the simplices of `T` in the image of `j`, with their
vertices in the same order, and each of their points stays where it is. -/
theorem exists_triangulation_of_isEmbedding {j : Y → X} (hj : Topology.IsEmbedding j)
    (h : ∀ y, ∃ s ∈ T.faces, j y ∈ T.simplex s ∧ T.simplex s ⊆ range j) :
    ∃ (Q : TriangulationB Y) (ι : Fin Q.numVertices ↪o Fin T.numVertices),
      (∀ s, s ∈ Q.faces ↔
        s.map ι.toEmbedding ∈ T.faces ∧ T.simplex (s.map ι.toEmbedding) ⊆ range j) ∧
      ∀ x : Q.complex.stdRealization, ∃ hx : Function.extend ι x.1 0 ∈ T.complex.stdRealization,
        T.toHomeomorph ⟨_, hx⟩ = j (Q.toHomeomorph x) := by
  classical
  let A : Finset (Fin T.numVertices) := Finset.univ.filter fun i => T.simplex {i} ⊆ range j
  let ι : Fin A.card ↪o Fin T.numVertices := A.orderEmbOfFin rfl
  let K : AbstractSimplicialComplex (Fin A.card) :=
    { faces := {s | s.map ι.toEmbedding ∈ T.faces ∧ T.simplex (s.map ι.toEmbedding) ⊆ range j}
      isRelLowerSet_faces := fun s hs => ⟨Finset.map_nonempty.1 (T.nonempty_of_mem _ hs.1),
        fun t hts ht => ⟨T.down_closed _ hs.1 _ (Finset.map_subset_map.2 hts) (ht.map),
          (T.simplex_mono (Finset.map_subset_map.2 hts)).trans hs.2⟩⟩
      singleton_mem := fun v => by
        rw [Set.mem_ofPred_eq, Finset.map_singleton]
        exact ⟨T.singleton_mem _, (Finset.mem_filter.1 (A.orderEmbOfFin_mem rfl v)).2⟩ }
  have hmem (x : K.stdRealization) : ∃ z : T.complex.stdRealization,
      (z : Fin T.numVertices → ℝ) = Function.extend ι x.1 0 :=
    HQFT.StateSum.exists_extend_mem_stdRealization (T := .ofHomeomorph K (.refl _)) ι.injective
      (fun s hs => Finset.map_eq_image ι.toEmbedding s ▸ hs.1) x
  choose Φ hΦ using hmem
  have hΦι (x : K.stdRealization) (v) : (Φ x).1 (ι v) = x.1 v := by
    rw [hΦ, ι.injective.extend_apply]
  have hcont : Continuous Φ := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) fun x => (Φ x).2
    by_cases hi : i ∈ range ι
    · obtain ⟨v, rfl⟩ := hi
      exact ((continuous_apply v).comp continuous_subtype_val).congr fun x => (hΦι x v).symm
    · exact continuous_const.congr fun x => by
        rw [hΦ, Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => hi ⟨v, hv⟩]
  have hinj : Function.Injective Φ := fun x y hxy => Subtype.ext (funext fun v => by
    rw [← hΦι, hxy, hΦι])
  have hsupp (x : K.stdRealization) {i} (hi : (Φ x).1 i ≠ 0) : ∃ v, ι v = i := by
    by_contra h
    exact hi (by rw [hΦ, Function.extend_apply' _ _ _ h]; rfl)
  have hΦj (x : K.stdRealization) : ∃ y, j y = T.toHomeomorph (Φ x) := by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 x.2
    refine hs.2 (mem_image_of_mem _ ⟨T.complex.realization_subset_stdSimplex (Φ x).2,
      fun i hi => by_contra fun h0 => ?_⟩)
    obtain ⟨v, rfl⟩ := hsupp x h0
    rw [hΦι] at h0
    exact hi (Finset.mem_map_of_mem _
      (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hxs h0))
  choose e he using hΦj
  have hec : Continuous e := hj.continuous_iff.2
    ((T.toHomeomorph.continuous.comp hcont).congr fun x => (he x).symm)
  have hei : Function.Injective e := fun x y hxy =>
    hinj (T.toHomeomorph.injective ((he x).symm.trans ((congrArg j hxy).trans (he y))))
  have hes : Function.Surjective e := by
    intro y
    obtain ⟨s, hs, ⟨z, hz, hzy⟩, hsj⟩ := h y
    have hsA {i} (hi : i ∈ s) : ∃ v, ι v = i := by
      have : i ∈ (A : Set (Fin T.numVertices)) := Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_univ _, (T.simplex_mono (Finset.singleton_subset_iff.2 hi)).trans hsj⟩)
      rwa [← A.range_orderEmbOfFin rfl] at this
    have hst : (Finset.univ.filter fun v => ι v ∈ s).map ι.toEmbedding = s := by
      ext i
      simp only [Finset.mem_map, Finset.mem_filter_univ, RelEmbedding.coe_toEmbedding]
      exact ⟨fun ⟨v, hv, h⟩ => h ▸ hv, fun hi =>
        (hsA hi).elim fun v hv => ⟨v, hv.symm ▸ hi, hv⟩⟩
    have hz0 {i} (hi : ∀ v, ι v ≠ i) : z.1 i = 0 := hz.2 i fun h => (hsA h).elim hi
    have hxK : z.1 ∘ ι ∈ K.stdRealization := by
      refine mem_iUnion₂.2 ⟨Finset.univ.filter fun v => ι v ∈ s, ?_, ⟨fun v => hz.1.1 _, ?_⟩,
        fun v hv => hz.2 _ fun h => hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
      · rw [← hst] at hs hsj
        exact ⟨hs, hsj⟩
      · rw [← hz.1.2]
        exact Finset.sum_of_injOn ι ι.injective.injOn (fun _ _ => Finset.mem_univ _)
          (fun i _ hi => hz0 fun v hv => hi ⟨v, Finset.mem_coe.2 (Finset.mem_univ _), hv⟩)
          fun _ _ => rfl
    refine ⟨⟨_, hxK⟩, hj.injective ?_⟩
    rw [he, ← hzy]
    refine congrArg _ (Subtype.ext (funext fun i => ?_))
    by_cases hi : ∃ v, ι v = i
    · obtain ⟨v, rfl⟩ := hi
      rw [hΦι]
      rfl
    · rw [hΦ, Function.extend_apply' _ _ _ hi, hz0 fun v hv => hi ⟨v, hv⟩]
      rfl
  have := T.toHomeomorph.t2Space
  have := hj.t2Space
  refine ⟨.ofHomeomorph K (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective e ⟨hei, hes⟩) hec), ι, fun s => Iff.rfl, fun x => ?_⟩
  exact ⟨hΦ x ▸ (Φ x).2, (congrArg T.toHomeomorph (Subtype.ext (hΦ x).symm)).trans (he x).symm⟩

end TriangulationB
