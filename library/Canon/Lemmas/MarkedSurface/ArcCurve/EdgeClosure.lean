/-
The closed edges of a triangulated complement of finitely many points.
-/
import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.Surface.IdealRealization.VertexLimit
import Canon.Lemmas.Surface.IdealTriangulationBoundary

/-!
# The closures of the edges of a triangulated surface

Let the complement of a finite set `P` of points of a compact Hausdorff space `K` have an ideal
triangulation. The closure of an edge is the image of a path between two points of `P` which is
injective apart from possibly coinciding ends and runs in the edge in between. If `K` is a
surface, the interior edges avoid its boundary, so their closures are simple curves between
marked points.

## Main results

* `Surface.IdealTriangulation.exists_path_closure_edgeArc`: the path along a closed edge.
* `Surface.IdealTriangulation.notMem_boundary_of_mem_edgeSet`: interior edges avoid the boundary.
-/

open Filter Topology Set unitInterval
open scoped Manifold

namespace Surface.IdealTriangulation

variable {K : Type*} [TopologicalSpace K] {P : Set K} {F ι : Type*}
  (T : IdealTriangulation {x : K // x ∉ P} F ι)

/-- An open arc off a set `P` which has limits in `P` at its two ends closes up to a path that is
injective apart from possibly coinciding ends. -/
theorem exists_path_extending [T2Space K] [CompactSpace K] {u : Ioo (0 : ℝ) 1 → K}
    (hu : Continuous u) (hinj : Function.Injective u) (huP : ∀ t, u t ∉ P) {a b : K} (ha : a ∈ P)
    (hb : b ∈ P) (h0 : Tendsto u (comap Subtype.val (𝓝 0)) (𝓝 a))
    (h1 : Tendsto u (comap Subtype.val (𝓝 1)) (𝓝 b)) :
    ∃ γ : I → K, Continuous γ ∧ range γ = closure (range u) ∧ γ 0 = a ∧ γ 1 = b ∧
      (∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
      ∀ (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1), γ t = u ⟨t, unitInterval.pos_iff_ne_zero.mpr h0,
        unitInterval.lt_one_iff_ne_one.mpr h1⟩ := by
  classical
  set g : ℝ → K := fun t => if h : t ∈ Ioo (0 : ℝ) 1 then u ⟨t, h⟩ else a
  have hgu : ∀ t : Ioo (0 : ℝ) 1, g t = u t := fun t => dif_pos t.2
  have hgc : ContinuousOn g (Ioo 0 1) :=
    continuousOn_iff_continuous_domRestrict.mpr (hu.congr fun t => (hgu t).symm)
  have hga : Tendsto g (𝓝[>] 0) (𝓝 a) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one, nhdsWithin,
      ← Subtype.range_coe (s := Ioo (0 : ℝ) 1), ← map_comap, tendsto_map'_iff]
    exact h0.congr fun t => (hgu t).symm
  have hgb : Tendsto g (𝓝[<] 1) (𝓝 b) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one, nhdsWithin,
      ← Subtype.range_coe (s := Ioo (0 : ℝ) 1), ← map_comap, tendsto_map'_iff]
    exact h1.congr fun t => (hgu t).symm
  set γ : I → K := fun t => extendFrom (Ioo (0 : ℝ) 1) g t
  have hγc : Continuous γ := (continuousOn_Icc_extendFrom_Ioo hgc hga hgb).domRestrict
  have hγ0 : γ 0 = a := eq_lim_at_left_extendFrom_Ioo zero_lt_one hga
  have hγ1 : γ 1 = b := eq_lim_at_right_extendFrom_Ioo zero_lt_one hgb
  have hγu : ∀ (t : I) (n0 : t ≠ 0) (n1 : t ≠ 1), γ t =
      u ⟨t, unitInterval.pos_iff_ne_zero.mpr n0, unitInterval.lt_one_iff_ne_one.mpr n1⟩ := by
    intro t n0 n1
    rw [← hgu]
    refine extendFrom_eq (subset_closure ?_) (hgc.continuousWithinAt ?_) <;>
      exact ⟨unitInterval.pos_iff_ne_zero.mpr n0, unitInterval.lt_one_iff_ne_one.mpr n1⟩
  have hend : ∀ t : I, γ t ∈ P ↔ t = 0 ∨ t = 1 := by
    intro t
    refine ⟨fun ht => ?_, ?_⟩
    · by_contra hne
      push Not at hne
      rw [hγu t hne.1 hne.2] at ht
      exact huP _ ht
    · rintro (rfl | rfl)
      · rwa [hγ0]
      · rwa [hγ1]
  refine ⟨γ, hγc, ?_, hγ0, hγ1, fun s t hst => ?_, hγu⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      by_cases n0 : t = 0
      · subst n0
        rw [hγ0]
        have := FareySet.neBot_comap_zero
        exact mem_closure_of_tendsto h0 (Eventually.of_forall fun x => mem_range_self x)
      by_cases n1 : t = 1
      · subst n1
        rw [hγ1]
        have := FareySet.neBot_comap_one
        exact mem_closure_of_tendsto h1 (Eventually.of_forall fun x => mem_range_self x)
      rw [hγu t n0 n1]
      exact subset_closure (mem_range_self _)
    · refine closure_minimal ?_ (isCompact_range hγc).isClosed
      rintro _ ⟨t, rfl⟩
      exact ⟨⟨t, t.2.1.le, t.2.2.le⟩, hγu _ (fun h => t.2.1.ne' (congrArg Subtype.val h))
        fun h => t.2.2.ne (congrArg Subtype.val h)⟩
  · by_cases hs : s = 0 ∨ s = 1
    · have ht : t = 0 ∨ t = 1 := (hend t).mp (hst ▸ (hend s).mpr hs)
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
    · have ht : ¬ (t = 0 ∨ t = 1) := fun ht => hs ((hend s).mp (hst.symm ▸ (hend t).mpr ht))
      push Not at hs ht
      rw [hγu s hs.1 hs.2, hγu t ht.1 ht.2] at hst
      exact Or.inl (Subtype.ext (congrArg Subtype.val (hinj hst) :))

/-- **The path along a closed edge.** The closure of an edge is the image of a path from the
limit of a side at its first vertex to that at its second, whose ends lie in `P`, which takes no
value twice except possibly at the two ends, and whose other values run along the side. -/
theorem exists_path_closure_edgeArc [T2Space K] [CompactSpace K] (hP : P.Finite) (f : F)
    (k : Fin 3) :
    ∃ γ : I → K, Continuous γ ∧ range γ = closure (Subtype.val '' T.edgeSet (T.side f k)) ∧
      γ 0 ∈ P ∧ γ 1 ∈ P ∧
      (∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
      ∀ (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1), γ t =
        (FareySet.edgeArc T f k ⟨t, unitInterval.pos_iff_ne_zero.mpr h0,
          unitInterval.lt_one_iff_ne_one.mpr h1⟩).1 := by
  have hj : IsOpenEmbedding fun z => (T.toHomeomorph z).1 :=
    hP.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp T.toHomeomorph.isOpenEmbedding
  have hr : (range fun z => (T.toHomeomorph z).1) = Pᶜ :=
    (T.toHomeomorph.surjective.range_comp Subtype.val).trans Subtype.range_coe_subtype
  obtain ⟨a, ha, hlim⟩ := IdealRealization.exists_tendsto_mk_of_isOpenEmbedding hP hj hr f k
  obtain ⟨b, hb, hlim'⟩ := IdealRealization.exists_tendsto_mk_of_isOpenEmbedding hP hj hr f (k + 1)
  have hu := FareySet.isClosedEmbedding_edgeArc T f k
  obtain ⟨γ, hγ, hrange, hγ0, hγ1, hγi, hγu⟩ :=
    exists_path_extending (P := P) (u := fun t => (FareySet.edgeArc T f k t).1)
      (continuous_subtype_val.comp hu.continuous) (Subtype.val_injective.comp hu.injective)
      (fun t => (FareySet.edgeArc T f k t).2) ha hb
      (hlim.comp (FareySet.tendsto_sideArc_zero k)) (hlim'.comp (FareySet.tendsto_sideArc_one k))
  refine ⟨γ, hγ, ?_, hγ0 ▸ ha, hγ1 ▸ hb, hγi, hγu⟩
  rw [hrange, ← FareySet.range_edgeArc, ← range_comp]
  rfl

/-- The points of an edge of the complement of a finite set of points of a surface lie on the
boundary exactly when it is a boundary edge. -/
theorem notMem_boundary_of_mem_edgeSet [T1Space K] [ChartedSpace (EuclideanHalfSpace 2) K]
    (hP : P.Finite) {e : ι} (he : ¬ T.IsBoundaryEdge e) {x : {x : K // x ∉ P}}
    (hx : x ∈ T.edgeSet e) : (x : K) ∉ (𝓡∂ 2).boundary K := by
  intro hb
  let U : TopologicalSpace.Opens K := ⟨Pᶜ, hP.isClosed.isOpen_compl⟩
  obtain ⟨e', he', hx'⟩ := (coe_mem_boundary_iff (U := U) T x).1 hb
  by_cases hee : e = e'
  · exact he (hee ▸ he')
  · exact Set.disjoint_left.1 (edgeSet_disjoint T hee) hx hx'

end Surface.IdealTriangulation
