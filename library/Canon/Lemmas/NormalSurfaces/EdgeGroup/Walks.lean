/-
Edge walks in the edge group of a complex.
-/
import Canon.Lemmas.NormalSurfaces.EdgeGroup.Basic

/-!
# Walks along edges

A walk is a start and the list of the following vertices; its value is the product of the
generators of its edges. The transport of every path in a set of faces is the value of a walk
along edges of these faces.

## Main definitions and results

* `NormalSurfaces.EdgeGroup.walkVal`: the value.
* `NormalSurfaces.EdgeGroup.exists_walk`: paths are walks.
-/

open Set Topology unitInterval

namespace NormalSurfaces.EdgeGroup

open AbstractSimplicialComplex

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

variable (K) in
/-- The value of a walk from a vertex through the listed ones. -/
def walkVal : ι → List ι → Presentation K
  | _, [] => 1
  | a, b :: l => PresentedGroup.of (a, b) * walkVal b l

/-- The value of a walk followed by another is the product. -/
theorem walkVal_append : ∀ (a : ι) (l m : List ι),
    walkVal K a (l ++ m) = walkVal K a l * walkVal K ((a :: l).getLast (List.cons_ne_nil _ _)) m
  | a, [], m => by simp [walkVal]
  | a, b :: l, m => by
    simp only [List.cons_append, walkVal, List.getLast_cons_cons, walkVal_append b l m, mul_assoc]

/-- Two vertices lie in a common face of the given set. -/
def InFace (𝓕 : Set (Finset ι)) (i j : ι) : Prop := ∃ s ∈ 𝓕, i ∈ s ∧ j ∈ s

variable [Fintype ι] {𝓕 : Set (Finset ι)}

/-- **Paths are walks**: a path in a set of faces has the transport of a walk in these faces
between the vertices of its ends. -/
theorem exists_walk (h𝓕 : 𝓕 ⊆ K.faces) {x y : K.stdRealization} (γ : Path x y)
    (hγ : ∀ t, ∃ s ∈ 𝓕, (γ t : ι → ℝ) ∈ closedFace s) :
    ∃ l : List ι, (starVertex K x :: l).IsChain (InFace 𝓕) ∧
      (starVertex K x :: l).getLast (List.cons_ne_nil _ _) = starVertex K y ∧
      (edgeTransport K).toFun γ = walkVal K (starVertex K x) l := by
  classical
  set τ := edgeTransport K
  obtain ⟨t, ht0, htmono, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun j => γ ⁻¹' K.openStarB j) (fun j => (K.isOpen_openStar j).preimage γ.continuous)
    fun u _ => mem_iUnion.2 ⟨_, mem_openStar_starVertex K (γ u)⟩
  have key : ∀ m, ∃ l : List ι, (starVertex K (γ 0) :: l).IsChain (InFace 𝓕) ∧
      (starVertex K (γ 0) :: l).getLast (List.cons_ne_nil _ _) = starVertex K (γ (t m)) ∧
      τ.toFun (γ.subpath 0 (t m)) = walkVal K (starVertex K (γ 0)) l := by
    intro m
    induction m with
    | zero =>
      refine ⟨[], List.isChain_singleton _, ?_, ?_⟩
      · rw [ht0]; rfl
      · rw [ht0, Path.subpath_self, τ.map_refl]; rfl
    | succ m ih =>
      obtain ⟨l, hl, hlast, hval⟩ := ih
      obtain ⟨j, hj⟩ := ht m
      set a := γ (t m)
      set b := γ (t (m + 1))
      have hle := htmono (Nat.le_succ m)
      have ha : a ∈ K.openStarB j := hj (left_mem_Icc.2 hle)
      have hb : b ∈ K.openStarB j := hj (right_mem_Icc.2 hle)
      have hface : ∀ u, γ u ∈ K.openStarB j → ∃ s ∈ 𝓕, (γ u : ι → ℝ) ∈ closedFace s ∧
          starVertex K (γ u) ∈ s ∧ j ∈ s := fun u hu => by
        obtain ⟨s, hs, hus⟩ := hγ u
        exact ⟨s, hs, hus, mem_of_mem_closedFace_of_ne_zero hus
          (ne_of_gt (mem_openStar_starVertex K _)), mem_of_mem_closedFace_of_ne_zero hus
          (ne_of_gt hu)⟩
      obtain ⟨sa, hsa, hasa, hva, hja⟩ := hface _ ha
      obtain ⟨sb, hsb, hbsb, hvb, hjb⟩ := hface _ hb
      have hline : ∀ (z : K.stdRealization) (hz : z ∈ K.openStarB j) (s : Finset ι), s ∈ 𝓕 →
          (z : ι → ℝ) ∈ closedFace s → j ∈ s →
          τ.toFun (K.linePath z (K.vertex j) (K.lineMap_vertex_mem_realization hz)) =
            PresentedGroup.of (starVertex K z, j) := by
        intro z hz s hs hzs hjs
        rw [edgeTransport_of_mem_closedFace K (h𝓕 hs) _ fun u => ?_, edgeCocycle,
          starVertex_vertex]
        rw [K.linePath_apply]
        exact convex_closedFace s hzs (by rw [coe_vertex]; exact single_mem_closedFace hjs)
          (sub_nonneg.mpr u.2.2) u.2.1 (sub_add_cancel _ _)
      have hpiece : τ.toFun (γ.subpath (t m) (t (m + 1))) =
          PresentedGroup.of (starVertex K a, j) * PresentedGroup.of (j, starVertex K b) := by
        have h := K.map_mul_linePath_vertex τ (γ.subpath (t m) (t (m + 1))) (i := j) (fun u => ?_)
          (K.lineMap_vertex_mem_realization ha) (K.lineMap_vertex_mem_realization hb)
        · rw [hline a ha sa hsa hasa hja, hline b hb sb hsb hbsb hjb] at h
          refine mul_right_cancel (h.trans ?_)
          rw [mul_assoc, of_mul_of (h𝓕 hsb) hjb hvb hjb, of_self, mul_one]
        · obtain ⟨r, hr, hru⟩ : γ.subpath (t m) (t (m + 1)) u ∈ γ '' Icc (t m) (t (m + 1)) := by
            rw [← Path.range_subpath_of_le γ _ _ hle]
            exact ⟨u, rfl⟩
          rw [← hru]
          exact hj hr
      refine ⟨l ++ [j, starVertex K b], ?_, by simp [b], ?_⟩
      · rw [← List.cons_append]
        refine List.IsChain.append hl (List.isChain_pair.2 ⟨sb, hsb, hjb, hvb⟩) ?_
        intro p hp q hq
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff, hlast] at hp
        simp only [List.head?_cons, Option.mem_some_iff] at hq
        exact hp ▸ hq ▸ ⟨sa, hsa, hva, hja⟩
      · rw [← τ.map_subpath_mul γ 0 (t m) (t (m + 1)), hval, hpiece, walkVal_append, hlast]
        simp [walkVal]
  obtain ⟨l, hl, hlast, hval⟩ := key n
  rw [hn n le_rfl, γ.target] at hlast
  rw [hn n le_rfl, Path.subpath_zero_one, τ.map_cast] at hval
  rw [γ.source] at hl hlast hval
  exact ⟨l, hl, hlast, hval⟩

end NormalSurfaces.EdgeGroup
