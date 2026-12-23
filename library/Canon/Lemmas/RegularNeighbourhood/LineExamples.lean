/-
Unions of simplices of the real line.
-/
import Canon.Lemmas.RegularNeighbourhood.Derived
import Canon.Lemmas.RegularNeighbourhood.Line
import Mathlib.Analysis.Convex.Topology

/-!
# Unions of simplices of the line

* `ComparisonTheorems.RegularNeighbourhood.space_lineComplex_mem_nhdsSet`: a subdivided segment is a
  neighbourhood of the sets between its ends.
* `ComparisonTheorems.RegularNeighbourhood.exists_biUnion_eq_Icc`: if finitely many simplices of the line
  meet `{0, 1}` and two of them cover the segment between, then their union is a segment.
* `ComparisonTheorems.RegularNeighbourhood.exists_derived_biUnion_eq_Icc`: so it is for the simplices of a
  derived subdivision that meet `{0, 1}`, when `0` and `1` are the ends of an edge.
* `ComparisonTheorems.RegularNeighbourhood.biUnion_derived_eq_space`: the simplices of a derived
  subdivision that meet the whole complex cover it and nothing else.
-/

namespace ComparisonTheorems.RegularNeighbourhood

open Geometry Published2.DerivedSubdivision Set Topology

/-- A subdivided segment is a neighbourhood of the sets between its ends. -/
theorem space_lineComplex_mem_nhdsSet {V : Finset ℝ} {X : Set ℝ} {a b : ℝ} (ha : a ∈ V) (hb : b ∈ V)
    (hX : X ⊆ Ioo a b) : (lineComplex V).space ∈ 𝓝ˢ X := by
  refine Filter.mem_of_superset (isOpen_Ioo.mem_nhdsSet.2 hX) fun x hx => ?_
  rw [space_lineComplex ⟨a, ha⟩]
  exact ⟨(V.min'_le a ha).trans hx.1.le, hx.2.le.trans (V.le_max' b hb)⟩

/-- If finitely many simplices of the line meet `{0, 1}` and two of them cover the segment between,
then their union is a segment. -/
theorem exists_biUnion_eq_Icc {F : Set (Finset ℝ)} (hF : F.Finite) {m : ℝ} (h0 : 0 ≤ m)
    (h1 : m ≤ 1) (hm0 : {0, m} ∈ F) (hm1 : {m, 1} ∈ F)
    (h : ∀ s ∈ F, (convexHull ℝ (s : Set ℝ) ∩ {0, 1}).Nonempty) :
    ∃ a b, ⋃ s ∈ F, convexHull ℝ (s : Set ℝ) = Icc a b := by
  have hsub {s : Finset ℝ} (hs : s ∈ F) :
      convexHull ℝ (s : Set ℝ) ⊆ ⋃ s ∈ F, convexHull ℝ (s : Set ℝ) :=
    subset_biUnion_of_mem (u := fun s : Finset ℝ => convexHull ℝ (s : Set ℝ)) hs
  have h01 : Icc (0 : ℝ) 1 ⊆ ⋃ s ∈ F, convexHull ℝ (s : Set ℝ) := by
    rw [← Icc_union_Icc_eq_Icc h0 h1, ← SimplicialComplex.convexHull_coe_pair h0,
      ← SimplicialComplex.convexHull_coe_pair h1]
    exact union_subset (hsub hm0) (hsub hm1)
  have hcpt : IsCompact (⋃ s ∈ F, convexHull ℝ (s : Set ℝ)) :=
    hF.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  refine ⟨_, _, eq_Icc_of_connected_compact ⟨⟨0, h01 ⟨le_rfl, zero_le_one⟩⟩,
    isPreconnected_of_forall 0 fun y hy => ?_⟩ hcpt⟩
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
  obtain ⟨z, hzs, hz⟩ := h s hs
  have hz' : z ∈ Icc (0 : ℝ) 1 := by
    rcases hz with rfl | rfl
    exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩]
  exact ⟨Icc 0 1 ∪ convexHull ℝ (s : Set ℝ), union_subset h01 (hsub hs),
    .inl ⟨le_rfl, zero_le_one⟩, .inr hys,
    isPreconnected_Icc.union z hz' hzs (convex_convexHull ℝ _).isPreconnected⟩

/-- If `0` and `1` are the ends of an edge of a finite complex on the line, the simplices of a
derived subdivision that meet `{0, 1}` form a segment. -/
theorem exists_derived_biUnion_eq_Icc {K : SimplicialComplex ℝ ℝ} {c : Finset ℝ → ℝ}
    (hc : IsCentreMap K c) (hK : K.faces.Finite) (h01 : {0, 1} ∈ K.faces) :
    ∃ a b, ⋃ s ∈ {s ∈ (derivedSubdivision K c hc).faces |
      (convexHull ℝ (s : Set ℝ) ∩ {0, 1}).Nonempty}, convexHull ℝ (s : Set ℝ) = Icc a b := by
  have hm := (hc _ h01).1
  rw [SimplicialComplex.convexHull_coe_pair zero_le_one] at hm
  have key {v : ℝ} (hv' : v ∈ ({0, 1} : Finset ℝ)) {x : Finset ℝ}
      (hx : (x : Set ℝ) = {v, c {0, 1}}) : x ∈ {s ∈ (derivedSubdivision K c hc).faces |
        (convexHull ℝ (s : Set ℝ) ∩ {0, 1}).Nonempty} := by
    have hv : {v} ∈ K.faces :=
      K.down_closed h01 (Finset.singleton_subset_iff.2 hv') (Finset.singleton_nonempty v)
    have hcv : c {v} = v := by simpa using (hc _ hv).1
    refine ⟨⟨{{v}, {0, 1}}, Finset.insert_nonempty _ _, ?_, ?_, ?_⟩, v,
      subset_convexHull ℝ _ (hx ▸ mem_insert _ _), by simpa using hv'⟩
    · rw [Finset.coe_pair]
      exact insert_subset hv (singleton_subset_iff.2 h01)
    · rw [Finset.coe_pair]
      exact IsChain.pair (Finset.singleton_subset_iff.2 hv')
    · rw [hx, Finset.coe_pair, image_pair, hcv]
  exact exists_biUnion_eq_Icc ((finite_derivedSubdivision hK hc).subset fun s hs => hs.1) hm.1 hm.2
    (key (v := 0) (by simp) (by simp)) (key (v := 1) (by simp) (by simp [pair_comm]))
    fun s hs => hs.2

/-- The simplices of a derived subdivision that meet the polyhedron of the complex cover it, and
nothing else. -/
theorem biUnion_derived_eq_space {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : SimplicialComplex ℝ E} {c : Finset E → E} (hc : IsCentreMap K c) :
    ⋃ s ∈ {s ∈ (derivedSubdivision K c hc).faces |
      (convexHull ℝ (s : Set E) ∩ K.space).Nonempty}, convexHull ℝ (s : Set E) = K.space := by
  refine Subset.antisymm (iUnion₂_subset fun s hs => ?_) fun x hx => ?_
  · rw [← space_derivedSubdivision hc]
    exact SimplicialComplex.convexHull_subset_space hs.1
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1
      ((space_derivedSubdivision hc).symm ▸ hx : x ∈ (derivedSubdivision K c hc).space)
    exact mem_iUnion₂.2 ⟨s, ⟨hs, x, hxs, hx⟩, hxs⟩

end ComparisonTheorems.RegularNeighbourhood
