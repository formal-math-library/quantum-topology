import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Points with three branches

A point of a topological space has three branches when its complement is the union of three
pairwise disjoint open sets, each of which has the point in its closure; the common end of three
segments is such a point.

* `HasThreeBranches c`: the point `c` has three branches.
* `HasThreeBranches.map`: homeomorphisms preserve the property.
* `not_hasThreeBranches_of_mem_nhds`: a point with a neighbourhood that two preconnected sets
  cover apart from the point has not three branches.
* `Geometry.SimplicialComplex.not_hasThreeBranches_space`: a complex with finitely many faces in
  which the link of every vertex consists of one vertex or of two has no point with three
  branches in its polyhedron.
* `exists_hasThreeBranches_three_segments`: the foot of the letter T has three branches.
-/

open Set Topology

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The point `c` of the space `Y` has three branches: its complement is the union of three
pairwise disjoint open sets, each of which has `c` in its closure. -/
def HasThreeBranches (c : Y) : Prop :=
  ∃ A B C : Set Y, IsOpen A ∧ IsOpen B ∧ IsOpen C ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    A ∪ B ∪ C = {c}ᶜ ∧ c ∈ closure A ∧ c ∈ closure B ∧ c ∈ closure C

/-- A homeomorphism takes a point with three branches to a point with three branches. -/
theorem HasThreeBranches.map {c : Y} (h : HasThreeBranches c) (e : Y ≃ₜ Z) :
    HasThreeBranches (e c) := by
  obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC, hcover, hcA, hcB, hcC⟩ := h
  have hcl : ∀ S : Set Y, c ∈ closure S → e c ∈ closure (e.symm ⁻¹' S) := fun S hS => by
    rw [← e.symm.preimage_closure]
    simpa using hS
  refine ⟨e.symm ⁻¹' A, e.symm ⁻¹' B, e.symm ⁻¹' C, hA.preimage e.symm.continuous,
    hB.preimage e.symm.continuous, hC.preimage e.symm.continuous, hAB.preimage _, hAC.preimage _,
    hBC.preimage _, ?_, hcl A hcA, hcl B hcB, hcl C hcC⟩
  rw [← preimage_union, ← preimage_union, hcover]
  ext z
  simp [e.symm_apply_eq]

/-- A point that has a neighbourhood covered, apart from the point, by two preconnected sets
that miss the point has not three branches: each of the two sets lies in one branch. -/
theorem not_hasThreeBranches_of_mem_nhds {p : Y} {S U₁ U₂ : Set Y} (hS : S ∈ 𝓝 p)
    (hU₁ : IsPreconnected U₁) (hU₂ : IsPreconnected U₂) (hSU : S ⊆ insert p (U₁ ∪ U₂))
    (hp₁ : p ∉ U₁) (hp₂ : p ∉ U₂) : ¬ HasThreeBranches p := by
  rintro ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC, hcover, hcA, hcB, hcC⟩
  have hpABC : p ∉ A ∪ B ∪ C := by
    rw [hcover]
    exact fun h => h rfl
  have hsub : ∀ U : Set Y, p ∉ U → U ⊆ A ∪ B ∪ C := fun U hU x hx => by
    rw [hcover]
    exact fun h => hU (h ▸ hx)
  -- a preconnected set inside the three branches does not meet two of them
  have key : ∀ P Q R : Set Y, IsOpen P → IsOpen Q → IsOpen R → Disjoint P Q → Disjoint P R →
      ∀ U : Set Y, IsPreconnected U → U ⊆ P ∪ Q ∪ R → (U ∩ P).Nonempty → (U ∩ Q).Nonempty →
      False := by
    intro P Q R hP hQ hR hPQ hPR U hU hUsub hUP hUQ
    obtain ⟨x, -, hxP, hxQR⟩ := hU P (Q ∪ R) hP (hQ.union hR) (by rwa [← union_assoc]) hUP
      (hUQ.mono (inter_subset_inter_right _ subset_union_left))
    exact (hPQ.union_right hPR).le_bot ⟨hxP, hxQR⟩
  -- each branch meets the neighbourhood, in a point of one of the two sets
  have hmeet : ∀ D : Set Y, p ∈ closure D → D ⊆ A ∪ B ∪ C → ∃ x ∈ D, x ∈ U₁ ∨ x ∈ U₂ := by
    intro D hD hDsub
    obtain ⟨x, hxS, hxD⟩ := mem_closure_iff_nhds.1 hD S hS
    rcases hSU hxS with rfl | hx
    · exact absurd (hDsub hxD) hpABC
    · exact ⟨x, hxD, hx⟩
  obtain ⟨x, hxA, hx⟩ := hmeet A hcA (subset_union_left.trans subset_union_left)
  obtain ⟨y, hyB, hy⟩ := hmeet B hcB (subset_union_right.trans subset_union_left)
  obtain ⟨z, hzC, hz⟩ := hmeet C hcC subset_union_right
  have hACB : A ∪ C ∪ B = A ∪ B ∪ C := by rw [union_assoc, union_comm C B, ← union_assoc]
  have hBCA : B ∪ C ∪ A = A ∪ B ∪ C := by rw [union_comm, ← union_assoc]
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact key A B C hA hB hC hAB hAC U₁ hU₁ (hsub U₁ hp₁) ⟨x, hx, hxA⟩ ⟨y, hy, hyB⟩
  · exact key A B C hA hB hC hAB hAC U₁ hU₁ (hsub U₁ hp₁) ⟨x, hx, hxA⟩ ⟨y, hy, hyB⟩
  · exact key A C B hA hC hB hAC hAB U₁ hU₁ (hACB ▸ hsub U₁ hp₁) ⟨x, hx, hxA⟩ ⟨z, hz, hzC⟩
  · exact key B C A hB hC hA hBC hAB.symm U₂ hU₂ (hBCA ▸ hsub U₂ hp₂) ⟨y, hy, hyB⟩ ⟨z, hz, hzC⟩
  · exact key B C A hB hC hA hBC hAB.symm U₁ hU₁ (hBCA ▸ hsub U₁ hp₁) ⟨y, hy, hyB⟩ ⟨z, hz, hzC⟩
  · exact key A C B hA hC hB hAC hAB U₂ hU₂ (hACB ▸ hsub U₂ hp₂) ⟨x, hx, hxA⟩ ⟨z, hz, hzC⟩
  · exact key A B C hA hB hC hAB hAC U₂ hU₂ (hsub U₂ hp₂) ⟨x, hx, hxA⟩ ⟨y, hy, hyB⟩
  · exact key A B C hA hB hC hAB hAC U₂ hU₂ (hsub U₂ hp₂) ⟨x, hx, hxA⟩ ⟨y, hy, hyB⟩

/-- Two points of a segment: the second lies between the first and one of the ends. -/
theorem mem_segment_union_of_mem_segment {E : Type*} [AddCommGroup E] [Module ℝ E] {a b p x : E}
    (hp : p ∈ segment ℝ a b) (hx : x ∈ segment ℝ a b) : x ∈ segment ℝ p a ∪ segment ℝ p b := by
  have hxab := mem_segment_iff_wbtw.1 hx
  rw [segment_eq_image_lineMap] at hp hx
  obtain ⟨t, ht, rfl⟩ := hp
  obtain ⟨s, hs, rfl⟩ := hx
  rcases wbtw_or_wbtw_smul_vadd_of_nonneg (R := ℝ) a (b -ᵥ a) hs.1 ht.1 with h | h
  · refine Or.inl ?_
    rw [segment_symm]
    exact mem_segment_iff_wbtw.2 h
  · exact Or.inr (mem_segment_iff_wbtw.2 (hxab.trans_left_right h))

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- A complex in which the link of every vertex consists of one vertex or of two has no face
with more than two vertices. -/
theorem card_le_two_of_faces_link {K : SimplicialComplex ℝ E}
    (hlink : ∀ v ∈ K.vertices, (∃ a b, a ≠ b ∧ (K.link {v}).faces = {{a}, {b}}) ∨
      ∃ a, (K.link {v}).faces = {{a}}) {s : Finset E} (hs : s ∈ K.faces) : s.card ≤ 2 := by
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  by_contra hcard
  have hne : (s.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
    omega
  have hmem : s.erase v ∈ (K.link {v}).faces :=
    ⟨K.down_closed hs (Finset.erase_subset v s) hne,
      Finset.disjoint_singleton_left.2 (Finset.notMem_erase v s), by
        rw [← Finset.insert_eq, Finset.insert_erase hv]
        exact hs⟩
  have hone : (s.erase v).card = 1 := by
    rcases hlink v (K.down_closed hs (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v)) with ⟨a, b, -, hfaces⟩ | ⟨a, hfaces⟩
    · rw [hfaces] at hmem
      rcases hmem with h | h <;> rw [h, Finset.card_singleton]
    · rw [hfaces] at hmem
      rw [Set.mem_singleton_iff.1 hmem, Finset.card_singleton]
  rw [Finset.card_erase_of_mem hv] at hone
  omega

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

/-- In a complex with finitely many faces in which the link of every vertex consists of one
vertex or of two, a point `p` of the polyhedron has a neighbourhood in the polyhedron that lies
in the union of two segments of the polyhedron that start at `p`. -/
theorem exists_isOpen_inter_space_subset_segment {K : SimplicialComplex ℝ E}
    (hfin : K.faces.Finite)
    (hlink : ∀ v ∈ K.vertices, (∃ a b, a ≠ b ∧ (K.link {v}).faces = {{a}, {b}}) ∨
      ∃ a, (K.link {v}).faces = {{a}}) {p : E} (hp : p ∈ K.space) :
    ∃ q₁ q₂ : E, q₁ ≠ p ∧ q₂ ≠ p ∧ segment ℝ p q₁ ⊆ K.space ∧ segment ℝ p q₂ ⊆ K.space ∧
      ∃ O : Set E, IsOpen O ∧ p ∈ O ∧ O ∩ K.space ⊆ segment ℝ p q₁ ∪ segment ℝ p q₂ := by
  -- the complement of the faces that miss `p`
  have hclosed : IsClosed (⋃ s ∈ {s ∈ K.faces | p ∉ convexHull ℝ (s : Set E)},
      convexHull ℝ (s : Set E)) :=
    (hfin.subset (sep_subset _ _)).isClosed_biUnion fun s _ =>
      ((Finset.finite_toSet s).isCompact_convexHull ℝ).isClosed
  have hpO : p ∈ (⋃ s ∈ {s ∈ K.faces | p ∉ convexHull ℝ (s : Set E)},
      convexHull ℝ (s : Set E))ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun s hs hps => hs.2 hps
  have hface : ∀ x ∈ (⋃ s ∈ {s ∈ K.faces | p ∉ convexHull ℝ (s : Set E)},
      convexHull ℝ (s : Set E))ᶜ ∩ K.space, ∃ t ∈ K.faces, x ∈ convexHull ℝ (t : Set E) ∧
      p ∈ convexHull ℝ (t : Set E) := by
    rintro x ⟨hxO, hxK⟩
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hxK
    refine ⟨t, ht, hxt, ?_⟩
    by_contra hpt
    exact hxO (mem_biUnion (show t ∈ {s ∈ K.faces | p ∉ convexHull ℝ (s : Set E)} from ⟨ht, hpt⟩)
      hxt)
  by_cases hpv : p ∈ K.vertices
  · -- a vertex: the segments to the vertices of its link
    obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, {a} ∈ (K.link {p}).faces ∧ {b} ∈ (K.link {p}).faces ∧
        ∀ u ∈ (K.link {p}).faces, u = {a} ∨ u = {b} := by
      rcases hlink p hpv with ⟨a, b, -, hfaces⟩ | ⟨a, hfaces⟩
      · exact ⟨a, b, hfaces ▸ mem_insert _ _, hfaces ▸ mem_insert_of_mem _ rfl,
          fun u hu => by rwa [hfaces] at hu⟩
      · exact ⟨a, a, hfaces ▸ rfl, hfaces ▸ rfl, fun u hu => Or.inl (by rwa [hfaces] at hu)⟩
    have hseg : ∀ w, {w} ∈ (K.link {p}).faces → w ≠ p ∧ segment ℝ p w ⊆ K.space := by
      intro w hw
      refine ⟨fun h => Finset.disjoint_left.1 hw.2.1 (Finset.mem_singleton_self p)
        (h ▸ Finset.mem_singleton_self w), ?_⟩
      refine (segment_subset_convexHull ?_ ?_).trans (K.convexHull_subset_space hw.2.2)
      · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_singleton_self p))
      · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_singleton_self w))
    refine ⟨a, b, (hseg a ha).1, (hseg b hb).1, (hseg a ha).2, (hseg b hb).2, _,
      hclosed.isOpen_compl, hpO, fun x hx => ?_⟩
    obtain ⟨t, ht, hxt, hpt⟩ := hface x hx
    have hpt' : p ∈ t := by
      by_contra hnot
      have := K.inter_subset_convexHull ht hpv ⟨hpt, subset_convexHull ℝ _
        (Finset.mem_coe.2 (Finset.mem_singleton_self p))⟩
      rw [Finset.coe_singleton, inter_singleton_eq_empty.2 (by simpa using hnot),
        convexHull_empty] at this
      exact this
    by_cases hne : (t.erase p).Nonempty
    · have hmem : t.erase p ∈ (K.link {p}).faces :=
        ⟨K.down_closed ht (Finset.erase_subset p t) hne,
          Finset.disjoint_singleton_left.2 (Finset.notMem_erase p t), by
            rw [← Finset.insert_eq, Finset.insert_erase hpt']
            exact ht⟩
      have hx' : ∀ w, t.erase p = {w} → x ∈ segment ℝ p w := by
        intro w hw
        rw [← Finset.insert_erase hpt', hw, Finset.coe_insert, Finset.coe_singleton,
          convexHull_pair] at hxt
        exact hxt
      rcases hab _ hmem with h | h
      · exact Or.inl (hx' a h)
      · exact Or.inr (hx' b h)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have ht' : t = {p} := by
        rw [← Finset.insert_erase hpt', hne]
        rfl
      rw [ht', Finset.coe_singleton, convexHull_singleton] at hxt
      exact Or.inl (hxt ▸ left_mem_segment ℝ p a)
  · -- a point inside an edge: the segments to its two ends
    obtain ⟨s, hs, hps⟩ := mem_space_iff.1 hp
    have hcard : s.card = 2 := by
      have h2 := card_le_two_of_faces_link hlink hs
      have h0 := Finset.card_pos.2 (K.nonempty_of_mem_faces hs)
      have h1 : s.card ≠ 1 := by
        intro h
        obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 h
        rw [Finset.coe_singleton, convexHull_singleton] at hps
        exact hpv (mem_singleton_iff.1 hps ▸ hs)
      omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
    have hvert : ∀ w ∈ ({a, b} : Finset E), w ≠ p := fun w hw h =>
      hpv (h ▸ K.down_closed hs (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w))
    have hap := hvert a (by simp)
    have hbp := hvert b (by simp)
    have hseg : ∀ w ∈ ({a, b} : Finset E), segment ℝ p w ⊆ K.space := fun w hw =>
      ((convex_convexHull ℝ _).segment_subset hps
        (subset_convexHull ℝ _ (Finset.mem_coe.2 hw))).trans (K.convexHull_subset_space hs)
    refine ⟨a, b, hap, hbp, hseg a (by simp), hseg b (by simp), _, hclosed.isOpen_compl, hpO,
      fun x hx => ?_⟩
    obtain ⟨t, ht, hxt, hpt⟩ := hface x hx
    have hmem : ∀ w w' : E, ({a, b} : Finset E) = {w, w'} → w' ≠ p → w ∈ t := by
      intro w w' hww hw'
      by_contra hnot
      have hsub : ((({a, b} : Finset E) : Set E) ∩ (t : Set E)) ⊆ {w'} := by
        rintro y ⟨hy, hyt⟩
        rw [hww, Finset.coe_insert, Finset.coe_singleton] at hy
        rcases hy with rfl | hy
        · exact absurd hyt hnot
        · exact hy
      have := convexHull_mono hsub (K.inter_subset_convexHull hs ht ⟨hps, hpt⟩)
      rw [convexHull_singleton] at this
      exact hw' (mem_singleton_iff.1 this).symm
    have hst : ({a, b} : Finset E) = t := by
      refine Finset.eq_of_subset_of_card_le (fun w hw => ?_)
        (hcard ▸ card_le_two_of_faces_link hlink ht)
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hmem w b rfl hbp
      · rw [Finset.mem_singleton.1 hw]
        exact hmem b a (Finset.pair_comm a b) hap
    rw [← hst, Finset.coe_insert, Finset.coe_singleton, convexHull_pair] at hxt
    rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] at hps
    exact mem_segment_union_of_mem_segment hps hxt

/-- The polyhedron of a complex with finitely many faces in which the link of every vertex
consists of one vertex or of two has no point with three branches. -/
theorem not_hasThreeBranches_space {K : SimplicialComplex ℝ E} (hfin : K.faces.Finite)
    (hlink : ∀ v ∈ K.vertices, (∃ a b, a ≠ b ∧ (K.link {v}).faces = {{a}, {b}}) ∨
      ∃ a, (K.link {v}).faces = {{a}}) (p : K.space) : ¬ HasThreeBranches p := by
  obtain ⟨q₁, q₂, hq₁, hq₂, hseg₁, hseg₂, O, hO, hpO, hsub⟩ :=
    exists_isOpen_inter_space_subset_segment hfin hlink p.2
  have himage : ∀ q : E, AffineMap.lineMap (p : E) q '' Ioc (0 : ℝ) 1 ⊆ segment ℝ (p : E) q :=
    fun q => by
      rw [segment_eq_image_lineMap]
      exact image_mono Ioc_subset_Icc_self
  have hpre : ∀ q : E, segment ℝ (p : E) q ⊆ K.space → IsPreconnected
      (Subtype.val ⁻¹' (AffineMap.lineMap (p : E) q '' Ioc (0 : ℝ) 1) : Set K.space) := by
    intro q hq
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 ((himage q).trans hq)]
    exact isPreconnected_Ioc.image _ AffineMap.lineMap_continuous.continuousOn
  have hnot : ∀ q : E, q ≠ p →
      p ∉ (Subtype.val ⁻¹' (AffineMap.lineMap (p : E) q '' Ioc (0 : ℝ) 1) : Set K.space) := by
    rintro q hq ⟨t, ht, htp⟩
    rcases AffineMap.lineMap_eq_left_iff.1 htp with h | h
    · exact hq h.symm
    · exact ht.1.ne' h
  have hcover : ∀ q : E, ∀ x : K.space, (x : E) ∈ segment ℝ (p : E) q →
      x = p ∨
        x ∈ (Subtype.val ⁻¹' (AffineMap.lineMap (p : E) q '' Ioc (0 : ℝ) 1) : Set K.space) := by
    intro q x hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, htx⟩ := hx
    rcases ht.1.eq_or_lt with h | h
    · refine Or.inl (Subtype.ext ?_)
      rw [← htx, ← h, AffineMap.lineMap_apply_zero]
    · exact Or.inr ⟨t, ⟨h, ht.2⟩, htx⟩
  refine not_hasThreeBranches_of_mem_nhds ((hO.preimage continuous_subtype_val).mem_nhds hpO)
    (hpre q₁ hseg₁) (hpre q₂ hseg₂) (fun x hx => ?_) (hnot q₁ hq₁) (hnot q₂ hq₂)
  rcases hsub ⟨hx, x.2⟩ with h | h
  · exact (hcover q₁ x h).imp id fun h => Or.inl h
  · exact (hcover q₂ x h).imp id fun h => Or.inr h

end Geometry.SimplicialComplex

open Filter in
/-- The union of the three segments from the origin of the plane to the points `(-1, 0)`,
`(1, 0)` and `(0, 1)` has a point with three branches, the origin: the branches are the three
segments without the origin. -/
theorem exists_hasThreeBranches_three_segments :
    ∃ c : {p : ℝ × ℝ | p.2 = 0 ∧ |p.1| ≤ 1 ∨ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1},
      HasThreeBranches c := by
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) := fun n => by positivity
  have hle : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfst : Continuous fun p : {p : ℝ × ℝ | p.2 = 0 ∧ |p.1| ≤ 1 ∨ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} =>
      (p : ℝ × ℝ).1 := continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous fun p : {p : ℝ × ℝ | p.2 = 0 ∧ |p.1| ≤ 1 ∨ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} =>
      (p : ℝ × ℝ).2 := continuous_snd.comp continuous_subtype_val
  refine ⟨⟨(0, 0), Or.inl ⟨rfl, by simp⟩⟩, {p | (p : ℝ × ℝ).1 < 0}, {p | 0 < (p : ℝ × ℝ).1},
    {p | 0 < (p : ℝ × ℝ).2}, isOpen_lt hfst continuous_const, isOpen_lt continuous_const hfst,
    isOpen_lt continuous_const hsnd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.2 fun p (hA : (p : ℝ × ℝ).1 < 0) (hB : 0 < (p : ℝ × ℝ).1) =>
      lt_asymm hA hB
  · refine Set.disjoint_left.2 fun p hA hC => ?_
    rcases p.2 with h | h
    · exact hC.ne' h.1
    · exact hA.ne h.1
  · refine Set.disjoint_left.2 fun p hB hC => ?_
    rcases p.2 with h | h
    · exact hC.ne' h.1
    · exact hB.ne' h.1
  · ext p
    simp only [mem_union, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ((h | h) | h) hp
      · rw [hp] at h
        exact lt_irrefl _ h
      · rw [hp] at h
        exact lt_irrefl _ h
      · rw [hp] at h
        exact lt_irrefl _ h
    · intro hp
      rcases p.2 with h | h
      · rcases lt_trichotomy (p : ℝ × ℝ).1 0 with h1 | h1 | h1
        · exact Or.inl (Or.inl h1)
        · exact absurd (Subtype.ext (Prod.ext h1 h.1)) hp
        · exact Or.inl (Or.inr h1)
      · rcases h.2.1.eq_or_lt with h2 | h2
        · exact absurd (Subtype.ext (Prod.ext h.1 h2.symm)) hp
        · exact Or.inr h2
  · refine mem_closure_of_tendsto (b := atTop)
      (f := fun n : ℕ => ⟨(-(1 / ((n : ℝ) + 1)), 0), Or.inl ⟨rfl, by
        rw [abs_neg, abs_of_pos (hpos n)]
        exact hle n⟩⟩) (tendsto_subtype_rng.2 ?_) (Eventually.of_forall fun n => ?_)
    · exact Tendsto.prodMk_nhds (by simpa using hlim.neg) tendsto_const_nhds
    · exact neg_lt_zero.2 (hpos n)
  · refine mem_closure_of_tendsto (b := atTop)
      (f := fun n : ℕ => ⟨(1 / ((n : ℝ) + 1), 0), Or.inl ⟨rfl, by
        rw [abs_of_pos (hpos n)]
        exact hle n⟩⟩) (tendsto_subtype_rng.2 ?_) (Eventually.of_forall fun n => ?_)
    · exact Tendsto.prodMk_nhds hlim tendsto_const_nhds
    · exact hpos n
  · refine mem_closure_of_tendsto (b := atTop) (f := fun n : ℕ => ⟨(0, 1 / ((n : ℝ) + 1)),
      Or.inr ⟨rfl, (hpos n).le, hle n⟩⟩) (tendsto_subtype_rng.2 ?_)
      (Eventually.of_forall fun n => ?_)
    · exact Tendsto.prodMk_nhds tendsto_const_nhds hlim
    · exact hpos n
