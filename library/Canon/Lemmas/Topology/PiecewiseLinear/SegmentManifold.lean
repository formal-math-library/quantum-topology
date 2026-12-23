/-
One-dimensional manifolds used by the tests of handle decompositions.
-/
import Canon.Lemmas.PiecewiseLinear.RealSegment
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryManifold
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# Segments and a circle as combinatorial manifolds

* `Geometry.SimplicialComplex.twoSegments`: the complex of two disjoint segments of the line.
* `Geometry.SimplicialComplex.isCombinatorialManifoldWithBoundary_realSegment`,
  `Geometry.SimplicialComplex.isCombinatorialManifoldWithBoundary_twoSegments`.
* `Geometry.SimplicialComplex.edgeComplex`: the complex of a single edge.
* `Geometry.SimplicialComplex.triangleCircle`: the boundary of the standard triangle in `ℝ³`.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set

/-- A complex with a single vertex and no other face is a combinatorial `0`-ball. -/
theorem isCombinatorialBall_zero_of_faces {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : SimplicialComplex ℝ E} {a : E} (hK : K.faces = {{a}}) : K.IsCombinatorialBall 0 := by
  have hsp : K.space = {a} := space_eq_of_faces_eq_image_singleton (S := {a}) (by simp [hK])
  let b : (stdSimplex 0).space := ⟨_, (single_zero_mem_space_stdSimplex_and_boundary 0).1⟩
  let x₀ : K.space := ⟨a, by rw [hsp]; rfl⟩
  refine ⟨⟨⟨fun _ => b, fun _ => x₀, fun x => ?_, fun y => ?_⟩, ?_, ?_⟩⟩
  · have h : (x : E) = a := mem_singleton_iff.1 (hsp.subset x.2)
    exact Subtype.ext h.symm
  · exact Subtype.ext (subsingleton_space_stdSimplex_zero b.2 y.2)
  · exact ⟨hK ▸ finite_singleton _, K, hK ▸ finite_singleton _, rfl,
      fun s _ => ⟨AffineMap.const ℝ E (b : Fin (0 + 1) →₀ ℝ), fun x _ => rfl⟩⟩
  · exact ⟨finite_faces_onFinsupp _, stdSimplex 0, finite_faces_onFinsupp _, rfl,
      fun s _ => ⟨AffineMap.const ℝ _ a, fun y _ => rfl⟩⟩

/-- A finite complex in which each vertex has exactly one neighbour is a `1`-manifold with
boundary. -/
theorem isCombinatorialManifoldWithBoundary_one_of_link {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {K : SimplicialComplex ℝ E} (hf : K.faces.Finite)
    (h : ∀ v ∈ K.vertices, ∃ a, (K.link {v}).faces = {{a}}) :
    K.IsCombinatorialManifoldWithBoundary 1 :=
  ⟨hf, fun v hv => Or.inr (let ⟨_, ha⟩ := h v hv; isCombinatorialBall_zero_of_faces ha)⟩

/-- The two segments `[a, b]` and `[c, d]` of the line. -/
def twoSegments (a b c d : ℝ) (hab : a < b) (hbc : b < c) (hcd : c < d) : SimplicialComplex ℝ ℝ where
  faces := {s | s.Nonempty ∧ (s ⊆ {a, b} ∨ s ⊆ {c, d})}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp hts.trans hts.trans⟩⟩
  indep := fun hs => hs.2.elim (affineIndependent_of_subset_pair hab.ne)
    (affineIndependent_of_subset_pair hcd.ne)
  inter_subset_convexHull := by
    have key : ∀ {s t : Finset ℝ}, s ⊆ {a, b} → t ⊆ {c, d} →
        convexHull ℝ (s : Set ℝ) ∩ convexHull ℝ (t : Set ℝ) ⊆ ∅ := fun hs ht x hx =>
      (hbc.not_ge ((convexHull_subset_Icc_of_subset_pair hcd.le ht hx.2).1.trans
        (convexHull_subset_Icc_of_subset_pair hab.le hs hx.1).2)).elim
    rintro s t ⟨-, hs | hs⟩ ⟨-, ht | ht⟩
    · exact (AffineIndependent.convexHull_inter (R := ℝ)
        (affineIndependent_of_subset_pair hab.ne (Finset.Subset.refl _)) hs ht).ge
    · exact (key hs ht).trans (empty_subset _)
    · rw [inter_comm]
      exact (key ht hs).trans (empty_subset _)
    · exact (AffineIndependent.convexHull_inter (R := ℝ)
        (affineIndependent_of_subset_pair hcd.ne (Finset.Subset.refl _)) hs ht).ge

theorem space_twoSegments {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (twoSegments a b c d hab hbc hcd).space = Icc a b ∪ Icc c d := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact hs.2.imp (fun h => convexHull_subset_Icc_of_subset_pair hab.le h hxs)
      fun h => convexHull_subset_Icc_of_subset_pair hcd.le h hxs
  · rcases hx with hx | hx
    · exact mem_space_iff.2 ⟨{a, b}, ⟨⟨a, by simp⟩, Or.inl subset_rfl⟩,
        (convexHull_coe_pair hab.le).ge hx⟩
    · exact mem_space_iff.2 ⟨{c, d}, ⟨⟨c, by simp⟩, Or.inr subset_rfl⟩,
        (convexHull_coe_pair hcd.le).ge hx⟩

/-- A finite set of reals inside a pair is one of three. -/
theorem eq_of_subset_realPair {a b : ℝ} {s : Finset ℝ} (hs : s ⊆ {a, b}) (hne : s.Nonempty) :
    s = {a} ∨ s = {b} ∨ s = {a, b} := by
  have := Finset.subset_insert_iff.1 hs
  by_cases ha : a ∈ s
  · rw [Finset.subset_singleton_iff] at this
    rcases this with h | h
    · exact Or.inl (by rw [← Finset.insert_erase ha, h]; rfl)
    · exact Or.inr (Or.inr (by rw [← Finset.insert_erase ha, h]))
  · rw [Finset.erase_eq_of_notMem ha, Finset.subset_singleton_iff] at this
    exact Or.inr (Or.inl (this.resolve_left hne.ne_empty))

/-- A segment is a `1`-manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary_realSegment {a b : ℝ} (hab : a < b) :
    (realSegment a b hab).IsCombinatorialManifoldWithBoundary 1 := by
  refine isCombinatorialManifoldWithBoundary_one_of_link
    ((({a, b} : Finset ℝ).powerset.finite_toSet).subset fun s hs => Finset.mem_powerset.2 hs.2)
    fun v hv => ?_
  have hv' : v = a ∨ v = b := by simpa using (mem_vertices.1 hv).2
  refine ⟨if v = a then b else a, ?_⟩
  ext s
  constructor
  · rintro ⟨⟨hne, hs⟩, hd, -⟩
    rcases hv' with rfl | rfl <;> rcases eq_of_subset_realPair hs hne with rfl | rfl | rfl <;>
      simp_all [hab.ne, hab.ne']
  · rintro rfl
    rcases hv' with rfl | rfl
    · rw [if_pos rfl]
      exact ⟨⟨Finset.singleton_nonempty _, by simp⟩, by simp [hab.ne],
        ⟨by simp, by intro; simp [or_comm]⟩⟩
    · rw [if_neg hab.ne']
      exact ⟨⟨Finset.singleton_nonempty _, by simp⟩, by simp [hab.ne'],
        ⟨by simp, by intro; simp [or_comm]⟩⟩

/-- Two disjoint segments form a `1`-manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary_twoSegments {a b c d : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) : (twoSegments a b c d hab hbc hcd).IsCombinatorialManifoldWithBoundary 1 := by
  refine isCombinatorialManifoldWithBoundary_one_of_link
    (((({a, b} : Finset ℝ).powerset ∪ ({c, d} : Finset ℝ).powerset).finite_toSet).subset
      fun s hs => Finset.mem_union.2 (hs.2.imp Finset.mem_powerset.2 Finset.mem_powerset.2))
    fun v hv => ?_
  have hac : a ≠ c := (hab.trans hbc).ne
  have had : a ≠ d := ((hab.trans hbc).trans hcd).ne
  have hbd : b ≠ d := (hbc.trans hcd).ne
  have hv' : (v = a ∨ v = b) ∨ (v = c ∨ v = d) := by simpa using (mem_vertices.1 hv).2
  refine ⟨if v = a then b else if v = b then a else if v = c then d else c, ?_⟩
  ext s
  constructor
  · rintro ⟨⟨hne, hs⟩, hd, -, hu⟩
    rcases hs with hs | hs <;> rcases eq_of_subset_realPair hs hne with rfl | rfl | rfl <;>
      rcases hv' with (rfl | rfl) | (rfl | rfl) <;>
      simp_all [Finset.insert_subset_iff, hab.ne, hab.ne', hbc.ne, hbc.ne', hcd.ne, hcd.ne',
        hac.symm, had.symm, hbd.symm]
  · rintro rfl
    rcases hv' with (rfl | rfl) | (rfl | rfl) <;>
      refine ⟨⟨Finset.singleton_nonempty _, ?_⟩, ?_, ⟨by simp, ?_⟩⟩ <;>
      simp [Finset.insert_subset_iff, hab.ne, hab.ne', hbc.ne, hbc.ne', hcd.ne, hcd.ne', hac,
        hac.symm, had, had.symm, hbd, hbd.symm]

/-- The linear identification of `Fin 3 →₀ ℝ` with `ℝ³`. -/
def toCoordinates : (Fin (2 + 1) →₀ ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3)

/-- The boundary of the standard triangle in `ℝ³`. -/
def triangleCircle : SimplicialComplex ℝ (Fin 3 → ℝ) :=
  (stdSimplexBoundary 2).imageOfInjOn toCoordinates.toLinearMap toCoordinates.injective.injOn

theorem isImage_triangleCircle : IsImage toCoordinates (stdSimplexBoundary 2) triangleCircle := by
  ext s
  rfl

theorem isCombinatorialManifoldWithBoundary_triangleCircle :
    triangleCircle.IsCombinatorialManifoldWithBoundary 1 := by
  refine isImage_triangleCircle.isCombinatorialManifoldWithBoundary ?_
  obtain ⟨hf, hl⟩ := stdSimplexBoundary.isCombinatorialManifold 0
  exact ⟨hf, fun v hv => Or.inl (hl v hv)⟩

/-- The edges of the circle. -/
theorem segment_subset_triangleCircle (i j : Fin 3) :
    segment ℝ (Pi.single i (1 : ℝ)) (Pi.single j 1) ⊆ triangleCircle.space := by
  have hu : ({i, j} : Finset (Fin 3)).Nonempty ∧ ({i, j} : Finset (Fin 3)) ≠ Finset.univ :=
    ⟨⟨i, by simp⟩, fun h => by
      have := (congrArg Finset.card h).symm.trans_le (Finset.card_le_two (a := i) (b := j))
      simp at this⟩
  have hf : ({i, j} : Finset (Fin 3)).image (fun k => Finsupp.single k (1 : ℝ)) ∈
      (stdSimplexBoundary 2).faces := ⟨_, hu, rfl⟩
  have := triangleCircle.convexHull_subset_space ((isImage_triangleCircle.image_mem_faces_iff _).2 hf)
  have he : ∀ k : Fin (2 + 1), toCoordinates (Finsupp.single k 1) = (Pi.single k 1 : Fin 3 → ℝ) :=
    fun k => by
    ext l
    show (Finsupp.single k (1 : ℝ)) l = _
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [Finset.coe_image, Finset.coe_image, Finset.coe_pair, image_pair, image_pair, he, he,
    convexHull_pair] at this
  exact this

/-- A set inside a pair of different points is affinely independent. -/
theorem affineIndependent_of_subset_edge {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {a b : E} (hab : a ≠ b) {s : Finset E} (hs : s ⊆ {a, b}) :
    AffineIndependent ℝ ((↑) : s → E) :=
  (affineIndependent_of_ne ℝ hab).range.mono fun x hx => by
    have hx' := hs (Finset.mem_coe.1 hx)
    rw [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- The complex of a single edge. -/
def edgeComplex {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] (a b : E) (hab : a ≠ b) :
    SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ s ⊆ {a, b}}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans hs.2⟩⟩
  indep := fun hs => affineIndependent_of_subset_edge hab hs.2
  inter_subset_convexHull := fun hs ht =>
    (AffineIndependent.convexHull_inter (R := ℝ)
      (affineIndependent_of_subset_edge hab (Finset.Subset.refl _)) hs.2 ht.2).ge

theorem space_edgeComplex {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {a b : E}
    (hab : a ≠ b) : (edgeComplex a b hab).space = segment ℝ a b := by
  rw [← convexHull_pair]
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact convexHull_mono (by simpa using Finset.coe_subset.2 hs.2) hxs
  · exact mem_space_iff.2 ⟨{a, b}, ⟨⟨a, by simp⟩, subset_rfl⟩, by simpa using hx⟩

/-- An edge is a `1`-manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary_edgeComplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {a b : E} (hab : a ≠ b) :
    (edgeComplex a b hab).IsCombinatorialManifoldWithBoundary 1 := by
  have hthree : ∀ s : Finset E, s.Nonempty → s ⊆ {a, b} → s = {a} ∨ s = {b} ∨ s = {a, b} := by
    intro s hne hs
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
    · exact Or.inr (Or.inr (hs.antisymm (by simp [Finset.insert_subset_iff, ha, hb])))
    · exact Or.inl (Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun x hx => by
        rcases Finset.mem_insert.1 (hs hx) with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.1 h ▸ hx) hb⟩)
    · exact Or.inr (Or.inl (Finset.eq_singleton_iff_unique_mem.2 ⟨hb, fun x hx => by
        rcases Finset.mem_insert.1 (hs hx) with h | h
        · exact absurd (h ▸ hx) ha
        · exact Finset.mem_singleton.1 h⟩))
    · obtain ⟨x, hx⟩ := hne
      rcases Finset.mem_insert.1 (hs hx) with h | h
      · exact absurd (h ▸ hx) ha
      · exact absurd (Finset.mem_singleton.1 h ▸ hx) hb
  refine isCombinatorialManifoldWithBoundary_one_of_link
    ((({a, b} : Finset E).powerset.finite_toSet).subset fun s hs => Finset.mem_powerset.2 hs.2)
    fun v hv => ?_
  have hv' : v = a ∨ v = b := by simpa using (mem_vertices.1 hv).2
  refine ⟨if v = a then b else a, ?_⟩
  ext s
  constructor
  · rintro ⟨⟨hne, hs⟩, hd, -⟩
    rcases hv' with rfl | rfl <;> rcases hthree s hne hs with rfl | rfl | rfl <;>
      simp_all [hab.symm]
  · rintro rfl
    rcases hv' with rfl | rfl
    · rw [if_pos rfl]
      exact ⟨⟨Finset.singleton_nonempty _, by simp⟩, by simp [hab],
        ⟨by simp, by intro; simp [or_comm]⟩⟩
    · rw [if_neg hab.symm]
      exact ⟨⟨Finset.singleton_nonempty _, by simp⟩, by simp [hab.symm],
        ⟨by simp, by intro; simp [or_comm]⟩⟩

end Geometry.SimplicialComplex
