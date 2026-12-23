/-
The neighbourhood of a graph in three-space as balls joined by one-handles.
-/
import Canon.Lemmas.Manifold3.HandlebodyForms.EdgeHandle
import Canon.Lemmas.Manifold3.HandlebodyForms.Proofs.BallsWithHandles

/-!
# The neighbourhood of a graph

Let a graph in three-space be a full subcomplex of a finite simplicial complex which covers a
neighbourhood of it.  The points with at least half their weight in the graph form a neighbourhood
of it.  It consists of balls about the vertices, where one vertex has at least two thirds of the
weight, and of one-handles about the edges.

## Main result

* `Manifold3.exists_isBallsWithHandles_graph`
-/

noncomputable section

open Filter Function Geometry Geometry.SimplicialComplex Metric Set Topology
open ComparisonTheorems.RegularNeighbourhood

namespace Manifold3

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {K : SimplicialComplex ℝ E3} {X : Set E3}

/-- The vertices in `X` of the simplex of a point with positive weight are one or two. -/
theorem weight_cases (hX : ∀ s ∈ K.faces, (s : Set E3) ⊆ X → s.card ≤ 2) {x : E3}
    (hx : weight K X x ≠ 0) :
    (∃ v ∈ X, {v} ∈ K.faces ∧ weight K X x = coord K x v ∧ ∀ u ∈ X, u ≠ v → coord K x u = 0) ∨
      ∃ v ∈ X, ∃ w ∈ X, v ≠ w ∧ {v, w} ∈ K.faces ∧ weight K X x = coord K x v + coord K x w ∧
        ∀ u ∈ X, u ≠ v → u ≠ w → coord K x u = 0 := by
  classical
  have hxK : x ∈ K.space := by
    by_contra h
    exact hx (weight_of_notMem h)
  set t := (coord K x).support.filter (· ∈ X) with ht
  have htX : (t : Set E3) ⊆ X := fun u hu => (Finset.mem_filter.1 hu).2
  have hW : weight K X x = ∑ u ∈ t, coord K x u := by
    rw [weight_eq_sum, ht, Finset.sum_filter]
    rfl
  have hne : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h0
    rw [hW, h0, Finset.sum_empty] at hx
    exact hx rfl
  have htK : t ∈ K.faces := K.down_closed (coord_spec hxK).1 (Finset.filter_subset _ _) hne
  have hz : ∀ u ∈ X, u ∉ t → coord K x u = 0 := fun u hu hut =>
    Finsupp.notMem_support_iff.1 fun h => hut (Finset.mem_filter.2 ⟨h, hu⟩)
  rcases (hX t htK htX).lt_or_eq with h1 | h2
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 h1) hne.card_pos)
    rw [hv] at hW htK hz htX
    refine .inl ⟨v, htX (by simp), htK, by simpa using hW, fun u hu huv => hz u hu (by simpa)⟩
  · obtain ⟨v, w, hvw, hv⟩ := Finset.card_eq_two.1 h2
    rw [hv] at hW htK hz htX
    refine .inr ⟨v, htX (by simp), w, htX (by simp), hvw, htK, by rwa [Finset.sum_pair hvw] at hW,
      fun u hu huv huw => hz u hu (by simp [huv, huw])⟩

/-- At a point near an edge the weight comes from its ends. -/
theorem weight_eq_add (hX : ∀ s ∈ K.faces, (s : Set E3) ⊆ X → s.card ≤ 2) {x v w : E3} (hv : v ∈ X)
    (hw : w ∈ X) (hvw : v ≠ w) (hxv : coord K x v ≠ 0) (hxw : coord K x w ≠ 0) :
    weight K X x = coord K x v + coord K x w ∧ ∀ u ∈ X, u ≠ v → u ≠ w → coord K x u = 0 := by
  have hx : weight K X x ≠ 0 := fun h0 =>
    weight_eq_zero_iff.1 h0 v (Finsupp.mem_support_iff.2 hxv) hv
  rcases weight_cases hX hx with ⟨u, -, -, -, hu⟩ | ⟨a, -, b, -, -, -, h1, hu⟩
  · by_cases h : v = u
    · exact absurd (hu w hw fun h' => hvw (h.trans h'.symm)) hxw
    · exact absurd (hu v hv h) hxv
  · by_cases h : v = a
    · subst h
      obtain rfl : w = b := by_contra fun h => hxw (hu w hw hvw.symm h)
      exact ⟨h1, hu⟩
    · obtain rfl : v = b := by_contra fun h' => hxv (hu v hv h h')
      obtain rfl : w = a := by_contra fun h' => hxw (hu w hw h' hvw.symm)
      exact ⟨h1.trans (add_comm _ _), fun u' h2 h3 h4 => hu u' h2 h4 h3⟩

/-- **The neighbourhood of a graph.**  Let `X` be a graph, the polyhedron of a full subcomplex of
the finite complex `K` in space, whose polyhedron is a neighbourhood of `X`.  The points with weight
at least one half over `X` form a space which is made of a ball for each vertex and a one-handle for
each edge. -/
theorem exists_isBallsWithHandles_graph (h : IsFullNeighbourhood K X)
    (hX : ∀ s ∈ K.faces, (s : Set E3) ⊆ X → s.card ≤ 2) :
    ∃ (b : {v : E3 // {v} ∈ K.faces ∧ v ∈ X} → closedBall (0 : E3) 1 →
        {x | 1 / 2 ≤ weight K X x})
      (k : {s : Finset E3 // s ∈ K.faces ∧ s.card = 2 ∧ (s : Set E3) ⊆ X} →
        closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 → {x | 1 / 2 ≤ weight K X x}),
      IsBallsWithHandles b k := by
  classical
  choose b hb hbr hb1 using fun v : {v : E3 // {v} ∈ K.faces ∧ v ∈ X} =>
    exists_vertexBall h v.2.1 v.2.2
  choose a c hac hs using fun s : {s : Finset E3 // s ∈ K.faces ∧ s.card = 2 ∧ (s : Set E3) ⊆ X} =>
    Finset.card_eq_two.1 s.2.2.1
  have haX : ∀ s, a s ∈ X := fun s => s.2.2.2 (by rw [hs]; simp)
  have hcX : ∀ s, c s ∈ X := fun s => s.2.2.2 (by rw [hs]; simp)
  choose k hk hkr hk1 using fun s => exists_edgeHandle h (hac s) (hs s ▸ s.2.1) (haX s) (hcX s)
    fun x hx hx' => (weight_eq_add hX (haX s) (hcX s) (hac s) hx hx').1
  have hvertex : ∀ (s : {s : Finset E3 // s ∈ K.faces ∧ s.card = 2 ∧ (s : Set E3) ⊆ X}) (v : E3),
      v ∈ s.1 → {v} ∈ K.faces ∧ v ∈ X := fun s v hv =>
    ⟨K.down_closed s.2.1 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v),
      s.2.2.2 hv⟩
  -- the shares at the points of the balls and of the handles
  have hbx : ∀ v y, 0 < weight K X (b v y) ∧ 2 * weight K X (b v y) ≤ 3 * coord K (b v y) v :=
    fun v y => ((hbr v _).1 ⟨y, rfl⟩).imp_left one_half_pos.trans_le
  have hkx : ∀ s p, 0 < weight K X (k s p) ∧ weight K X (k s p) ≤ 3 * coord K (k s p) (a s) ∧
      weight K X (k s p) ≤ 3 * coord K (k s p) (c s) := fun s p =>
    ((hkr s _).1 ⟨p, rfl⟩).imp_left one_half_pos.trans_le
  have hkw : ∀ s p, weight K X (k s p) = coord K (k s p) (a s) + coord K (k s p) (c s) ∧
      ∀ u ∈ X, u ≠ a s → u ≠ c s → coord K (k s p) u = 0 := fun s p => by
    obtain ⟨h0, h1, h2⟩ := hkx s p
    exact weight_eq_add hX (haX s) (hcX s) (hac s) (by linarith) (by linarith)
  have hbN : ∀ v y, b v y ∈ {x | 1 / 2 ≤ weight K X x} := fun v y => ((hbr v _).1 ⟨y, rfl⟩).1
  have hkN : ∀ s p, k s p ∈ {x | 1 / 2 ≤ weight K X x} := fun s p => ((hkr s _).1 ⟨p, rfl⟩).1
  refine ⟨fun v y => ⟨b v y, hbN v y⟩, fun s p => ⟨k s p, hkN s p⟩,
    fun v => (hb v).codRestrict _ (hbN v), fun s => (hk s).codRestrict _ (hkN s),
    fun v v' hne => ?_, fun s s' hne => ?_, fun s p hp => ?_, fun {v y s p} hy => ?_, fun x => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨y', hy'⟩
    have hy' : b v' y' = b v y := congrArg Subtype.val hy'
    obtain ⟨h0, h1⟩ := hbx v y
    have h2 := (hbx v' y').2
    rw [hy'] at h2
    have := (weight_eq_add hX v.2.2 v'.2.2 (Subtype.coe_injective.ne hne) (x := b v y)
      (by linarith) (by linarith)).1
    linarith
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
    have hp' : k s' p' = k s p := congrArg Subtype.val hp'
    obtain ⟨h0, h1, h2⟩ := hkx s' p'
    rw [hp'] at h0 h1 h2
    have h3 : a s' = a s ∨ a s' = c s := by
      by_contra! h
      linarith [(hkw s p).2 _ (haX s') h.1 h.2]
    have h4 : c s' = a s ∨ c s' = c s := by
      by_contra! h
      linarith [(hkw s p).2 _ (hcX s') h.1 h.2]
    refine hne (Subtype.ext ?_)
    rw [hs s, hs s']
    have h5 := hac s'
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
    · exact absurd (h3.trans h4.symm) h5
    · rw [h3, h4]
    · rw [h3, h4, Finset.pair_comm]
    · exact absurd (h3.trans h4.symm) h5
  · have h1 := hk1 s p
    have h2 := (hkw s p).1
    have h3 := (hkx s p).1
    obtain ⟨v, hv, hvp⟩ : ∃ v, v ∈ s.1 ∧ 3 * coord K (k s p) v = 2 * weight K X (k s p) := by
      rcases (abs_eq zero_le_one).1 hp with hp | hp <;> rw [hp] at h1
      · exact ⟨c s, by rw [hs]; simp, by linarith⟩
      · exact ⟨a s, by rw [hs]; simp, by linarith⟩
    obtain ⟨y, hy⟩ := (hbr ⟨v, hvertex s v hv⟩ (k s p)).2 ⟨hkN s p, hvp.ge⟩
    exact ⟨_, y, hb1 _ y (by rw [hy]; exact hvp), Subtype.ext hy⟩
  · have hy : b v y = k s p := congrArg Subtype.val hy
    have h1 := hk1 s p
    obtain ⟨h2, h3⟩ := hkw s p
    obtain ⟨h4, h5⟩ := hbx v y
    rw [hy] at h4 h5
    have hp := p.2.2
    by_cases hva : (v : E3) = a s
    · rw [hva] at h5
      rw [le_antisymm (b := (-1 : ℝ)) (le_of_mul_le_mul_right (by linarith) h4) hp.1, abs_neg,
        abs_one]
    by_cases hvc : (v : E3) = c s
    · rw [hvc] at h5
      rw [le_antisymm hp.2 (le_of_mul_le_mul_right (by linarith) h4), abs_one]
    · rw [h3 v v.2.2 hva hvc] at h5
      linarith
  · have hx : 1 / 2 ≤ weight K X (x : E3) := x.2
    have hx0 := one_half_pos.trans_le hx
    have hball : ∀ v, ({v} ∈ K.faces ∧ v ∈ X) → 2 * weight K X (x : E3) ≤ 3 * coord K (x : E3) v →
        ∃ v y, (⟨b v y, hbN v y⟩ : {x | 1 / 2 ≤ weight K X x}) = x :=
      fun v hv h => ((hbr ⟨v, hv⟩ x).2 ⟨hx, h⟩).elim fun y hy => ⟨_, y, Subtype.ext hy⟩
    rcases weight_cases hX hx0.ne' with ⟨v, hv, hvK, h1, -⟩ | ⟨v, hv, w, hw, hvw, he, h1, -⟩
    · exact .inl (hball v ⟨hvK, hv⟩ (by linarith))
    · let s : {s : Finset E3 // s ∈ K.faces ∧ s.card = 2 ∧ (s : Set E3) ⊆ X} :=
        ⟨{v, w}, he, Finset.card_pair hvw, by simp [insert_subset_iff, hv, hw]⟩
      by_cases h2 : 2 * weight K X (x : E3) ≤ 3 * coord K (x : E3) v
      · exact .inl (hball v (hvertex s v (by simp [s])) h2)
      by_cases h3 : 2 * weight K X (x : E3) ≤ 3 * coord K (x : E3) w
      · exact .inl (hball w (hvertex s w (by simp [s])) h3)
      have h4 : ∀ u ∈ s.1, weight K X (x : E3) ≤ 3 * coord K (x : E3) u := fun u hu => by
        rcases Finset.mem_insert.1 hu with rfl | hu
        · linarith
        · rw [Finset.mem_singleton.1 hu]
          linarith
      obtain ⟨p, hp⟩ := (hkr s x).2 ⟨hx, h4 _ (by rw [hs]; simp), h4 _ (by rw [hs]; simp)⟩
      exact .inr ⟨s, p, Subtype.ext hp⟩

end Manifold3
