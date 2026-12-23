/-
Links, circles, singular 3-manifolds and orientations of abstract simplicial complexes: examples
and first properties.
-/
import Canon.SimplicialComplex.SingularManifold
import Canon.Lemmas.SimplicialComplex.Examples
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Links, singular 3-manifolds and orientations: first properties

## Links

First properties of `PreAbstractSimplicialComplex.link`: its description through the star, the
links of the empty set and of non-faces, monotonicity, iterated links, links in a union of two
complexes and links under a renaming of the vertices.

## Circles and pairs of points

Properties of the two kinds of links that occur in a singular 3-manifold:
`PreAbstractSimplicialComplex.IsCircle` and `PreAbstractSimplicialComplex.IsTwoPoints`.
A polygon with at least three corners is a circle, and so is a circle with its vertices renamed;
a circle has no triangles, at least three corners, each corner lies on exactly two edges, and it
is connected.

## Singular 3-manifolds

Examples and first properties of `PreAbstractSimplicialComplex.IsSingularManifold`.

* The boundary of a 4-simplex is a singular manifold
  (`PreAbstractSimplicialComplex.isSingularManifold_skeleton`).
* Singular manifolds are stable under injective renamings of the vertices and under unions
  along a set of vertices.
* In a singular manifold each triangle lies in exactly two tetrahedra, each edge lies in a
  tetrahedron and in at least three triangles, and the link of a vertex is a closed surface.

## Orientations

Examples and first properties of `PreAbstractSimplicialComplex.IsOrientation`.

* The boundary of the 4-simplex carries its standard orientation
  (`PreAbstractSimplicialComplex.isOrientation_skeleton`).
* The opposite of an orientation is an orientation.
* Of the orderings of a tetrahedron, the positive ones form one class under even permutations.
* Two orderings that differ in one entry only, at any position, have opposite signs.

## The Euler number

The alternating sum over the faces of a singular manifold, counted twice, and the alternating
sums over the faces of the links of its vertices add up to twice the number of vertices
(`PreAbstractSimplicialComplex.IsSingularManifold.two_mul_euler_add_sum_link`): the pairs of a
face and one of its vertices are counted in two ways, and there are twice as many triangles as
tetrahedra.  The alternating sum is not changed by an injective renaming of the vertices and
satisfies inclusion and exclusion.
-/

/-! ### Links -/

namespace PreAbstractSimplicialComplex

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {K L : PreAbstractSimplicialComplex V}
  {s t u : Finset V}

/-- Membership in a link. -/
theorem mem_faces_link :
    t ∈ (K.link s).faces ↔ t.Nonempty ∧ Disjoint t s ∧ t ∪ s ∈ K.faces :=
  Iff.rfl

/-- The faces of the link of `s` are the nonempty sets that do not meet `s` and lie in a face
containing `s`, that is, in the star of `s`. -/
theorem mem_faces_link_iff_exists :
    t ∈ (K.link s).faces ↔ t.Nonempty ∧ Disjoint t s ∧ ∃ u ∈ K.faces, s ⊆ u ∧ t ⊆ u := by
  rw [mem_faces_link]
  refine and_congr_right fun hne => and_congr_right fun _ => ⟨fun h => ⟨_, h,
    Finset.subset_union_right, Finset.subset_union_left⟩, ?_⟩
  rintro ⟨u, hu, hsu, htu⟩
  exact (K.isRelLowerSet_faces hu).2 (Finset.union_subset htu hsu)
    (hne.mono Finset.subset_union_left)

/-- A face of a link is a face of the complex. -/
theorem mem_faces_of_mem_faces_link (h : t ∈ (K.link s).faces) : t ∈ K.faces :=
  (K.isRelLowerSet_faces h.2.2).2 Finset.subset_union_left h.1

/-- The link of a simplex is a subcomplex. -/
theorem link_le (K : PreAbstractSimplicialComplex V) (s : Finset V) : K.link s ≤ K :=
  fun _ h => mem_faces_of_mem_faces_link h

/-- The link of the empty set is the whole complex. -/
theorem link_empty (K : PreAbstractSimplicialComplex V) : K.link ∅ = K := by
  ext t
  rw [mem_faces_link, Finset.union_empty]
  exact ⟨fun h => h.2.2, fun h => ⟨(K.isRelLowerSet_faces h).1, Finset.disjoint_empty_right t, h⟩⟩

/-- If a nonempty set `s` has a nonempty link then `s` is a face. -/
theorem mem_faces_of_mem_faces_link_left (hs : s.Nonempty) (h : t ∈ (K.link s).faces) :
    s ∈ K.faces :=
  (K.isRelLowerSet_faces h.2.2).2 Finset.subset_union_right hs

/-- The link of a nonempty set that is not a face is empty. -/
theorem link_eq_bot (hs : s.Nonempty) (h : s ∉ K.faces) : K.link s = ⊥ := by
  ext t
  change t ∈ (K.link s).faces ↔ False
  exact iff_false_intro fun ht => h (mem_faces_of_mem_faces_link_left hs ht)

/-- Links grow with the complex. -/
theorem link_mono (h : K ≤ L) (s : Finset V) : K.link s ≤ L.link s :=
  fun _ ht => ⟨ht.1, ht.2.1, h ht.2.2⟩

/-- The link of `t` in the link of `s` is the link of `s ∪ t`, for disjoint `s` and `t`. -/
theorem link_link (K : PreAbstractSimplicialComplex V) (h : Disjoint s t) :
    (K.link s).link t = K.link (s ∪ t) := by
  ext u
  simp only [mem_faces_link, Finset.disjoint_union_left, Finset.disjoint_union_right]
  constructor
  · rintro ⟨hu, hut, -, ⟨hus, -⟩, hf⟩
    refine ⟨hu, ⟨hus, hut⟩, ?_⟩
    rwa [Finset.union_comm s t, ← Finset.union_assoc]
  · rintro ⟨hu, ⟨hus, hut⟩, hf⟩
    refine ⟨hu, hut, hu.mono Finset.subset_union_left, ⟨hus, h.symm⟩, ?_⟩
    rwa [Finset.union_assoc, Finset.union_comm t s]

/-- The link in a union of two complexes is the union of the links. -/
theorem link_sup (K L : PreAbstractSimplicialComplex V) (s : Finset V) :
    (K ⊔ L).link s = K.link s ⊔ L.link s := by
  ext t
  change t ∈ ((K ⊔ L).link s).faces ↔ t ∈ (K.link s).faces ∪ (L.link s).faces
  simp only [mem_faces_link, Set.mem_union]
  change _ ∧ _ ∧ (t ∪ s ∈ K.faces ∪ L.faces) ↔ _
  rw [Set.mem_union]
  tauto

/-- The link of a nonempty set that is a face of `K` but not of `L` is the same in `K ⊔ L` and
in `K`. -/
theorem link_sup_of_not_mem (hs : s.Nonempty) (h : s ∉ L.faces) :
    (K ⊔ L).link s = K.link s := by
  rw [link_sup, link_eq_bot hs h, sup_bot_eq]

/-- The vertices of the link of `s` are the points `v` outside `s` for which `s` with `v` added
is a face. -/
theorem mem_vertices_link {v : V} :
    v ∈ (K.link s).vertices ↔ v ∉ s ∧ insert v s ∈ K.faces := by
  change {v} ∈ (K.link s).faces ↔ _
  rw [mem_faces_link, Finset.disjoint_singleton_left, Finset.singleton_union]
  exact ⟨fun h => h.2, fun h => ⟨Finset.singleton_nonempty v, h⟩⟩

omit [DecidableEq V] in
/-- Membership in the image of a complex under a renaming of the vertices. -/
theorem mem_faces_map {K : PreAbstractSimplicialComplex V} {f : V → W} {t : Finset W} :
    t ∈ (K.map f).faces ↔ ∃ t' ∈ K.faces, t'.image f = t :=
  Iff.rfl

omit [DecidableEq V] in
/-- Under an injective renaming of the vertices, the faces of the image are the images of the
faces. -/
theorem image_mem_faces_map {K : PreAbstractSimplicialComplex V} {f : V → W}
    (hf : Function.Injective f) {t : Finset V} :
    t.image f ∈ (K.map f).faces ↔ t ∈ K.faces := by
  rw [mem_faces_map]
  constructor
  · rintro ⟨t', ht', h⟩
    rwa [← Finset.image_injective hf h]
  · exact fun h => ⟨t, h, rfl⟩

omit [DecidableEq V] in
/-- A complex with finitely many faces has finitely many vertices. -/
theorem finite_vertices {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite) :
    K.vertices.Finite :=
  hK.preimage Finset.singleton_injective.injOn

omit [DecidableEq V] in
/-- The vertices of a renamed complex are the images of the vertices. -/
theorem vertices_map (K : PreAbstractSimplicialComplex V) (f : V → W) :
    (K.map f).vertices = f '' K.vertices := by
  ext n
  constructor
  · rintro ⟨u, hu, hun⟩
    replace hun : u.image f = {n} := hun
    obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hu).1
    have : f x ∈ u.image f := Finset.mem_image_of_mem f hx
    rw [hun, Finset.mem_singleton] at this
    exact ⟨x, (K.isRelLowerSet_faces hu).2 (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_nonempty x), this⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨{x}, hx, Finset.image_singleton f x⟩

omit [DecidableEq V] in
/-- Renaming twice is renaming by the composite. -/
theorem map_map {U : Type*} [DecidableEq U] (K : PreAbstractSimplicialComplex V) (f : V → W)
    (g : W → U) : (K.map f).map g = K.map (g ∘ f) := by
  ext t
  simp only [mem_faces_map]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, Finset.image_image.symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.image f, ⟨u, hu, rfl⟩, Finset.image_image⟩

/-- Renaming by the identity changes nothing. -/
theorem map_id (K : PreAbstractSimplicialComplex V) : K.map id = K := by
  ext t
  simp only [mem_faces_map, Finset.image_id]
  exact ⟨fun ⟨u, hu, h⟩ => h ▸ hu, fun h => ⟨t, h, rfl⟩⟩

omit [DecidableEq V] in
/-- Two renamings that agree on the vertices give the same complex. -/
theorem map_congr {K : PreAbstractSimplicialComplex V} {f g : V → W}
    (h : ∀ x ∈ K.vertices, f x = g x) : K.map f = K.map g := by
  ext t
  simp only [mem_faces_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, Finset.image_congr fun x hx => (h x ((K.isRelLowerSet_faces hu).2
      (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x))).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, Finset.image_congr fun x hx => h x ((K.isRelLowerSet_faces hu).2
      (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x))⟩

/-- An injective renaming of the vertices carries links to links. -/
theorem link_map (K : PreAbstractSimplicialComplex V) {f : V → W} (hf : Function.Injective f)
    (s : Finset V) : (K.map f).link (s.image f) = (K.link s).map f := by
  ext t
  rw [mem_faces_link, mem_faces_map]
  constructor
  · rintro ⟨hne, hdisj, u, hu, hut⟩
    have htu : t ⊆ u.image f := by
      rw [hut]
      exact Finset.subset_union_left
    obtain ⟨t', -, rfl⟩ := Finset.subset_image_iff.mp htu
    refine ⟨t', ⟨Finset.image_nonempty.mp hne, ?_, ?_⟩, rfl⟩
    · rwa [Finset.disjoint_image hf] at hdisj
    · rw [← Finset.image_union] at hut
      rwa [← Finset.image_injective hf hut]
  · rintro ⟨t', ⟨hne, hdisj, hf'⟩, rfl⟩
    refine ⟨hne.image f, (Finset.disjoint_image hf).mpr hdisj, ?_⟩
    rw [← Finset.image_union]
    exact (image_mem_faces_map hf).mpr hf'

end PreAbstractSimplicialComplex

/-! ### Circles and pairs of points -/

namespace PreAbstractSimplicialComplex

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {L : PreAbstractSimplicialComplex V}

/-- A polygon with at least three corners is a circle. -/
theorem isCircle_polygon {n : ℕ} (hn : 3 ≤ n) : (polygon n).IsCircle :=
  ⟨n, id, hn, Function.injective_id, rfl⟩

/-- An injective renaming of the vertices of a circle is a circle. -/
theorem IsCircle.map (h : L.IsCircle) {f : V → W} (hf : Function.Injective f) :
    (L.map f).IsCircle := by
  obtain ⟨n, c, hn, hc, h⟩ := h
  refine ⟨n, f ∘ c, hn, hf.comp hc, ?_⟩
  ext t
  rw [mem_faces_map, h]
  constructor
  · rintro ⟨t', ⟨i, rfl | rfl⟩, rfl⟩
    · exact ⟨i, Or.inl (Finset.image_singleton f _)⟩
    · exact ⟨i, Or.inr (by rw [Finset.image_insert, Finset.image_singleton]; rfl)⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨{c i}, ⟨i, Or.inl rfl⟩, Finset.image_singleton f _⟩
    · exact ⟨{c i, c (i + 1)}, ⟨i, Or.inr rfl⟩,
        by rw [Finset.image_insert, Finset.image_singleton]; rfl⟩

omit [DecidableEq V] in
/-- In `ZMod n` with `3 ≤ n` the elements `i` and `i + 1` are different. -/
theorem _root_.ZMod.add_one_ne_self {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : ZMod n) = 0 := by simpa using h
  have : Fact (1 < n) := ⟨by omega⟩
  exact one_ne_zero h1

omit [DecidableEq V] in
/-- In `ZMod n` with `3 ≤ n` the elements `i + 1` and `i - 1` are different. -/
theorem _root_.ZMod.add_one_ne_sub_one {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) : i + 1 ≠ i - 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have : (2 : ZMod n) = 0 :=
      calc (2 : ZMod n) = i + 1 - i + 1 := by ring
        _ = i - 1 - i + 1 := by rw [h]
        _ = 0 := by ring
    exact_mod_cast this
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

/-- A circle has no faces with more than two vertices. -/
theorem IsCircle.card_le_two (h : L.IsCircle) {t : Finset V} (ht : t ∈ L.faces) : t.card ≤ 2 := by
  obtain ⟨n, c, -, -, h⟩ := h
  rw [h] at ht
  obtain ⟨i, rfl | rfl⟩ := ht
  · simp
  · exact Finset.card_insert_le _ _ |>.trans (by simp)

/-- A circle has finitely many faces. -/
theorem IsCircle.finite_faces (h : L.IsCircle) : L.faces.Finite := by
  obtain ⟨n, c, hn, -, h⟩ := h
  have : NeZero n := ⟨by omega⟩
  have : Fintype (ZMod n) := ZMod.fintype n
  rw [h]
  have : {t : Finset V | ∃ i : ZMod n, t = {c i} ∨ t = {c i, c (i + 1)}} ⊆
      Set.range (fun i : ZMod n => ({c i} : Finset V)) ∪
        Set.range (fun i : ZMod n => ({c i, c (i + 1)} : Finset V)) := by
    rintro t ⟨i, rfl | rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  exact ((Set.finite_range _).union (Set.finite_range _)).subset this

/-- A circle has an edge. -/
theorem IsCircle.exists_edge (h : L.IsCircle) : ∃ t ∈ L.faces, t.card = 2 := by
  obtain ⟨n, c, hn, hc, h⟩ := h
  refine ⟨{c 0, c (0 + 1)}, by rw [h]; exact ⟨0, Or.inr rfl⟩, Finset.card_pair ?_⟩
  exact fun h' => ZMod.add_one_ne_self hn 0 (hc h').symm

/-- A circle has at least three vertices: there are three distinct ones. -/
theorem IsCircle.exists_three_vertices (h : L.IsCircle) :
    ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ∈ L.vertices ∧ y ∈ L.vertices ∧ z ∈ L.vertices := by
  obtain ⟨n, c, hn, hc, h⟩ := h
  have hv : ∀ i : ZMod n, c i ∈ L.vertices := fun i => by
    change {c i} ∈ L.faces
    rw [h]
    exact ⟨i, Or.inl rfl⟩
  refine ⟨c 0, c (0 + 1), c (0 - 1), ?_, ?_, ?_, hv _, hv _, hv _⟩
  · exact fun h' => ZMod.add_one_ne_self hn 0 (hc h').symm
  · intro h'
    have := hc h'
    have h1 : (0 : ZMod n) - 1 + 1 = 0 - 1 := by rw [sub_add_cancel]; exact this
    exact ZMod.add_one_ne_self hn _ h1
  · exact fun h' => ZMod.add_one_ne_sub_one hn 0 (hc h')

/-- Each vertex of a circle lies on exactly two edges: it has exactly two neighbours. -/
theorem IsCircle.exists_two_neighbours (h : L.IsCircle) {v : V} (hv : v ∈ L.vertices) :
    ∃ a b : V, a ≠ b ∧ ∀ w : V, (w ≠ v ∧ {v, w} ∈ L.faces) ↔ (w = a ∨ w = b) := by
  obtain ⟨n, c, hn, hc, h⟩ := h
  have hv' : {v} ∈ L.faces := hv
  rw [h] at hv'
  obtain ⟨i, hi | hi⟩ := hv'
  swap
  · have := congrArg Finset.card hi
    rw [Finset.card_singleton, Finset.card_pair
      (fun h' => ZMod.add_one_ne_self hn i (hc h').symm)] at this
    omega
  obtain rfl : v = c i := Finset.singleton_injective hi
  refine ⟨c (i + 1), c (i - 1), fun h' => ZMod.add_one_ne_sub_one hn i (hc h'), fun w => ?_⟩
  rw [h]
  constructor
  · rintro ⟨hw, j, hj | hj⟩
    · have := congrArg Finset.card hj
      rw [Finset.card_singleton, Finset.card_pair (Ne.symm hw)] at this
      omega
    · have h1 : c i ∈ ({c j, c (j + 1)} : Finset V) := by
        rw [← hj]
        exact Finset.mem_insert_self _ _
      have h2 : w ∈ ({c j, c (j + 1)} : Finset V) := by
        rw [← hj]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1
      · obtain rfl := hc h1
        rcases h2 with h2 | h2
        · exact absurd h2 hw
        · exact Or.inl h2
      · have hij : i = j + 1 := hc h1
        rcases h2 with h2 | h2
        · right
          rw [h2, hij, add_sub_cancel_right]
        · exact absurd (h2.trans h1.symm) hw
  · rintro (rfl | rfl)
    · exact ⟨fun h' => ZMod.add_one_ne_self hn i (hc h'), i, Or.inr rfl⟩
    · refine ⟨fun h' => ?_, i - 1, Or.inr ?_⟩
      · have := hc h'
        have h1 : i - 1 + 1 = i - 1 := by rw [sub_add_cancel]; exact this.symm
        exact ZMod.add_one_ne_self hn _ h1
      · rw [sub_add_cancel, Finset.pair_comm]

/-- A circle is connected: a set of vertices that contains one vertex of the circle and, with
each vertex, its neighbours along the edges, contains every vertex of the circle. -/
theorem IsCircle.mem_of_forall_edge (h : L.IsCircle) (S : Set V) (h0 : ∃ v ∈ L.vertices, v ∈ S)
    (hstep : ∀ a b : V, {a, b} ∈ L.faces → a ∈ S → b ∈ S) {v : V} (hv : v ∈ L.vertices) :
    v ∈ S := by
  obtain ⟨n, c, hn, hc, h⟩ := h
  have hvert : ∀ w : V, w ∈ L.vertices → ∃ i : ZMod n, w = c i := by
    intro w hw
    have hw' : {w} ∈ L.faces := hw
    rw [h] at hw'
    obtain ⟨i, hi | hi⟩ := hw'
    · exact ⟨i, Finset.singleton_injective hi⟩
    · have := congrArg Finset.card hi
      rw [Finset.card_singleton, Finset.card_pair
        (fun h' => ZMod.add_one_ne_self hn i (hc h').symm)] at this
      omega
  obtain ⟨v0, hv0, hv0S⟩ := h0
  obtain ⟨i0, rfl⟩ := hvert v0 hv0
  have hall : ∀ k : ℕ, c (i0 + k) ∈ S := by
    intro k
    induction k with
    | zero => simpa using hv0S
    | succ k ih =>
      have hedge : ({c (i0 + k), c (i0 + k + 1)} : Finset V) ∈ L.faces := by
        rw [h]
        exact ⟨i0 + k, Or.inr rfl⟩
      have := hstep _ _ hedge ih
      rwa [Nat.cast_succ, ← add_assoc]
  obtain ⟨i, rfl⟩ := hvert v hv
  have : NeZero n := ⟨by omega⟩
  have hk : i = i0 + ((i - i0).val : ℕ) := by
    rw [ZMod.natCast_zmod_val]
    ring
  rw [hk]
  exact hall _

omit [DecidableEq V] in
/-- Two points: the faces are two distinct vertices and nothing else. -/
theorem isTwoPoints_iff :
    L.IsTwoPoints ↔ ∃ a b : V, a ≠ b ∧ ∀ t : Finset V, t ∈ L.faces ↔ t = {a} ∨ t = {b} := by
  constructor
  · rintro ⟨a, b, hab, h⟩
    refine ⟨a, b, hab, fun t => ?_⟩
    rw [h]
    rfl
  · rintro ⟨a, b, hab, h⟩
    refine ⟨a, b, hab, ?_⟩
    ext t
    rw [h]
    rfl

omit [DecidableEq V] in
/-- A complex made of two points has no edge: every face is a single vertex. -/
theorem IsTwoPoints.card_eq_one (h : L.IsTwoPoints) {t : Finset V} (ht : t ∈ L.faces) :
    t.card = 1 := by
  obtain ⟨a, b, -, h⟩ := h
  rw [h] at ht
  rcases ht with rfl | rfl
  · exact Finset.card_singleton a
  · exact Finset.card_singleton b

/-- A complex made of two points is not a circle. -/
theorem IsTwoPoints.not_isCircle (h : L.IsTwoPoints) : ¬ L.IsCircle := by
  intro hc
  obtain ⟨t, ht, h2⟩ := hc.exists_edge
  have := h.card_eq_one ht
  omega

omit [DecidableEq V] in
/-- An injective renaming of two points gives two points. -/
theorem IsTwoPoints.map (h : L.IsTwoPoints) {f : V → W} (hf : Function.Injective f) :
    (L.map f).IsTwoPoints := by
  obtain ⟨a, b, hab, h⟩ := h
  refine ⟨f a, f b, hf.ne hab, ?_⟩
  ext t
  rw [mem_faces_map, h]
  constructor
  · rintro ⟨t', rfl | rfl, rfl⟩
    · exact Or.inl (Finset.image_singleton f a)
    · exact Or.inr (Finset.image_singleton f b)
  · rintro (rfl | rfl)
    · exact ⟨{a}, Or.inl rfl, Finset.image_singleton f a⟩
    · exact ⟨{b}, Or.inr rfl, Finset.image_singleton f b⟩

end PreAbstractSimplicialComplex

/-! ### Singular 3-manifolds -/

namespace PreAbstractSimplicialComplex

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {K L : PreAbstractSimplicialComplex V}
  {s t : Finset V}

/-- The faces of the link of `s` in a skeleton of the simplex. -/
theorem mem_faces_link_skeleton {d : ℕ} :
    t ∈ ((skeleton V d).link s).faces ↔ t.Nonempty ∧ Disjoint t s ∧ t.card + s.card ≤ d + 1 := by
  rw [mem_faces_link, mem_faces_skeleton]
  constructor
  · rintro ⟨hne, hd, -, hc⟩
    exact ⟨hne, hd, by rwa [Finset.card_union_of_disjoint hd] at hc⟩
  · rintro ⟨hne, hd, hc⟩
    exact ⟨hne, hd, hne.mono Finset.subset_union_left,
      by rwa [Finset.card_union_of_disjoint hd]⟩

omit [DecidableEq V] in
/-- The faces of the image of a skeleton of the simplex under an injective renaming: the nonempty
sets of at most `d + 1` points in the range. -/
theorem mem_faces_map_skeleton {f : V → W}
    (hf : Function.Injective f) {d : ℕ} {t : Finset W} :
    t ∈ ((skeleton V d).map f).faces ↔
      t.Nonempty ∧ t.card ≤ d + 1 ∧ ∀ x ∈ t, x ∈ Set.range f := by
  classical
  rw [mem_faces_map]
  constructor
  · rintro ⟨u, ⟨hne, hcard⟩, rfl⟩
    refine ⟨hne.image f, Finset.card_image_le.trans hcard, fun x hx => ?_⟩
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨y, rfl⟩
  · rintro ⟨hne, hcard, hrange⟩
    have himg : (t.preimage f hf.injOn).image f = t := by
      rw [Finset.image_preimage]
      exact Finset.filter_true_of_mem hrange
    refine ⟨t.preimage f hf.injOn, ⟨?_, ?_⟩, himg⟩
    · rw [← Finset.image_nonempty (f := f), himg]
      exact hne
    · rw [← Finset.card_image_of_injective _ hf, himg]
      exact hcard

/-- The complex of all nonempty sets of at most two points among three distinct points is a
circle: the boundary of a triangle. -/
theorem isCircle_of_faces_eq {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : L.faces = {t | t.Nonempty ∧ t ⊆ {x, y, z} ∧ t.card ≤ 2}) : L.IsCircle := by
  let c : ZMod 3 → V := (![x, y, z] : Fin 3 → V)
  have hc : Function.Injective c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | simp_all [c]
  have himg : (Finset.univ : Finset (ZMod 3)).image c = {x, y, z} := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [c]
    · rintro (rfl | rfl | rfl)
      · exact ⟨(0 : Fin 3), rfl⟩
      · exact ⟨(1 : Fin 3), rfl⟩
      · exact ⟨(2 : Fin 3), rfl⟩
  have key : ∀ T : Finset (ZMod 3),
      (T.Nonempty ∧ T.card ≤ 2) ↔ ∃ i : ZMod 3, T = {i} ∨ T = {i, i + 1} := by decide
  refine ⟨3, c, le_refl 3, hc, ?_⟩
  rw [h]
  ext t
  constructor
  · rintro ⟨hne, hsub, hcard⟩
    rw [← himg] at hsub
    obtain ⟨T, -, rfl⟩ := Finset.subset_image_iff.mp hsub
    rw [Finset.card_image_of_injective _ hc] at hcard
    obtain ⟨i, rfl | rfl⟩ := (key T).mp ⟨Finset.image_nonempty.mp hne, hcard⟩
    · exact ⟨i, Or.inl (Finset.image_singleton c i)⟩
    · exact ⟨i, Or.inr (by rw [Finset.image_insert, Finset.image_singleton])⟩
  · rintro ⟨i, rfl | rfl⟩
    · refine ⟨Finset.singleton_nonempty _, ?_, by simp⟩
      rw [← himg, Finset.singleton_subset_iff]
      exact Finset.mem_image_of_mem c (Finset.mem_univ i)
    · refine ⟨Finset.insert_nonempty _ _, ?_, Finset.card_insert_le _ _ |>.trans (by simp)⟩
      rw [← himg]
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_image_of_mem c (Finset.mem_univ i)
      · rw [Finset.mem_singleton.mp hw]
        exact Finset.mem_image_of_mem c (Finset.mem_univ _)

/-- In the boundary of a 4-simplex, the link of an edge is a circle: the boundary of the
opposite triangle. -/
theorem isCircle_link_skeleton [Fintype V] (hV : Fintype.card V = 5) (hs : s.card = 2) :
    ((skeleton V 3).link s).IsCircle := by
  have hcompl : sᶜ.card = 3 := by rw [Finset.card_compl, hV, hs]
  obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.mp hcompl
  refine isCircle_of_faces_eq hxy hxz hyz ?_
  ext t
  rw [mem_faces_link_skeleton, ← hxyz, hs]
  refine and_congr_right fun _ => ?_
  rw [Finset.subset_compl_iff_disjoint_right]
  exact and_congr_right fun _ => by constructor <;> intro h <;> omega

/-- In the boundary of a 4-simplex, the link of a triangle consists of the two remaining
vertices. -/
theorem isTwoPoints_link_skeleton [Fintype V] (hV : Fintype.card V = 5) (hs : s.card = 3) :
    ((skeleton V 3).link s).IsTwoPoints := by
  have hcompl : sᶜ.card = 2 := by rw [Finset.card_compl, hV, hs]
  obtain ⟨a, b, hab, habs⟩ := Finset.card_eq_two.mp hcompl
  refine isTwoPoints_iff.mpr ⟨a, b, hab, fun t => ?_⟩
  rw [mem_faces_link_skeleton, hs]
  constructor
  · rintro ⟨hne, hd, hc⟩
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (le_antisymm (by omega) hne.card_pos)
    have hw : w ∈ sᶜ := by
      rw [Finset.mem_compl]
      exact Finset.disjoint_singleton_left.mp hd
    rw [habs, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have ha : a ∈ sᶜ := by rw [habs]; exact Finset.mem_insert_self _ _
    have hb : b ∈ sᶜ := by rw [habs]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [Finset.mem_compl] at ha hb
    rintro (rfl | rfl)
    · exact ⟨Finset.singleton_nonempty _, Finset.disjoint_singleton_left.mpr ha, by simp⟩
    · exact ⟨Finset.singleton_nonempty _, Finset.disjoint_singleton_left.mpr hb, by simp⟩

/-- The boundary of a 4-simplex, the complex of all nonempty sets of at most four out of five
vertices, is a singular manifold: a triangulated 3-sphere. -/
theorem isSingularManifold_skeleton [Fintype V] (hV : Fintype.card V = 5) :
    (skeleton V 3).IsSingularManifold :=
  ⟨Set.toFinite _, fun _ hs => hs.2, fun _ _ hs => isCircle_link_skeleton hV hs,
    fun _ _ hs => isTwoPoints_link_skeleton hV hs⟩

/-- A finite set of points, without edges, is a singular manifold in the sense of the
definition, which only constrains edges and triangles. -/
theorem isSingularManifold_skeleton_zero [Finite V] : (skeleton V 0).IsSingularManifold := by
  cases nonempty_fintype V
  refine ⟨Set.toFinite _, fun s hs => hs.2.trans (by norm_num), fun s hs h2 => ?_,
    fun s hs h3 => ?_⟩
  · have := hs.2
    omega
  · have := hs.2
    omega

/-- An injective renaming of the vertices of a singular manifold is a singular manifold. -/
theorem IsSingularManifold.map (h : K.IsSingularManifold) {f : V → W}
    (hf : Function.Injective f) : (K.map f).IsSingularManifold := by
  obtain ⟨hfin, hcard, hedge, htri⟩ := h
  refine ⟨hfin.image _, ?_, ?_, ?_⟩
  · rintro s ⟨s', hs', rfl⟩
    exact Finset.card_image_le.trans (hcard s' hs')
  · rintro s ⟨s', hs', rfl⟩ h2
    rw [Finset.card_image_of_injective _ hf] at h2
    rw [link_map K hf]
    exact (hedge s' hs' h2).map hf
  · rintro s ⟨s', hs', rfl⟩ h3
    rw [Finset.card_image_of_injective _ hf] at h3
    rw [link_map K hf]
    exact (htri s' hs' h3).map hf

/-- The union of two singular manifolds that have no edge in common is a singular manifold.
This covers disjoint unions and unions along a set of vertices, whose common vertices are
singular points. -/
theorem IsSingularManifold.sup (hK : K.IsSingularManifold) (hL : L.IsSingularManifold)
    (h : ∀ s ∈ K.faces, s ∈ L.faces → s.card ≤ 1) : (K ⊔ L).IsSingularManifold := by
  have key : ∀ s ∈ (K ⊔ L).faces, 2 ≤ s.card →
      (s ∈ K.faces ∧ (K ⊔ L).link s = K.link s) ∨ (s ∈ L.faces ∧ (K ⊔ L).link s = L.link s) := by
    intro s hs h2
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    rcases hs with hs | hs
    · refine Or.inl ⟨hs, link_sup_of_not_mem hne fun hs' => ?_⟩
      have := h s hs hs'
      omega
    · refine Or.inr ⟨hs, ?_⟩
      rw [sup_comm]
      refine link_sup_of_not_mem hne fun hs' => ?_
      have := h s hs' hs
      omega
  refine ⟨hK.1.union hL.1, ?_, ?_, ?_⟩
  · rintro s (hs | hs)
    · exact hK.2.1 s hs
    · exact hL.2.1 s hs
  · intro s hs h2
    rcases key s hs (by omega) with ⟨hs', e⟩ | ⟨hs', e⟩
    · rw [e]
      exact hK.2.2.1 s hs' h2
    · rw [e]
      exact hL.2.2.1 s hs' h2
  · intro s hs h3
    rcases key s hs (by omega) with ⟨hs', e⟩ | ⟨hs', e⟩
    · rw [e]
      exact hK.2.2.2 s hs' h3
    · rw [e]
      exact hL.2.2.2 s hs' h3

/-- In a singular manifold each triangle is a face of exactly two tetrahedra: there are exactly
two vertices that span a face together with the triangle. -/
theorem IsSingularManifold.exists_two_tetrahedra (h : K.IsSingularManifold) (hs : s ∈ K.faces)
    (h3 : s.card = 3) :
    ∃ a b : V, a ≠ b ∧ ∀ x : V, (x ∉ s ∧ insert x s ∈ K.faces) ↔ (x = a ∨ x = b) := by
  obtain ⟨a, b, hab, hfaces⟩ := isTwoPoints_iff.mp (h.2.2.2 s hs h3)
  refine ⟨a, b, hab, fun x => ?_⟩
  rw [← mem_vertices_link]
  change {x} ∈ (K.link s).faces ↔ _
  rw [hfaces, Finset.singleton_inj, Finset.singleton_inj]

/-- In a singular manifold the set of tetrahedra containing a given triangle has exactly two
elements. -/
theorem IsSingularManifold.ncard_tetrahedra (h : K.IsSingularManifold) (hs : s ∈ K.faces)
    (h3 : s.card = 3) : {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = 4}.ncard = 2 := by
  obtain ⟨a, b, hab, hx⟩ := h.exists_two_tetrahedra hs h3
  have ha := (hx a).mpr (Or.inl rfl)
  have hb := (hx b).mpr (Or.inr rfl)
  have hset : {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = 4} = {insert a s, insert b s} := by
    ext t
    constructor
    · rintro ⟨ht, hst, h4⟩
      have hdiff : (t \ s).card = 1 := by
        rw [Finset.card_sdiff_of_subset hst, h4, h3]
      obtain ⟨x, hxt⟩ := Finset.card_eq_one.mp hdiff
      have hxmem : x ∈ t \ s := by rw [hxt]; exact Finset.mem_singleton_self x
      have htx : t = insert x s := by
        rw [← Finset.sdiff_union_of_subset hst, hxt, Finset.singleton_union]
      rcases (hx x).mp ⟨(Finset.mem_sdiff.mp hxmem).2, htx ▸ ht⟩ with rfl | rfl
      · exact Or.inl htx
      · exact Or.inr htx
    · rintro (rfl | rfl)
      · exact ⟨ha.2, Finset.subset_insert _ _, by rw [Finset.card_insert_of_notMem ha.1, h3]⟩
      · exact ⟨hb.2, Finset.subset_insert _ _, by rw [Finset.card_insert_of_notMem hb.1, h3]⟩
  rw [hset]
  refine Set.ncard_pair fun hEq => hab ?_
  have : a ∈ insert b s := hEq ▸ Finset.mem_insert_self a s
  rcases Finset.mem_insert.mp this with h' | h'
  · exact h'
  · exact absurd h' ha.1

/-- In a singular manifold each edge is a face of a tetrahedron. -/
theorem IsSingularManifold.exists_tetrahedron (h : K.IsSingularManifold) (hs : s ∈ K.faces)
    (h2 : s.card = 2) : ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4 := by
  obtain ⟨e, he, hecard⟩ := (h.2.2.1 s hs h2).exists_edge
  refine ⟨e ∪ s, he.2.2, Finset.subset_union_right, ?_⟩
  rw [Finset.card_union_of_disjoint he.2.1, hecard, h2]

/-- In a singular manifold each edge is a face of at least three triangles: there are three
distinct vertices that span a face together with the edge. -/
theorem IsSingularManifold.exists_three_triangles (h : K.IsSingularManifold) (hs : s ∈ K.faces)
    (h2 : s.card = 2) :
    ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (x ∉ s ∧ insert x s ∈ K.faces) ∧
      (y ∉ s ∧ insert y s ∈ K.faces) ∧ (z ∉ s ∧ insert z s ∈ K.faces) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz⟩ := (h.2.2.1 s hs h2).exists_three_vertices
  exact ⟨x, y, z, hxy, hxz, hyz, mem_vertices_link.mp hx, mem_vertices_link.mp hy,
    mem_vertices_link.mp hz⟩

/-- In a singular manifold the link of a vertex `v` is a closed surface: in it, the link of each
vertex is a circle and the link of each edge consists of two points. -/
theorem IsSingularManifold.link_vertex (h : K.IsSingularManifold) {v : V} {e : Finset V}
    (he : e ∈ (K.link {v}).faces) :
    (e.card = 1 → ((K.link {v}).link e).IsCircle) ∧
      (e.card = 2 → ((K.link {v}).link e).IsTwoPoints) := by
  have hd : Disjoint {v} e := he.2.1.symm
  have hface : {v} ∪ e ∈ K.faces := by
    rw [Finset.union_comm]
    exact he.2.2
  have hcard : ({v} ∪ e).card = e.card + 1 := by
    rw [Finset.card_union_of_disjoint hd, Finset.card_singleton, add_comm]
  rw [link_link K hd]
  exact ⟨fun h1 => h.2.2.1 _ hface (by rw [hcard, h1]),
    fun h2 => h.2.2.2 _ hface (by rw [hcard, h2])⟩

/-- A singular manifold with an edge has a tetrahedron, so complexes of dimension one or two
with an edge are not singular manifolds. -/
theorem not_isSingularManifold_of_card_le_three (hedge : ∃ s ∈ K.faces, s.card = 2)
    (h3 : ∀ s ∈ K.faces, s.card ≤ 3) : ¬ K.IsSingularManifold := by
  intro h
  obtain ⟨s, hs, h2⟩ := hedge
  obtain ⟨t, ht, -, h4⟩ := h.exists_tetrahedron hs h2
  have := h3 t ht
  omega

/-- The full tetrahedron, the complex of all nonempty subsets of a set of four vertices, is not
a singular manifold: a triangle lies in one tetrahedron only. -/
theorem not_isSingularManifold_skeleton_of_card_eq_four [Fintype V] (hV : Fintype.card V = 4) :
    ¬ (skeleton V 3).IsSingularManifold := by
  intro h
  obtain ⟨s, -, hs3⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (n := 3) (by rw [Finset.card_univ, hV]; norm_num)
  have hs : s ∈ (skeleton V 3).faces :=
    ⟨Finset.card_pos.mp (by omega), by omega⟩
  obtain ⟨a, b, hab, hx⟩ := h.exists_two_tetrahedra hs hs3
  have ha := ((hx a).mpr (Or.inl rfl)).1
  have hb := ((hx b).mpr (Or.inr rfl)).1
  have hcard : (insert a (insert b s)).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hb, hs3]
    rw [Finset.mem_insert]
    rintro (h' | h')
    · exact hab h'
    · exact ha h'
  have := Finset.card_le_univ (insert a (insert b s))
  omega

/-- A complex with infinitely many faces is not a singular manifold. -/
theorem not_isSingularManifold_of_infinite (h : K.faces.Infinite) : ¬ K.IsSingularManifold :=
  fun hK => h hK.1

/-- A complex with a face of more than four vertices is not a singular manifold. -/
theorem not_isSingularManifold_of_four_lt_card (hs : s ∈ K.faces) (h : 4 < s.card) :
    ¬ K.IsSingularManifold := fun hK => by
  have := hK.2.1 s hs
  omega

end PreAbstractSimplicialComplex

/-! ### Orientations -/

namespace PreAbstractSimplicialComplex

open Equiv

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {K : PreAbstractSimplicialComplex V}
  {P : Set (Fin 4 → V)}

/-- The image of an injective ordering of four vertices has four elements. -/
theorem card_image_of_injective_ordering {v : Fin 4 → V} (hv : Function.Injective v) :
    (Finset.univ.image v).card = 4 := by
  rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]

/-- The standard orientation of the boundary of the 4-simplex: an ordering
`(σ 1, σ 2, σ 3, σ 4)` of a tetrahedron is positive when the permutation `σ` of the five
vertices is even. -/
theorem isOrientation_skeleton :
    (skeleton (Fin 5) 3).IsOrientation (simplexBoundaryOrientation 4) := by
  refine ⟨fun v hv => ?_, fun v hv _ π => ?_, fun v w hv _ hw _ h0 h => ?_, Set.toFinite _,
    fun _ hs => hs.2⟩
  · have hinj := injective_of_mem_simplexBoundaryOrientation hv
    exact ⟨hinj, Finset.image_nonempty.mpr Finset.univ_nonempty,
      (card_image_of_injective_ordering hinj).le⟩
  · exact comp_perm_mem_simplexBoundaryOrientation hv π
  · exact mem_simplexBoundaryOrientation_iff_notMem hv hw h0 h

/-- The boundary of the 4-simplex has exactly two orientations: the standard one and its
opposite. -/
theorem eq_or_eq_of_isOrientation_skeleton {Q : Set (Fin 4 → Fin 5)}
    (h : (skeleton (Fin 5) 3).IsOrientation Q) :
    Q = simplexBoundaryOrientation 4 ∨
      Q = {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} := by
  have hface : ∀ v : Fin 4 → Fin 5, Function.Injective v →
      Finset.univ.image v ∈ (skeleton (Fin 5) 3).faces := fun v hv =>
    ⟨Finset.image_nonempty.mpr Finset.univ_nonempty, (card_image_of_injective_ordering hv).le⟩
  have hinj : ∀ σ : Perm (Fin 5), Function.Injective ((σ : Fin 5 → Fin 5) ∘ Fin.succ) :=
    fun σ => σ.injective.comp (Fin.succ_injective 4)
  have h1 : ∀ (σ : Perm (Fin 5)) (π : Perm (Fin 4)),
      ((σ * Perm.decomposeFin.symm (0, π) : Perm (Fin 5)) : Fin 5 → Fin 5) ∘ Fin.succ ∈ Q ↔
        ((σ : Fin 5 → Fin 5) ∘ Fin.succ ∈ Q ↔ Perm.sign π = 1) := by
    intro σ π
    rw [← comp_succ_comp_perm]
    exact h.2.1 _ (hinj σ) (hface _ (hinj σ)) π
  have h2 : ∀ σ : Perm (Fin 5),
      ((σ * swap 0 1 : Perm (Fin 5)) : Fin 5 → Fin 5) ∘ Fin.succ ∈ Q ↔
        (σ : Fin 5 → Fin 5) ∘ Fin.succ ∉ Q := by
    intro σ
    have key := h.2.2.1 ((σ : Fin 5 → Fin 5) ∘ Fin.succ)
      (((σ * swap 0 1 : Perm (Fin 5)) : Fin 5 → Fin 5) ∘ Fin.succ) (hinj σ) (hface _ (hinj σ))
      (hinj _) (hface _ (hinj _)) (by simp) (fun i hi => by
        have h1 : i.succ ≠ 0 := Fin.succ_ne_zero i
        have h2 : i.succ ≠ 1 := by
          rw [← Fin.succ_zero_eq_one]
          exact fun h' => hi (Fin.succ_injective _ h')
        simp [swap_apply_of_ne_of_ne h1 h2])
    exact ⟨fun hw hv => key.mp hv hw, fun hv => by_contra fun hw => hv (key.mpr hw)⟩
  have hswap : ∀ x y : Fin 5, x ≠ y → ∀ σ : Perm (Fin 5),
      ((σ * swap x y : Perm (Fin 5)) : Fin 5 → Fin 5) ∘ Fin.succ ∈ Q ↔
        (σ : Fin 5 → Fin 5) ∘ Fin.succ ∉ Q := by
    have hzero : ∀ (b : Fin 4) (σ : Perm (Fin 5)),
        ((σ * swap 0 b.succ : Perm (Fin 5)) : Fin 5 → Fin 5) ∘ Fin.succ ∈ Q ↔
          (σ : Fin 5 → Fin 5) ∘ Fin.succ ∉ Q := by
      intro b σ
      have e : σ * swap 0 b.succ * Perm.decomposeFin.symm ((0 : Fin 5), swap 0 b) =
          σ * Perm.decomposeFin.symm ((0 : Fin 5), swap 0 b) * swap 0 1 := by
        rw [mul_assoc, mul_assoc, mul_swap_eq_swap_mul]
        congr 2
      have k1 := h1 (σ * swap 0 b.succ) (swap 0 b)
      have k2 := h1 σ (swap 0 b)
      have k3 := h2 (σ * Perm.decomposeFin.symm ((0 : Fin 5), swap 0 b))
      rw [e] at k1
      have key : ∀ p q r t s : Prop, (r ↔ (p ↔ s)) → (t ↔ (q ↔ s)) → (r ↔ ¬ t) → (p ↔ ¬ q) := by
        intro p q r t s k1 k2 k3
        by_cases hs : s
        · have hr : r ↔ p := k1.trans (iff_true_right hs)
          have ht : t ↔ q := k2.trans (iff_true_right hs)
          exact ⟨fun hp hq => k3.mp (hr.mpr hp) (ht.mpr hq),
            fun hq => hr.mp (k3.mpr fun ht' => hq (ht.mp ht'))⟩
        · have hr : r ↔ ¬ p := k1.trans (iff_false_right hs)
          have ht : t ↔ ¬ q := k2.trans (iff_false_right hs)
          exact ⟨fun hp => by_contra fun hnq => hr.mp (k3.mpr fun ht' => hnq (ht.mp ht')) hp,
            fun hnq => by_contra fun hp => k3.mp (hr.mpr hp) (ht.mpr hnq)⟩
      exact key _ _ _ _ _ k1 k2 k3
    intro x y hxy σ
    induction x using Fin.cases with
    | zero =>
      induction y using Fin.cases with
      | zero => exact absurd rfl hxy
      | succ b => exact hzero b σ
    | succ a =>
      induction y using Fin.cases with
      | zero =>
        rw [swap_comm]
        exact hzero a σ
      | succ b =>
        have hab : a ≠ b := fun h' => hxy (by rw [h'])
        rw [← decomposeFin_symm_zero_swap, h1, Perm.sign_swap hab]
        simp
  have hall : ∀ τ σ : Perm (Fin 5), ((σ * τ : Perm (Fin 5)) : Fin 5 → Fin 5) ∘ Fin.succ ∈ Q ↔
      ((σ : Fin 5 → Fin 5) ∘ Fin.succ ∈ Q ↔ Perm.sign τ = 1) := by
    intro τ
    induction τ using Perm.swap_induction_on' with
    | one => intro σ; simp
    | mul_swap f x y hxy ih =>
      intro σ
      rw [← mul_assoc, hswap x y hxy, ih, Perm.sign_mul, Perm.sign_swap hxy]
      rcases Int.units_eq_one_or (Perm.sign f) with hf | hf <;> simp [hf]
  have hQ : ∀ σ : Perm (Fin 5), (σ : Fin 5 → Fin 5) ∘ Fin.succ ∈ Q ↔
      (((1 : Perm (Fin 5)) : Fin 5 → Fin 5) ∘ Fin.succ ∈ Q ↔ Perm.sign σ = 1) := fun σ => by
    have := hall σ 1
    rwa [one_mul] at this
  by_cases h0 : ((1 : Perm (Fin 5)) : Fin 5 → Fin 5) ∘ Fin.succ ∈ Q
  · left
    ext v
    constructor
    · intro hv
      obtain ⟨σ, rfl⟩ := Fin.exists_perm_comp_succ_eq (h.1 v hv).1
      rw [comp_succ_mem_simplexBoundaryOrientation]
      exact ((hQ σ).mp hv).mp h0
    · rintro ⟨σ, hσ, rfl⟩
      exact (hQ σ).mpr (iff_of_true h0 hσ)
  · right
    ext v
    constructor
    · intro hv
      obtain ⟨σ, rfl⟩ := Fin.exists_perm_comp_succ_eq (h.1 v hv).1
      refine ⟨hinj σ, ?_⟩
      rw [comp_succ_mem_simplexBoundaryOrientation]
      exact fun hσ => h0 (((hQ σ).mp hv).mpr hσ)
    · rintro ⟨hv, hnot⟩
      obtain ⟨σ, rfl⟩ := Fin.exists_perm_comp_succ_eq hv
      rw [comp_succ_mem_simplexBoundaryOrientation] at hnot
      exact (hQ σ).mpr (iff_of_false h0 hnot)

/-- An odd permutation of an ordered tetrahedron changes its sign, an even one keeps it. -/
theorem IsOrientation.comp_perm_mem_iff (h : K.IsOrientation P) {v : Fin 4 → V}
    (hv : Function.Injective v) (hf : Finset.univ.image v ∈ K.faces) (π : Perm (Fin 4)) :
    v ∘ π ∈ P ↔ (v ∈ P ↔ Perm.sign π = 1) :=
  h.2.1 v hv hf π

/-- Of the orderings of a tetrahedron, the positive ones are those obtained from one of them by
the permutations of one sign. -/
theorem IsOrientation.exists_sign (h : K.IsOrientation P) {v : Fin 4 → V}
    (hv : Function.Injective v) (hf : Finset.univ.image v ∈ K.faces) :
    ∃ ε : ℤˣ, ∀ π : Perm (Fin 4), v ∘ π ∈ P ↔ Perm.sign π = ε := by
  by_cases hvP : v ∈ P
  · exact ⟨1, fun π => by rw [h.comp_perm_mem_iff hv hf]; simp [hvP]⟩
  · refine ⟨-1, fun π => ?_⟩
    rw [h.comp_perm_mem_iff hv hf]
    rcases Int.units_eq_one_or (Perm.sign π) with h1 | h1 <;> simp [hvP, h1]

/-- Exchanging two entries of an ordered tetrahedron changes its sign. -/
theorem IsOrientation.comp_swap_mem_iff (h : K.IsOrientation P) {v : Fin 4 → V}
    (hv : Function.Injective v) (hf : Finset.univ.image v ∈ K.faces) {i j : Fin 4}
    (hij : i ≠ j) : v ∘ swap i j ∈ P ↔ v ∉ P := by
  rw [h.comp_perm_mem_iff hv hf, Perm.sign_swap hij]
  simp

/-- The image of an ordering does not change when its entries are permuted. -/
theorem image_comp_perm (v : Fin 4 → V) (π : Perm (Fin 4)) :
    Finset.univ.image (v ∘ π) = Finset.univ.image v := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨π i, hi⟩, fun ⟨i, hi⟩ => ⟨π.symm i, by simpa using hi⟩⟩

/-- Two ordered tetrahedra that differ in one entry only, at any position, have opposite signs:
the two tetrahedra on either side of a triangle induce opposite orientations on it. -/
theorem IsOrientation.mem_iff_notMem_of_eq_off (h : K.IsOrientation P) {v w : Fin 4 → V}
    (hv : Function.Injective v) (hvf : Finset.univ.image v ∈ K.faces)
    (hw : Function.Injective w) (hwf : Finset.univ.image w ∈ K.faces) (i : Fin 4)
    (hi : v i ≠ w i) (hoff : ∀ j : Fin 4, j ≠ i → v j = w j) : v ∈ P ↔ w ∉ P := by
  by_cases hi0 : i = 0
  · subst hi0
    exact h.2.2.1 v w hv hvf hw hwf hi hoff
  · have hv' : Function.Injective (v ∘ swap 0 i) := hv.comp (swap 0 i).injective
    have hw' : Function.Injective (w ∘ swap 0 i) := hw.comp (swap 0 i).injective
    have key := h.2.2.1 (v ∘ swap 0 i) (w ∘ swap 0 i) hv'
      (by rw [image_comp_perm]; exact hvf) hw' (by rw [image_comp_perm]; exact hwf)
      (by simpa using hi) (fun j hj => by
        by_cases hji : j = i
        · subst hji
          simpa using hoff 0 (Ne.symm hi0)
        · simpa [swap_apply_of_ne_of_ne hj hji] using hoff j hji)
    rw [h.comp_swap_mem_iff hv hvf (Ne.symm hi0), h.comp_swap_mem_iff hw hwf (Ne.symm hi0)] at key
    tauto

/-- The opposite of an orientation, made of the orderings of tetrahedra that are not positive,
is an orientation. -/
theorem IsOrientation.opposite (h : K.IsOrientation P) :
    K.IsOrientation {v | Function.Injective v ∧ Finset.univ.image v ∈ K.faces ∧ v ∉ P} := by
  refine ⟨fun v hv => ⟨hv.1, hv.2.1⟩, fun v hv hf π => ?_, fun v w hv hvf hw hwf h0 hoff => ?_,
    h.2.2.2⟩
  · have h1 := h.comp_perm_mem_iff hv hf π
    have hinj : Function.Injective (v ∘ π) := hv.comp π.injective
    have himg : Finset.univ.image (v ∘ π) ∈ K.faces := by rw [image_comp_perm]; exact hf
    change (Function.Injective (v ∘ π) ∧ Finset.univ.image (v ∘ π) ∈ K.faces ∧ v ∘ π ∉ P) ↔
      ((Function.Injective v ∧ Finset.univ.image v ∈ K.faces ∧ v ∉ P) ↔ _)
    tauto
  · have h1 := h.2.2.1 v w hv hvf hw hwf h0 hoff
    change (Function.Injective v ∧ Finset.univ.image v ∈ K.faces ∧ v ∉ P) ↔
      ¬ (Function.Injective w ∧ Finset.univ.image w ∈ K.faces ∧ w ∉ P)
    tauto

/-- The empty set of orderings is an orientation exactly of the finite complexes of dimension
at most two. -/
theorem isOrientation_empty_iff :
    K.IsOrientation (∅ : Set (Fin 4 → V)) ↔ K.faces.Finite ∧ ∀ s ∈ K.faces, s.card < 4 := by
  constructor
  · intro h
    refine ⟨h.2.2.2.1, fun s hs => lt_of_le_of_ne (h.2.2.2.2 s hs) fun h4 => ?_⟩
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp h4
    have hv : Function.Injective ![a, b, c, d] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | simp_all
    have himg : Finset.univ.image ![a, b, c, d] = {a, b, c, d} := by
      ext x
      simp [Fin.exists_fin_succ, eq_comm]
    have := h.comp_swap_mem_iff hv (himg ▸ hs) (i := 0) (j := 1) (by decide)
    simp at this
  · rintro ⟨hfin, h⟩
    refine ⟨fun v hv => absurd hv (Set.notMem_empty v), fun v hv hf π => ?_,
      fun v w hv hf _ _ _ _ => ?_, hfin, fun s hs => (h s hs).le⟩
    · exact absurd (card_image_of_injective_ordering hv) (h _ hf).ne
    · exact absurd (card_image_of_injective_ordering hv) (h _ hf).ne

/-- The set of all orderings of the tetrahedra of a complex is not an orientation, as soon as
there is a tetrahedron. -/
theorem not_isOrientation_setOf_injective (hK : ∃ s ∈ K.faces, s.card = 4) :
    ¬ K.IsOrientation {v | Function.Injective v ∧ Finset.univ.image v ∈ K.faces} := by
  intro h
  obtain ⟨s, hs, h4⟩ := hK
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp h4
  have hv : Function.Injective ![a, b, c, d] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | simp_all
  have himg : Finset.univ.image ![a, b, c, d] = {a, b, c, d} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  have hf : Finset.univ.image ![a, b, c, d] ∈ K.faces := himg ▸ hs
  have key := h.comp_swap_mem_iff hv hf (i := 0) (j := 1) (by decide)
  have h1 : ![a, b, c, d] ∘ swap (0 : Fin 4) 1 ∈
      {v | Function.Injective v ∧ Finset.univ.image v ∈ K.faces} :=
    ⟨hv.comp (swap (0 : Fin 4) 1).injective, by rw [image_comp_perm]; exact hf⟩
  exact key.mp h1 ⟨hv, hf⟩

/-- An injective renaming of the vertices carries orientations to orientations. -/
theorem IsOrientation.map (h : K.IsOrientation P) {f : V → W} (hf : Function.Injective f) :
    (K.map f).IsOrientation ((fun v => f ∘ v) '' P) := by
  have hmem : ∀ v : Fin 4 → V, f ∘ v ∈ (fun v => f ∘ v) '' P ↔ v ∈ P := fun v =>
    ⟨fun ⟨v', hv', e⟩ => (hf.comp_left e) ▸ hv', fun hv => ⟨v, hv, rfl⟩⟩
  have hlift : ∀ w : Fin 4 → W, Finset.univ.image w ∈ (K.map f).faces →
      ∃ v : Fin 4 → V, f ∘ v = w ∧ Finset.univ.image v ∈ K.faces := by
    rintro w ⟨s, hs, e⟩
    replace e : s.image f = Finset.univ.image w := e
    have hw : ∀ i, ∃ x ∈ s, f x = w i := fun i => by
      have : w i ∈ s.image f := by rw [e]; exact Finset.mem_image_of_mem w (Finset.mem_univ i)
      simpa using this
    choose v hvs hv using hw
    refine ⟨v, funext hv, ?_⟩
    have himg : (Finset.univ.image v).image f = s.image f := by
      rw [Finset.image_image, e]
      congr 1
      exact funext hv
    rw [Finset.image_injective hf himg]
    exact hs
  have himage : ∀ v : Fin 4 → V, Finset.univ.image (f ∘ v) = (Finset.univ.image v).image f :=
    fun v => (Finset.image_image).symm
  refine ⟨?_, ?_, ?_, h.2.2.2.1.image _, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨hf.comp (h.1 v hv).1, ?_⟩
    rw [himage]
    exact (image_mem_faces_map hf).mpr (h.1 v hv).2
  · intro w hw hwf π
    obtain ⟨v, rfl, hvf⟩ := hlift w hwf
    have hv : Function.Injective v := fun i j hij => hw (by simp [hij])
    rw [Function.comp_assoc, hmem, hmem]
    exact h.2.1 v hv hvf π
  · intro w w' hw hwf hw' hwf' h0 hoff
    obtain ⟨v, rfl, hvf⟩ := hlift w hwf
    obtain ⟨v', rfl, hvf'⟩ := hlift w' hwf'
    have hv : Function.Injective v := fun i j hij => hw (by simp [hij])
    have hv' : Function.Injective v' := fun i j hij => hw' (by simp [hij])
    rw [hmem, hmem]
    exact h.2.2.1 v v' hv hvf hv' hvf' (fun e => h0 (by simp [e]))
      (fun i hi => hf (by simpa using hoff i hi))
  · rintro _ ⟨s, hs, rfl⟩
    exact Finset.card_image_le.trans (h.2.2.2.2 s hs)

end PreAbstractSimplicialComplex

/-! ### The Euler number -/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- The faces of the link of a vertex `v`: the faces `t` without `v` for which `t` together
with `v` is a face. -/
theorem mem_faces_link_singleton {v : V} {t : Finset V} :
    t ∈ (K.link {v}).faces ↔ t ∈ K.faces ∧ v ∉ t ∧ insert v t ∈ K.faces := by
  rw [mem_faces_link, Finset.disjoint_singleton_right, Finset.union_comm, ← Finset.insert_eq]
  constructor
  · rintro ⟨hne, hv, h⟩
    exact ⟨(K.isRelLowerSet_faces h).2 (Finset.subset_insert _ _) hne, hv, h⟩
  · rintro ⟨ht, hv, h⟩
    exact ⟨(K.isRelLowerSet_faces ht).1, hv, h⟩

/-- Double counting of the pairs of a face with at least two vertices and one of its vertices:
the alternating sums over the faces of the links of the vertices add up to minus the sum of
`s.card * (-1) ^ (s.card + 1)` over the faces `s` with at least two vertices.  Here `F` is a
finite family of nonempty sets closed under passing to nonempty subsets. -/
theorem sum_sum_link_eq (F : Finset (Finset V)) (hne : ∀ s ∈ F, s.Nonempty)
    (hdown : ∀ s ∈ F, ∀ t ⊆ s, t.Nonempty → t ∈ F) :
    ∑ v ∈ F.biUnion id, ∑ t ∈ F with v ∉ t ∧ insert v t ∈ F, (-1 : ℤ) ^ (t.card + 1) =
      -∑ s ∈ F with 2 ≤ s.card, (s.card : ℤ) * (-1 : ℤ) ^ (s.card + 1) := by
  have h1 : ∀ v ∈ F.biUnion id,
      ∑ t ∈ F with v ∉ t ∧ insert v t ∈ F, (-1 : ℤ) ^ (t.card + 1) =
        ∑ s ∈ F with v ∈ s ∧ 2 ≤ s.card, -(-1 : ℤ) ^ (s.card + 1) := by
    intro v _
    refine Finset.sum_nbij' (fun t => insert v t) (fun s => s.erase v) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨htF, hvt, hins⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨hins, Finset.mem_insert_self v t, ?_⟩
      rw [Finset.card_insert_of_notMem hvt]
      have := (hne t htF).card_pos
      omega
    · intro s hs
      obtain ⟨hsF, hvs, h2⟩ := Finset.mem_filter.mp hs
      have hcard : (s.erase v).card = s.card - 1 := Finset.card_erase_of_mem hvs
      refine Finset.mem_filter.mpr ⟨hdown s hsF _ (Finset.erase_subset v s) ?_,
        Finset.notMem_erase v s, ?_⟩
      · exact Finset.card_pos.mp (by omega)
      · rwa [Finset.insert_erase hvs]
    · intro t ht
      exact Finset.erase_insert (Finset.mem_filter.mp ht).2.1
    · intro s hs
      exact Finset.insert_erase (Finset.mem_filter.mp hs).2.1
    · intro t ht
      rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp ht).2.1,
        pow_succ (-1 : ℤ) (t.card + 1)]
      ring
  rw [Finset.sum_congr rfl h1]
  have h2 : ∑ v ∈ F.biUnion id, ∑ s ∈ F with v ∈ s ∧ 2 ≤ s.card, -(-1 : ℤ) ^ (s.card + 1) =
      ∑ s ∈ F with 2 ≤ s.card, ∑ v ∈ F.biUnion id with v ∈ s, -(-1 : ℤ) ^ (s.card + 1) := by
    refine Finset.sum_comm' fun v s => ?_
    simp only [Finset.mem_filter]
    tauto
  rw [h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsF := (Finset.mem_filter.mp hs).1
  have hfil : (F.biUnion id).filter (fun v => v ∈ s) = s := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_biUnion, id]
    exact ⟨fun h => h.2, fun h => ⟨⟨s, hsF, h⟩, h⟩⟩
  rw [hfil, Finset.sum_const, nsmul_eq_mul]
  ring

omit [DecidableEq V] in
/-- The alternating sum over a finite family of sets with one to four elements, counted twice,
minus the sum of `s.card * (-1) ^ (s.card + 1)` over the sets with at least two elements, in
terms of the numbers of sets with one, three and four elements. -/
theorem two_mul_sum_sub_sum_eq (F : Finset (Finset V)) (hne : ∀ s ∈ F, s.Nonempty)
    (h4 : ∀ s ∈ F, s.card ≤ 4) :
    2 * ∑ s ∈ F, (-1 : ℤ) ^ (s.card + 1) -
        ∑ s ∈ F with 2 ≤ s.card, (s.card : ℤ) * (-1 : ℤ) ^ (s.card + 1) =
      2 * (F.filter fun s => s.card = 1).card - (F.filter fun s => s.card = 3).card +
        2 * (F.filter fun s => s.card = 4).card := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have key : ∀ s ∈ F, 2 * (-1 : ℤ) ^ (s.card + 1) -
      (if 2 ≤ s.card then (s.card : ℤ) * (-1 : ℤ) ^ (s.card + 1) else 0) =
        (if s.card = 1 then 2 else 0) - (if s.card = 3 then 1 else 0) +
          (if s.card = 4 then 2 else 0) := by
    intro s hs
    have h1 := (hne s hs).card_pos
    have h2 := h4 s hs
    generalize s.card = n at h1 h2 ⊢
    obtain rfl | rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    all_goals norm_num
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- In a singular manifold there are twice as many triangles as tetrahedra: each triangle lies
in two tetrahedra and each tetrahedron has four triangles. -/
theorem IsSingularManifold.card_triangles (h : K.IsSingularManifold) :
    (h.1.toFinset.filter fun s => s.card = 3).card =
      2 * (h.1.toFinset.filter fun s => s.card = 4).card := by
  classical
  set F := h.1.toFinset with hF
  have hmem : ∀ s, s ∈ F ↔ s ∈ K.faces := fun s => Set.Finite.mem_toFinset h.1
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := F.filter fun s => s.card = 3) (t := F.filter fun s => s.card = 4)
    (fun s t : Finset V => s ⊆ t)
  have hl : ∀ s ∈ F.filter fun s => s.card = 3,
      ((F.filter fun s => s.card = 4).bipartiteAbove (fun s t : Finset V => s ⊆ t) s).card = 2 := by
    intro s hs
    obtain ⟨hsF, h3⟩ := Finset.mem_filter.mp hs
    rw [← h.ncard_tetrahedra ((hmem s).mp hsF) h3, ← Set.ncard_coe_finset]
    congr 1
    ext t
    simp only [Finset.bipartiteAbove, Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq, hmem]
    tauto
  have hr : ∀ t ∈ F.filter fun s => s.card = 4,
      ((F.filter fun s => s.card = 3).bipartiteBelow (fun s t : Finset V => s ⊆ t) t).card = 4 := by
    intro t ht
    obtain ⟨htF, h4⟩ := Finset.mem_filter.mp ht
    have : (F.filter fun s => s.card = 3).bipartiteBelow (fun s t : Finset V => s ⊆ t) t =
        t.powersetCard 3 := by
      ext s
      simp only [Finset.bipartiteBelow, Finset.mem_filter, Finset.mem_powersetCard, hmem]
      constructor
      · rintro ⟨⟨-, h3⟩, hst⟩
        exact ⟨hst, h3⟩
      · rintro ⟨hst, h3⟩
        refine ⟨⟨(K.isRelLowerSet_faces ((hmem t).mp htF)).2 hst ?_, h3⟩, hst⟩
        exact Finset.card_pos.mp (by omega)
    rw [this, Finset.card_powersetCard, h4]
    rfl
  rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hr, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul] at hdc
  omega

/-- In a singular manifold there are twice as many triangles as tetrahedra. -/
theorem IsSingularManifold.ncard_triangles (h : K.IsSingularManifold) :
    {s | s ∈ K.faces ∧ s.card = 3}.ncard = 2 * {s | s ∈ K.faces ∧ s.card = 4}.ncard := by
  have hset : ∀ n : ℕ, {s | s ∈ K.faces ∧ s.card = n} =
      ↑(h.1.toFinset.filter fun s => s.card = n) := fun n => by
    ext s
    simp
  rw [hset 3, hset 4, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact h.card_triangles

/-- The Euler number of a singular manifold and the Euler numbers of its vertex links: twice the
alternating sum over the faces of the complex and the alternating sums over the faces of the
links of its vertices add up to twice the number of vertices. -/
theorem IsSingularManifold.two_mul_euler_add_sum_link (h : K.IsSingularManifold) :
    2 * ∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card + 1) +
        ∑ᶠ v ∈ K.vertices, ∑ᶠ t ∈ (K.link {v}).faces, (-1 : ℤ) ^ (t.card + 1) =
      2 * (K.vertices.ncard : ℤ) := by
  classical
  set F := h.1.toFinset with hF
  have hmem : ∀ s, s ∈ F ↔ s ∈ K.faces := fun s => Set.Finite.mem_toFinset h.1
  have hne : ∀ s ∈ F, s.Nonempty := fun s hs => (K.isRelLowerSet_faces ((hmem s).mp hs)).1
  have hdown : ∀ s ∈ F, ∀ t ⊆ s, t.Nonempty → t ∈ F := fun s hs t hts ht =>
    (hmem t).mpr ((K.isRelLowerSet_faces ((hmem s).mp hs)).2 hts ht)
  have h4 : ∀ s ∈ F, s.card ≤ 4 := fun s hs => h.2.1 s ((hmem s).mp hs)
  have hverts : K.vertices = ↑(F.biUnion id) := by
    ext v
    simp only [Finset.coe_biUnion, Set.mem_iUnion, id, Finset.mem_coe, exists_prop]
    constructor
    · intro hv
      exact ⟨{v}, (hmem _).mpr hv, Finset.mem_singleton_self v⟩
    · rintro ⟨s, hs, hvs⟩
      exact (K.isRelLowerSet_faces ((hmem s).mp hs)).2 (Finset.singleton_subset_iff.mpr hvs)
        (Finset.singleton_nonempty v)
  have hlink : ∀ v : V, (K.link {v}).faces = ↑(F.filter fun t => v ∉ t ∧ insert v t ∈ F) := by
    intro v
    ext t
    rw [mem_faces_link_singleton]
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, hmem]
  have hcard1 : (F.filter fun s => s.card = 1).card = (F.biUnion id).card := by
    rw [← Finset.card_image_of_injective (F.biUnion id) Finset.singleton_injective]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_biUnion, id]
    constructor
    · rintro ⟨hs, h1⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨v, ⟨{v}, hs, Finset.mem_singleton_self v⟩, rfl⟩
    · rintro ⟨v, ⟨u, hu, hvu⟩, rfl⟩
      exact ⟨hdown u hu _ (Finset.singleton_subset_iff.mpr hvu) (Finset.singleton_nonempty v),
        Finset.card_singleton v⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ h.1, hverts, finsum_mem_coe_finset,
    Set.ncard_coe_finset]
  simp only [hlink, finsum_mem_coe_finset]
  rw [sum_sum_link_eq F hne hdown, ← sub_eq_add_neg, two_mul_sum_sub_sum_eq F hne h4,
    h.card_triangles, hcard1]
  push_cast
  ring

/-- A singular manifold in which the alternating sum over the faces of the link of every vertex
is two has alternating sum zero. -/
theorem IsSingularManifold.euler_eq_zero (h : K.IsSingularManifold)
    (hv : ∀ v ∈ K.vertices, ∑ᶠ t ∈ (K.link {v}).faces, (-1 : ℤ) ^ (t.card + 1) = 2) :
    ∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card + 1) = 0 := by
  have hfin : K.vertices.Finite := by
    refine Set.Finite.of_finite_image (f := fun v : V => ({v} : Finset V)) (h.1.subset ?_)
      (Finset.singleton_injective.injOn)
    rintro _ ⟨v, hv, rfl⟩
    exact hv
  have key := h.two_mul_euler_add_sum_link
  rw [finsum_mem_congr rfl hv, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const,
    ← Set.ncard_eq_toFinset_card K.vertices hfin, nsmul_eq_mul] at key
  omega

omit [DecidableEq V] in
/-- The alternating sum over the faces is not changed by an injective renaming of the
vertices. -/
theorem finsum_faces_map {W : Type*} [DecidableEq W] (K : PreAbstractSimplicialComplex V)
    {f : V → W} (hf : Function.Injective f) :
    ∑ᶠ t ∈ (K.map f).faces, (-1 : ℤ) ^ (t.card + 1) =
      ∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card + 1) := by
  have himg : (K.map f).faces = (fun s : Finset V => s.image f) '' K.faces := by
    ext t
    rw [mem_faces_map]
    rfl
  rw [himg, finsum_mem_image (Finset.image_injective hf).injOn]
  exact finsum_mem_congr rfl fun s _ => by rw [Finset.card_image_of_injective s hf]

omit [DecidableEq V] in
/-- Inclusion and exclusion for the alternating sum over the faces of two complexes. -/
theorem finsum_faces_sup_add_inf (K L : PreAbstractSimplicialComplex V) (hK : K.faces.Finite)
    (hL : L.faces.Finite) :
    ∑ᶠ t ∈ (K ⊔ L).faces, (-1 : ℤ) ^ (t.card + 1) +
        ∑ᶠ t ∈ (K ⊓ L).faces, (-1 : ℤ) ^ (t.card + 1) =
      ∑ᶠ t ∈ K.faces, (-1 : ℤ) ^ (t.card + 1) + ∑ᶠ t ∈ L.faces, (-1 : ℤ) ^ (t.card + 1) :=
  finsum_mem_union_inter hK hL

omit [DecidableEq V] in
/-- The alternating sum over the faces of a complex on a finite vertex set whose faces are given
by a decidable condition. -/
theorem finsum_faces_eq_sum [Fintype V] (K : PreAbstractSimplicialComplex V)
    (p : Finset V → Prop) [DecidablePred p] (hp : ∀ t, t ∈ K.faces ↔ p t) :
    ∑ᶠ t ∈ K.faces, (-1 : ℤ) ^ (t.card + 1) =
      ∑ t ∈ Finset.univ.filter p, (-1 : ℤ) ^ (t.card + 1) := by
  have : K.faces = ↑(Finset.univ.filter p) := by
    ext t
    simp [hp]
  rw [this, finsum_mem_coe_finset]

end PreAbstractSimplicialComplex
