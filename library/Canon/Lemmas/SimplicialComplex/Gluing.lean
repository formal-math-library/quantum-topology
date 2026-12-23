/-
Singular 3-manifolds as the complexes glued from tetrahedra along their triangles.
-/
import Canon.Lemmas.SimplicialComplex.Circle
import Canon.Lemmas.SimplicialComplex.SurfaceEuler

/-!
# Singular manifolds are glued from tetrahedra

A singular 3-manifold is defined by its links: the link of an edge is a circle and the link of a
triangle is two points. This file proves that, among finite complexes, the singular manifolds
whose vertex links are non-empty and connected are exactly the complexes glued from tetrahedra
along their triangles: every face lies on a tetrahedron, every triangle lies on exactly two
tetrahedra, and the tetrahedra round a vertex or round an edge are joined to each other through
common triangles.

The tools are a recognition of circles by their neighbours (a finite connected complex of
dimension at most one in which each vertex has exactly two neighbours is a circle: walk along
the edges until the walk closes up), and the passage between chains of faces of a link and
chains of faces of the complex round a given face.

## Main results

* `PreAbstractSimplicialComplex.isCircle_of_two_neighbours`: recognition of circles.
* `PreAbstractSimplicialComplex.reflTransGen_triangles_of_isCircle_link`: in a connected complex
  whose vertex links are circles, any two triangles are joined by a chain of triangles with
  common edges.
* `PreAbstractSimplicialComplex.glued_iff_isSingularManifold_and_link`: the characterisation of
  singular manifolds with non-empty connected vertex links as complexes glued from tetrahedra.
-/

open Finset

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- Recognition of circles: a finite non-empty complex whose faces have at most two vertices, in
which every vertex has exactly two neighbours and any two vertices are joined by a chain of
edges, is a circle. -/
theorem isCircle_of_two_neighbours {L : PreAbstractSimplicialComplex V} (hfin : L.faces.Finite)
    (hne : L.faces.Nonempty) (hcard : ∀ t ∈ L.faces, t.card ≤ 2)
    (hdeg : ∀ v, ({v} : Finset V) ∈ L.faces →
      ∃ a b : V, a ≠ b ∧ ∀ w : V, (w ≠ v ∧ ({v, w} : Finset V) ∈ L.faces) ↔ (w = a ∨ w = b))
    (hconn : ∀ a b, ({a} : Finset V) ∈ L.faces → ({b} : Finset V) ∈ L.faces →
      Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ L.faces) a b) : L.IsCircle := by
  -- adjacency
  set N : V → V → Prop := fun v w => w ≠ v ∧ ({v, w} : Finset V) ∈ L.faces with hN
  have hsymm : ∀ {v w}, N v w → N w v := fun h => ⟨h.1.symm, by
    have h2 := h.2
    rwa [pair_comm] at h2⟩
  have hvert : ∀ {v w}, N v w → ({v} : Finset V) ∈ L.faces := fun h =>
    (L.isRelLowerSet_faces h.2).2 (by simp) (singleton_nonempty _)
  -- the other neighbour
  have hother : ∀ v p, N v p → ∃ q, N v q ∧ q ≠ p ∧ ∀ w, N v w → w = p ∨ w = q := by
    intro v p hp
    obtain ⟨a, b, hab, h⟩ := hdeg v (hvert hp)
    rcases (h p).1 hp with rfl | rfl
    · exact ⟨b, (h b).2 (Or.inr rfl), hab.symm, fun w hw => (h w).1 hw⟩
    · exact ⟨a, (h a).2 (Or.inl rfl), hab, fun w hw => ((h w).1 hw).symm⟩
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨x₀, hx₀t⟩ := (L.isRelLowerSet_faces ht₀).1
  have hx₀ : ({x₀} : Finset V) ∈ L.faces :=
    (L.isRelLowerSet_faces ht₀).2 (singleton_subset_iff.2 hx₀t) (singleton_nonempty _)
  have : Nonempty V := ⟨x₀⟩
  choose! next hnext using hother
  obtain ⟨a₀, b₀, hab₀, h₀⟩ := hdeg x₀ hx₀
  -- the walk round the polygon
  let s : ℕ → V × V := fun k => Nat.rec (x₀, a₀) (fun _ p => (p.2, next p.2 p.1)) k
  let c : ℕ → V := fun k => (s k).1
  have hc0 : c 0 = x₀ := rfl
  have hc1 : c 1 = a₀ := rfl
  have hc2 : ∀ k, c (k + 2) = next (c (k + 1)) (c k) := fun k => rfl
  have hN1 : ∀ k, N (c (k + 1)) (c k) := by
    intro k
    induction k with
    | zero => exact hsymm ((h₀ a₀).2 (Or.inl rfl))
    | succ k ih => exact hsymm (hnext _ _ ih).1
  have hN2 : ∀ k, N (c k) (c (k + 1)) := fun k => hsymm (hN1 k)
  have hne2 : ∀ k, c (k + 2) ≠ c k := fun k => (hnext _ _ (hN1 k)).2.1
  have hnb : ∀ k w, N (c (k + 1)) w → w = c k ∨ w = c (k + 2) := fun k w hw =>
    (hnext _ _ (hN1 k)).2.2 w hw
  have hnb0 : ∀ w, N (c 0) w → w = c 1 ∨ w = b₀ := fun w hw => (h₀ w).1 hw
  -- the walk comes back
  have hVfin : {v : V | ({v} : Finset V) ∈ L.faces}.Finite := by
    refine Set.Finite.of_finite_image (f := fun v : V => ({v} : Finset V)) (hfin.subset ?_)
      (singleton_injective.injOn)
    rintro _ ⟨v, hv, rfl⟩
    exact hv
  have hrep : ∃ j, ∃ i < j, c i = c j := by
    obtain ⟨i, j, hij, h⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
      (f := c) (t := {v : V | ({v} : Finset V) ∈ L.faces}) (fun k => hvert (hN2 k)) hVfin
    exact ⟨j, i, hij, h⟩
  classical
  obtain ⟨m, ⟨j, hjm, hj⟩, hmin⟩ : ∃ m, (∃ i < m, c i = c m) ∧
      ∀ j < m, ¬ ∃ i < j, c i = c j :=
    ⟨Nat.find hrep, Nat.find_spec hrep, fun j hj => Nat.find_min hrep hj⟩
  have hinj' : ∀ i j', i < j' → j' < m → c i ≠ c j' := fun i j' hij hj' h =>
    hmin j' hj' ⟨i, hij, h⟩
  have hinj : ∀ i < m, ∀ j' < m, c i = c j' → i = j' := by
    intro i hi j' hj' h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact hinj' i j' h1 hj' h
    · exact hinj' j' i h1 hi h.symm
  -- the first repetition is a return to the starting point
  have hj0 : j = 0 := by
    by_contra hj0
    obtain ⟨j₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    obtain ⟨m₁, hm₁⟩ : ∃ m₁, m = m₁ + 1 := ⟨m - 1, by omega⟩
    have h1 : N (c (j₁ + 1)) (c m₁) := by
      rw [hj, hm₁]
      exact hN1 m₁
    rcases hnb j₁ _ h1 with h2 | h2
    · exact hinj' j₁ m₁ (by omega) (by omega) h2.symm
    · rcases Nat.lt_trichotomy (j₁ + 2) m₁ with h3 | h3 | h3
      · exact hinj' (j₁ + 2) m₁ h3 (by omega) h2.symm
      · have h4 : c (j₁ + 1 + 2) = c (j₁ + 1) := by
          rw [hj, hm₁, ← h3]
        exact hne2 (j₁ + 1) h4
      · have h4 : m₁ = j₁ + 1 := by omega
        rw [h4] at h1
        exact h1.1 rfl
  subst hj0
  have hm3 : 3 ≤ m := by
    by_contra h
    have h1 : m = 1 ∨ m = 2 := by omega
    rcases h1 with h1 | h1
    · rw [h1] at hj
      exact (hN1 0).1 hj
    · rw [h1] at hj
      exact hne2 0 hj.symm
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m = m₁ + 1 := ⟨m - 1, by omega⟩
  have hb₀ : b₀ = c m₁ := by
    have h1 : N (c 0) (c m₁) := by
      rw [hj, hm₁]
      exact hN1 m₁
    rcases hnb0 _ h1 with h2 | h2
    · have := hinj m₁ (by omega) 1 (by omega) h2
      omega
    · exact h2.symm
  -- the neighbours of a corner are the next and the previous corner
  have hnbr : ∀ i < m, ∀ w, N (c i) w →
      w = c ((i + 1) % m) ∨ ∃ i' < m, (i' + 1) % m = i ∧ w = c i' := by
    intro i hi w hw
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rcases hnb0 w hw with h | h
      · left
        have h1 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h, h1]
      · right
        exact ⟨m₁, by omega, by rw [← hm₁, Nat.mod_self], by rw [h, hb₀]⟩
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rcases hnb i' w hw with h | h
      · right
        exact ⟨i', by omega, Nat.mod_eq_of_lt hi, h⟩
      · left
        rcases Nat.lt_or_ge (i' + 2) m with h1 | h1
        · rw [h, Nat.mod_eq_of_lt h1]
        · have h2 : i' + 1 + 1 = m := by omega
          rw [h, h2, Nat.mod_self, hj]
  -- every vertex is a corner
  have hall : ∀ y, Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ L.faces) x₀ y →
      ∃ i < m, y = c i := by
    intro y h
    induction h with
    | refl => exact ⟨0, by omega, rfl⟩
    | @tail b d _ hbd ih =>
      obtain ⟨i, hi, rfl⟩ := ih
      by_cases hd : d = c i
      · exact ⟨i, hi, hd⟩
      · rcases hnbr i hi d ⟨hd, hbd⟩ with h | ⟨i', hi', -, h⟩
        · exact ⟨(i + 1) % m, Nat.mod_lt _ (by omega), h⟩
        · exact ⟨i', hi', h⟩
  refine isCircle_iff_exists_isPolygonOf.2 ⟨m, c, hm3, hinj, fun g => ?_⟩
  constructor
  · intro hg
    have hg' : g ∈ L.faces := hg
    have hgne := (L.isRelLowerSet_faces hg').1
    have hgc := hcard g hg'
    have hsub : ∀ y ∈ g, ({y} : Finset V) ∈ L.faces := fun y hy =>
      (L.isRelLowerSet_faces hg').2 (singleton_subset_iff.2 hy) (singleton_nonempty _)
    have h12 : g.card = 1 ∨ g.card = 2 := by
      have := Finset.card_pos.2 hgne
      omega
    rcases h12 with h1 | h2
    · obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 h1
      obtain ⟨i, hi, rfl⟩ := hall y (hconn x₀ y hx₀ hg')
      exact ⟨i, hi, Or.inl rfl⟩
    · obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.1 h2
      obtain ⟨i, hi, rfl⟩ := hall y (hconn x₀ y hx₀ (hsub y (by simp)))
      rcases hnbr i hi z ⟨hyz.symm, hg'⟩ with h | ⟨i', hi', hi'', h⟩
      · exact ⟨i, hi, Or.inr (by rw [h])⟩
      · exact ⟨i', hi', Or.inr (by rw [hi'', h, pair_comm])⟩
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact hvert (hN2 i)
    · rcases Nat.lt_or_ge (i + 1) m with h1 | h1
      · rw [Nat.mod_eq_of_lt h1]
        exact (hN2 i).2
      · have h2 : i + 1 = m := by omega
        have h3 := (hN2 i).2
        rw [h2, ← hj] at h3
        rw [h2, Nat.mod_self]
        exact h3

/-- Any two edges of a circle are joined by a chain of edges in which consecutive ones share a
vertex. -/
theorem IsCircle.reflTransGen_edges {L : PreAbstractSimplicialComplex V} (h : L.IsCircle)
    {u u' : Finset V} (hu : u ∈ L.faces) (hu2 : u.card = 2) (hu' : u' ∈ L.faces)
    (hu'2 : u'.card = 2) :
    Relation.ReflTransGen (fun a b => a ∈ L.faces ∧ b ∈ L.faces ∧ a.card = 2 ∧ b.card = 2 ∧
      (a ∩ b).card = 1) u u' := by
  obtain ⟨n, cc, hn, hinj, hfaces⟩ := h
  have : NeZero n := ⟨by omega⟩
  have hmem : ∀ i : ZMod n, ({cc i, cc (i + 1)} : Finset V) ∈ L.faces := fun i => by
    rw [hfaces]
    exact ⟨i, Or.inr rfl⟩
  have hcard : ∀ i : ZMod n, ({cc i, cc (i + 1)} : Finset V).card = 2 := fun i =>
    card_pair fun h => ZMod.add_one_ne_self hn i (hinj h).symm
  have hinter : ∀ i : ZMod n,
      (({cc i, cc (i + 1)} : Finset V) ∩ {cc (i + 1), cc (i + 1 + 1)}).card = 1 := by
    intro i
    have h1 : ({cc i, cc (i + 1)} : Finset V) ∩ {cc (i + 1), cc (i + 1 + 1)} = {cc (i + 1)} := by
      ext w
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact h2
        · rw [h1] at h2
          have h3 : i + 1 + 1 = i + 1 - 1 := by
            rw [add_sub_cancel_right]
            exact (hinj h2).symm
          exact absurd h3 (ZMod.add_one_ne_sub_one hn (i + 1))
        · exact h1
        · exact h1
      · intro h
        exact ⟨Or.inr h, Or.inl h⟩
    rw [h1, card_singleton]
  have hnat : ∀ m : ℕ, Relation.ReflTransGen (fun a b => a ∈ L.faces ∧ b ∈ L.faces ∧
      a.card = 2 ∧ b.card = 2 ∧ (a ∩ b).card = 1) {cc 0, cc (0 + 1)}
      {cc (m : ZMod n), cc ((m : ZMod n) + 1)} := by
    intro m
    induction m with
    | zero =>
      rw [Nat.cast_zero]
    | succ m ih =>
      refine Relation.ReflTransGen.tail ih ?_
      rw [Nat.cast_succ]
      exact ⟨hmem _, hmem _, hcard _, hcard _, hinter _⟩
  have hsymm : Std.Symm (fun a b : Finset V => a ∈ L.faces ∧ b ∈ L.faces ∧
      a.card = 2 ∧ b.card = 2 ∧ (a ∩ b).card = 1) := ⟨fun a b h =>
    ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, by rw [inter_comm]; exact h.2.2.2.2⟩⟩
  have hedge : ∀ {w : Finset V}, w ∈ L.faces → w.card = 2 →
      ∃ i : ZMod n, w = {cc i, cc (i + 1)} := by
    intro w hw hw2
    rw [hfaces] at hw
    obtain ⟨i, rfl | rfl⟩ := hw
    · rw [card_singleton] at hw2
      omega
    · exact ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := hedge hu hu2
  obtain ⟨i', rfl⟩ := hedge hu' hu'2
  have h1 := hnat i.val
  have h2 := hnat i'.val
  rw [ZMod.natCast_zmod_val] at h1 h2
  exact (Relation.ReflTransGen.stdSymm.symm _ _ h1).trans h2

/-- A chain of faces of the link of `s`, in which consecutive faces have `m` vertices and share
`j` of them, gives, on adding `s` to its members, a chain of faces of the complex that contain
`s`. -/
theorem reflTransGen_union_of_link (K : PreAbstractSimplicialComplex V) (s : Finset V)
    {m j n k : ℕ} (hn : n = m + s.card) (hk : k = j + s.card) {u u' : Finset V}
    (h : Relation.ReflTransGen (fun a b => a ∈ (K.link s).faces ∧ b ∈ (K.link s).faces ∧
      a.card = m ∧ b.card = m ∧ (a ∩ b).card = j) u u') :
    Relation.ReflTransGen (fun a b => a ∈ K.faces ∧ b ∈ K.faces ∧ a.card = n ∧ b.card = n ∧
      s ⊆ a ∧ s ⊆ b ∧ (a ∩ b).card = k) (u ∪ s) (u' ∪ s) := by
  refine Relation.ReflTransGen.lift (fun a => a ∪ s) ?_ _ _ h
  rintro a b ⟨ha, hb, ham, hbm, hab⟩
  refine ⟨ha.2.2, hb.2.2, ?_, ?_, subset_union_right, subset_union_right, ?_⟩
  · rw [card_union_of_disjoint ha.2.1, ham, hn]
  · rw [card_union_of_disjoint hb.2.1, hbm, hn]
  · change ((a ∪ s) ∩ (b ∪ s)).card = k
    rw [← inter_union_distrib_right,
      card_union_of_disjoint (ha.2.1.mono_left inter_subset_left), hab, hk]

/-- If `s` is a proper subset of the face `t`, the rest of `t` is a face of the link of `s`. -/
theorem sdiff_mem_faces_link {K : PreAbstractSimplicialComplex V} {s t : Finset V}
    (ht : t ∈ K.faces) (hst : s ⊆ t) (hcard : s.card < t.card) : t \ s ∈ (K.link s).faces := by
  refine ⟨?_, sdiff_disjoint, ?_⟩
  · rw [← card_pos, card_sdiff_of_subset hst]
    omega
  · rw [sdiff_union_of_subset hst]
    exact ht

/-- In a complex in which the link of every vertex is a circle and any two vertices are joined
by a chain of edges, any two triangles are joined by a chain of triangles in which consecutive
ones share an edge. -/
theorem reflTransGen_triangles_of_isCircle_link {L : PreAbstractSimplicialComplex V}
    (hlink : ∀ v, ({v} : Finset V) ∈ L.faces → (L.link {v}).IsCircle)
    (hconn : ∀ a b, ({a} : Finset V) ∈ L.faces → ({b} : Finset V) ∈ L.faces →
      Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ L.faces) a b)
    {t t' : Finset V} (ht : t ∈ L.faces) (ht3 : t.card = 3) (ht' : t' ∈ L.faces)
    (ht'3 : t'.card = 3) :
    Relation.ReflTransGen (fun a b => a ∈ L.faces ∧ b ∈ L.faces ∧ a.card = 3 ∧ b.card = 3 ∧
      (a ∩ b).card = 2) t t' := by
  have hdown : ∀ {s u : Finset V}, s ∈ L.faces → u ⊆ s → u.Nonempty → u ∈ L.faces :=
    fun hs hu hne => (L.isRelLowerSet_faces hs).2 hu hne
  -- the triangles round a vertex
  have hvert : ∀ a, ({a} : Finset V) ∈ L.faces → ∀ s s', s ∈ L.faces → s.card = 3 →
      s' ∈ L.faces → s'.card = 3 → a ∈ s → a ∈ s' →
      Relation.ReflTransGen (fun a b => a ∈ L.faces ∧ b ∈ L.faces ∧ a.card = 3 ∧ b.card = 3 ∧
        (a ∩ b).card = 2) s s' := by
    intro a ha s s' hs hs3 hs' hs'3 has has'
    have has₁ : ({a} : Finset V) ⊆ s := singleton_subset_iff.2 has
    have has₂ : ({a} : Finset V) ⊆ s' := singleton_subset_iff.2 has'
    have h1 : s \ {a} ∈ (L.link {a}).faces :=
      sdiff_mem_faces_link hs has₁ (by rw [card_singleton, hs3]; norm_num)
    have h2 : s' \ {a} ∈ (L.link {a}).faces :=
      sdiff_mem_faces_link hs' has₂ (by rw [card_singleton, hs'3]; norm_num)
    have h3 : (s \ {a}).card = 2 := by
      rw [card_sdiff_of_subset has₁, hs3, card_singleton]
    have h4 : (s' \ {a}).card = 2 := by
      rw [card_sdiff_of_subset has₂, hs'3, card_singleton]
    have h5 := reflTransGen_union_of_link L {a} (n := 3) (k := 2) (by rw [card_singleton])
      (by rw [card_singleton]) ((hlink a ha).reflTransGen_edges h1 h3 h2 h4)
    rw [sdiff_union_of_subset has₁, sdiff_union_of_subset has₂] at h5
    exact Relation.ReflTransGen.mono
      (fun x y h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩) _ _ h5
  -- the two ends of an edge lie on a common triangle
  have hedge : ∀ x y, ({x, y} : Finset V) ∈ L.faces → x ≠ y →
      ∃ s ∈ L.faces, s.card = 3 ∧ x ∈ s ∧ y ∈ s := by
    intro x y hxy hne
    have hx : ({x} : Finset V) ∈ L.faces := hdown hxy (by simp) (singleton_nonempty x)
    obtain ⟨n, cc, hn, hinj, hfaces⟩ := hlink x hx
    obtain ⟨i, rfl⟩ := exists_eq_of_pair_mem hfaces hxy hne.symm
    have h1 := triangle_mem_of_link hn hinj hfaces i
    exact ⟨_, h1.1, h1.2, by simp, by simp⟩
  -- along a chain of edges
  have hpath : ∀ a b, Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ L.faces) a b →
      ({a} : Finset V) ∈ L.faces → ∀ s s', s ∈ L.faces → s.card = 3 → s' ∈ L.faces →
      s'.card = 3 → a ∈ s → b ∈ s' →
      Relation.ReflTransGen (fun a b => a ∈ L.faces ∧ b ∈ L.faces ∧ a.card = 3 ∧ b.card = 3 ∧
        (a ∩ b).card = 2) s s' := by
    intro a b hab ha
    induction hab with
    | refl => exact fun s s' hs hs3 hs' hs'3 has has' => hvert a ha s s' hs hs3 hs' hs'3 has has'
    | @tail x y _ hxy ih =>
      intro s s' hs hs3 hs' hs'3 has hys'
      by_cases hne : x = y
      · subst hne
        exact ih s s' hs hs3 hs' hs'3 has hys'
      · obtain ⟨s₀, hs₀, hs₀3, hx₀, hy₀⟩ := hedge x y hxy hne
        have hy : ({y} : Finset V) ∈ L.faces := hdown hxy (by simp) (singleton_nonempty y)
        exact (ih s s₀ hs hs3 hs₀ hs₀3 has hx₀).trans
          (hvert y hy s₀ s' hs₀ hs₀3 hs' hs'3 hy₀ hys')
  obtain ⟨a, ha⟩ : t.Nonempty := (L.isRelLowerSet_faces ht).1
  obtain ⟨b, hb⟩ : t'.Nonempty := (L.isRelLowerSet_faces ht').1
  have haL : ({a} : Finset V) ∈ L.faces :=
    hdown ht (singleton_subset_iff.2 ha) (singleton_nonempty a)
  have hbL : ({b} : Finset V) ∈ L.faces :=
    hdown ht' (singleton_subset_iff.2 hb) (singleton_nonempty b)
  exact hpath a b (hconn a b haL hbL) haL t t' ht ht3 ht' ht'3 ha hb

/-- A chain of tetrahedra round a face `s` of at most two vertices, in which consecutive
tetrahedra share a triangle, joins any vertex off `s` of its first member to any vertex off `s`
of its last member by a chain of edges of the link of `s`. -/
theorem reflTransGen_link_of_reflTransGen {K : PreAbstractSimplicialComplex V} {s : Finset V}
    (hs : s.card ≤ 2) {t t' : Finset V}
    (h : Relation.ReflTransGen (fun a b => a ∈ K.faces ∧ b ∈ K.faces ∧ a.card = 4 ∧ b.card = 4 ∧
      s ⊆ a ∧ s ⊆ b ∧ (a ∩ b).card = 3) t t') (ht : t ∈ K.faces) (hst : s ⊆ t)
    {x y : V} (hx : x ∈ t \ s) (hy : y ∈ t' \ s) :
    Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ (K.link s).faces) x y := by
  -- two vertices off `s` of one tetrahedron round `s` span an edge of the link
  have hone : ∀ {t : Finset V}, t ∈ K.faces → s ⊆ t → ∀ {x y : V}, x ∈ t \ s → y ∈ t \ s →
      ({x, y} : Finset V) ∈ (K.link s).faces := by
    intro t ht hst x y hx hy
    rw [mem_sdiff] at hx hy
    refine ⟨insert_nonempty _ _, ?_, (K.isRelLowerSet_faces ht).2 ?_ ?_⟩
    · rw [disjoint_left]
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hx.2
      · exact hy.2
    · intro w hw
      simp only [mem_union, mem_insert, mem_singleton] at hw
      rcases hw with (rfl | rfl) | hw
      · exact hx.1
      · exact hy.1
      · exact hst hw
    · exact (insert_nonempty _ _).mono subset_union_left
  induction h generalizing y with
  | refl => exact Relation.ReflTransGen.single (hone ht hst hx hy)
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hc, hb4, hc4, hsb, hsc, hbc3⟩ := hbc
    obtain ⟨z, hz⟩ : ((b ∩ c) \ s).Nonempty := by
      rw [← card_pos]
      have := le_card_sdiff s (b ∩ c)
      omega
    rw [mem_sdiff, mem_inter] at hz
    exact (ih (mem_sdiff.2 ⟨hz.1.1, hz.2⟩)).tail (hone hc hsc (mem_sdiff.2 ⟨hz.1.2, hz.2⟩) hy)

/-- If a triangle of a complex lies on exactly two tetrahedra, then exactly two vertices span a
tetrahedron with it. -/
theorem exists_two_tetrahedra_of_ncard {K : PreAbstractSimplicialComplex V} {s : Finset V}
    (hs3 : s.card = 3) (h : {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = 4}.ncard = 2) :
    ∃ a b : V, a ≠ b ∧ ∀ x : V, (x ∉ s ∧ insert x s ∈ K.faces) ↔ (x = a ∨ x = b) := by
  obtain ⟨t₁, t₂, hne, hset⟩ := Set.ncard_eq_two.1 h
  have key : ∀ t, t ∈ K.faces → s ⊆ t → t.card = 4 → ∃ x, x ∉ s ∧ t = insert x s := by
    intro t ht hst ht4
    have h1 : (t \ s).card = 1 := by rw [card_sdiff_of_subset hst, ht4, hs3]
    obtain ⟨x, hx⟩ := card_eq_one.1 h1
    have hxm : x ∈ t \ s := by
      rw [hx]
      exact mem_singleton_self x
    refine ⟨x, (mem_sdiff.1 hxm).2, ?_⟩
    rw [insert_eq, ← hx, sdiff_union_of_subset hst]
  have h1 : t₁ ∈ {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = 4} := by
    rw [hset]
    exact Set.mem_insert _ _
  have h2 : t₂ ∈ {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = 4} := by
    rw [hset]
    exact Set.mem_insert_of_mem _ rfl
  obtain ⟨a, ha, rfl⟩ := key t₁ h1.1 h1.2.1 h1.2.2
  obtain ⟨b, hb, rfl⟩ := key t₂ h2.1 h2.2.1 h2.2.2
  refine ⟨a, b, fun hab => hne (by rw [hab]), fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨hxs, hx⟩
    have h3 : insert x s ∈ {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = 4} :=
      ⟨hx, subset_insert _ _, by rw [card_insert_of_notMem hxs, hs3]⟩
    rw [hset] at h3
    have hx' : ∀ c, insert x s = insert c s → x = c := by
      intro c h
      have h4 : x ∈ insert c s := by
        rw [← h]
        exact mem_insert_self _ _
      rcases mem_insert.1 h4 with h | h
      · exact h
      · exact absurd h hxs
    rcases h3 with h3 | h3
    · exact Or.inl (hx' a h3)
    · exact Or.inr (hx' b h3)
  · rintro (rfl | rfl)
    · exact ⟨ha, h1.1⟩
    · exact ⟨hb, h2.1⟩

/-- In a complex with faces of at most four vertices, the link of a triangle that lies on exactly
two tetrahedra consists of two points. -/
theorem isTwoPoints_link_of_ncard {K : PreAbstractSimplicialComplex V}
    (hcard : ∀ s ∈ K.faces, s.card ≤ 4) {s : Finset V} (hs3 : s.card = 3)
    (h : {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = 4}.ncard = 2) : (K.link s).IsTwoPoints := by
  obtain ⟨a, b, hab, hx⟩ := exists_two_tetrahedra_of_ncard hs3 h
  refine isTwoPoints_iff.2 ⟨a, b, hab, fun t => ⟨?_, ?_⟩⟩
  · intro ht
    have h1 := hcard _ ht.2.2
    rw [card_union_of_disjoint ht.2.1, hs3] at h1
    have h2 := card_pos.2 ht.1
    obtain ⟨x, rfl⟩ := card_eq_one.1 (by omega : t.card = 1)
    rw [singleton_inj, singleton_inj]
    exact (hx x).1 (mem_vertices_link.1 ht)
  · intro ht
    have h1 : ∃ x, t = {x} ∧ (x = a ∨ x = b) := by
      rcases ht with rfl | rfl
      · exact ⟨a, rfl, Or.inl rfl⟩
      · exact ⟨b, rfl, Or.inr rfl⟩
    obtain ⟨x, rfl, hx'⟩ := h1
    exact mem_vertices_link.2 ((hx x).2 hx')

/-- In a finite complex glued from tetrahedra along their triangles, the link of an edge is a
circle: the faces have at most four vertices, each lies on a tetrahedron, each triangle lies on
exactly two tetrahedra, and the tetrahedra round the edge are joined by chains in which
consecutive ones share a triangle. -/
theorem isCircle_link_of_glued {K : PreAbstractSimplicialComplex V} (hfin : K.faces.Finite)
    (hcard : ∀ s ∈ K.faces, s.card ≤ 4)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 4 ∧ s ⊆ t)
    (htri : ∀ s ∈ K.faces, s.card = 3 → {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = 4}.ncard = 2)
    {e : Finset V} (he : e ∈ K.faces) (he2 : e.card = 2)
    (hround : ∀ t t', t ∈ K.faces → t' ∈ K.faces → t.card = 4 → t'.card = 4 → e ⊆ t → e ⊆ t' →
      Relation.ReflTransGen (fun a b => a ∈ K.faces ∧ b ∈ K.faces ∧ a.card = 4 ∧ b.card = 4 ∧
        e ⊆ a ∧ e ⊆ b ∧ (a ∩ b).card = 3) t t') :
    (K.link e).IsCircle := by
  have hins : ∀ v w : V, insert w (insert v e) = {v, w} ∪ e := by
    intro v w
    ext z
    simp only [mem_insert, mem_union, mem_singleton]
    tauto
  refine isCircle_of_two_neighbours (hfin.subset fun t ht => mem_faces_of_mem_faces_link ht)
    ?_ ?_ ?_ ?_
  · obtain ⟨t, ht, ht4, het⟩ := hpure e he
    exact ⟨t \ e, sdiff_mem_faces_link ht het (by omega)⟩
  · intro t ht
    have h1 := hcard _ ht.2.2
    rw [card_union_of_disjoint ht.2.1, he2] at h1
    omega
  · intro v hv
    have hv' := mem_vertices_link.1 hv
    have h3 : (insert v e).card = 3 := by rw [card_insert_of_notMem hv'.1, he2]
    obtain ⟨a, b, hab, hx⟩ := exists_two_tetrahedra_of_ncard h3 (htri _ hv'.2 h3)
    refine ⟨a, b, hab, fun w => ?_⟩
    rw [← hx w]
    constructor
    · rintro ⟨hwv, hw⟩
      have hwe : w ∉ e := fun h => (disjoint_left.1 hw.2.1) (by simp) h
      refine ⟨by simp [hwv, hwe], ?_⟩
      rw [hins]
      exact hw.2.2
    · rintro ⟨hw, hwf⟩
      rw [mem_insert, not_or] at hw
      refine ⟨hw.1, insert_nonempty _ _, ?_, ?_⟩
      · rw [disjoint_left]
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hv'.1
        · exact hw.2
      · rw [← hins]
        exact hwf
  · intro a b ha hb
    have ha' := mem_vertices_link.1 ha
    have hb' := mem_vertices_link.1 hb
    obtain ⟨t, ht, ht4, hat⟩ := hpure _ ha'.2
    obtain ⟨t', ht', ht'4, hbt⟩ := hpure _ hb'.2
    have het : e ⊆ t := (subset_insert _ _).trans hat
    have het' : e ⊆ t' := (subset_insert _ _).trans hbt
    exact reflTransGen_link_of_reflTransGen (by omega) (hround t t' ht ht' ht4 ht'4 het het')
      ht het (mem_sdiff.2 ⟨hat (mem_insert_self _ _), ha'.1⟩)
      (mem_sdiff.2 ⟨hbt (mem_insert_self _ _), hb'.1⟩)

/-- **Singular manifolds are the complexes glued from tetrahedra along their triangles.**  For a
finite complex the following are equivalent.  On one side: the faces have at most four vertices,
each face lies on a tetrahedron, each triangle lies on exactly two tetrahedra, and the tetrahedra
round a vertex or an edge are joined by chains of such tetrahedra in which consecutive ones share
a triangle.  On the other side: the complex is a singular manifold in which the link of every
vertex is non-empty and connected. -/
theorem glued_iff_isSingularManifold_and_link {K : PreAbstractSimplicialComplex V}
    (hfin : K.faces.Finite) :
    ((∀ s ∈ K.faces, s.card ≤ 4) ∧ (∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 4 ∧ s ⊆ t) ∧
      (∀ s ∈ K.faces, s.card = 3 → {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = 4}.ncard = 2) ∧
      (∀ s ∈ K.faces, s.card ≤ 2 → ∀ t t', t ∈ K.faces → t' ∈ K.faces → t.card = 4 →
        t'.card = 4 → s ⊆ t → s ⊆ t' →
        Relation.ReflTransGen (fun a b => a ∈ K.faces ∧ b ∈ K.faces ∧ a.card = 4 ∧ b.card = 4 ∧
          s ⊆ a ∧ s ⊆ b ∧ (a ∩ b).card = 3) t t')) ↔
    (K.IsSingularManifold ∧ ∀ v ∈ K.vertices, (K.link {v}).faces.Nonempty ∧
      ∀ a b, a ∈ (K.link {v}).vertices → b ∈ (K.link {v}).vertices →
        Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ (K.link {v}).faces) a b) := by
  constructor
  · rintro ⟨hcard, hpure, htri, hround⟩
    refine ⟨⟨hfin, hcard, fun s hs hs2 =>
      isCircle_link_of_glued hfin hcard hpure htri hs hs2 (hround s hs hs2.le),
      fun s hs hs3 => isTwoPoints_link_of_ncard hcard hs3 (htri s hs hs3)⟩, fun v hv => ?_⟩
    obtain ⟨t, ht, ht4, hvt⟩ := hpure {v} hv
    refine ⟨⟨t \ {v}, sdiff_mem_faces_link ht hvt (by rw [card_singleton, ht4]; norm_num)⟩,
      fun a b ha hb => ?_⟩
    have ha' := mem_vertices_link.1 ha
    have hb' := mem_vertices_link.1 hb
    obtain ⟨t₁, ht₁, ht₁4, hat⟩ := hpure _ ha'.2
    obtain ⟨t₂, ht₂, ht₂4, hbt⟩ := hpure _ hb'.2
    have hv1 : {v} ⊆ t₁ := (subset_insert _ _).trans hat
    have hv2 : {v} ⊆ t₂ := (subset_insert _ _).trans hbt
    have hv3 : ({v} : Finset V).card ≤ 2 := by
      rw [card_singleton]
      norm_num
    exact reflTransGen_link_of_reflTransGen hv3
      (hround {v} hv hv3 t₁ t₂ ht₁ ht₂ ht₁4 ht₂4 hv1 hv2) ht₁ hv1
      (mem_sdiff.2 ⟨hat (mem_insert_self _ _), ha'.1⟩)
      (mem_sdiff.2 ⟨hbt (mem_insert_self _ _), hb'.1⟩)
  · rintro ⟨hK, hlink⟩
    have hcard := hK.2.1
    have hedge : ∀ s ∈ K.faces, 2 ≤ s.card → ∃ t ∈ K.faces, t.card = 4 ∧ s ⊆ t := by
      intro s hs h2
      have h4 := hcard s hs
      have h : s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
      rcases h with h | h | h
      · obtain ⟨t, ht, hst, ht4⟩ := hK.exists_tetrahedron hs h
        exact ⟨t, ht, ht4, hst⟩
      · obtain ⟨a, b, hab, hx⟩ := hK.exists_two_tetrahedra hs h
        have ha := (hx a).2 (Or.inl rfl)
        exact ⟨insert a s, ha.2, by rw [card_insert_of_notMem ha.1, h], subset_insert _ _⟩
      · exact ⟨s, hs, h, Subset.refl s⟩
    refine ⟨hcard, ?_, fun s hs hs3 => hK.ncard_tetrahedra hs hs3, ?_⟩
    · intro s hs
      rcases Nat.lt_or_ge s.card 2 with h | h
      · have hpos := card_pos.2 (K.isRelLowerSet_faces hs).1
        obtain ⟨v, rfl⟩ := card_eq_one.1 (by omega : s.card = 1)
        obtain ⟨u, hu⟩ := (hlink v hs).1
        obtain ⟨x, hx⟩ := hu.1
        have hxl : ({x} : Finset V) ∈ (K.link {v}).faces :=
          ((K.link {v}).isRelLowerSet_faces hu).2 (singleton_subset_iff.2 hx)
            (singleton_nonempty x)
        have hx' := mem_vertices_link.1 hxl
        obtain ⟨t, ht, ht4, hst⟩ := hedge _ hx'.2
          (by rw [card_insert_of_notMem hx'.1, card_singleton])
        exact ⟨t, ht, ht4, (subset_insert _ _).trans hst⟩
      · exact hedge s hs h
    · intro s hs hs2 t t' ht ht' ht4 ht'4 hst hst'
      have hpos := card_pos.2 (K.isRelLowerSet_faces hs).1
      have h1 : t \ s ∈ (K.link s).faces := sdiff_mem_faces_link ht hst (by omega)
      have h2 : t' \ s ∈ (K.link s).faces := sdiff_mem_faces_link ht' hst' (by omega)
      have h12 : s.card = 1 ∨ s.card = 2 := by omega
      rcases h12 with h | h
      · obtain ⟨v, rfl⟩ := card_eq_one.1 h
        have h3 : (t \ {v}).card = 3 := by
          rw [card_sdiff_of_subset hst, ht4, card_singleton]
        have h4 : (t' \ {v}).card = 3 := by
          rw [card_sdiff_of_subset hst', ht'4, card_singleton]
        have h5 := reflTransGen_union_of_link K {v} (n := 4) (k := 3) (by rw [card_singleton])
          (by rw [card_singleton]) (reflTransGen_triangles_of_isCircle_link
            (fun w hw => (hK.link_vertex hw).1 (card_singleton w))
            (fun a b ha hb => (hlink v hs).2 a b ha hb) h1 h3 h2 h4)
        rw [sdiff_union_of_subset hst, sdiff_union_of_subset hst'] at h5
        exact h5
      · have h3 : (t \ s).card = 2 := by rw [card_sdiff_of_subset hst, ht4, h]
        have h4 : (t' \ s).card = 2 := by rw [card_sdiff_of_subset hst', ht'4, h]
        have h5 := reflTransGen_union_of_link K s (n := 4) (k := 3) (by rw [h]) (by rw [h])
          ((hK.2.2.1 s hs h).reflTransGen_edges h1 h3 h2 h4)
        rw [sdiff_union_of_subset hst, sdiff_union_of_subset hst'] at h5
        exact h5

end PreAbstractSimplicialComplex
