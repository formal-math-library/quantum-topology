/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.Gluing
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Mathlib.Tactic.LinearCombination

/-!
# The completion of a manifold with boundary by a cone

If a complex `K` of dimension three with a subcomplex `L` looks like a manifold with boundary
`L`, then `K` with a cone over `L` is a singular 3-manifold: the apex is its only new singular
point.  An orientation of `K` extends to the completion, each tetrahedron of the cone being
oriented against the tetrahedron of `K` on the other side of its base.

## Main definitions

* `PreAbstractSimplicialComplex.coneCompletion`: the complex with the cone over a subcomplex.
* `PreAbstractSimplicialComplex.IsManifoldPair`: a complex and its boundary.
* `PreAbstractSimplicialComplex.coneOrientation`: the extended orientation.

## Main results

* `PreAbstractSimplicialComplex.IsManifoldPair.isSingularManifold_coneCompletion`
* `PreAbstractSimplicialComplex.IsManifoldPair.isOrientation_coneOrientation`
-/

open Finset Function

namespace PreAbstractSimplicialComplex

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The complex `K` with the cone from `g` over the complex `L`. -/
def coneCompletion (K L : PreAbstractSimplicialComplex V) (g : V) :
    PreAbstractSimplicialComplex V where
  faces := K.faces ∪ {s | s.Nonempty ∧ (s.erase g ∈ L.faces ∨ s = {g} ∧ L.faces.Nonempty)}
  isRelLowerSet_faces := by
    rintro s (hs | ⟨hne, hs⟩)
    · exact ⟨(K.isRelLowerSet_faces hs).1, fun u hus hu =>
        Or.inl ((K.isRelLowerSet_faces hs).2 hus hu)⟩
    refine ⟨hne, fun u hus hu => Or.inr ⟨hu, ?_⟩⟩
    rcases hs with hs | ⟨rfl, hL⟩
    · rcases (u.erase g).eq_empty_or_nonempty with h | h
      · rcases erase_eq_empty_iff u g |>.1 h with h | h
        · exact absurd h hu.ne_empty
        · exact Or.inr ⟨h, _, hs⟩
      · exact Or.inl ((L.isRelLowerSet_faces hs).2 (erase_subset_erase g hus) h)
    · rcases subset_singleton_iff.1 hus with h | h
      · exact absurd h hu.ne_empty
      · exact Or.inr ⟨h, hL⟩

/-- A complex `K` of dimension three looks like a manifold with boundary the surface `L`: every
face is in a tetrahedron, a triangle of `L` is in one and every other triangle in two, the links
of the vertices in `L` are circles and the links of the edges in `K` are connected. -/
structure IsManifoldPair (K L : PreAbstractSimplicialComplex V) : Prop where
  finite : K.faces.Finite
  card_le : ∀ s ∈ K.faces, s.card ≤ 4
  le : L ≤ K
  exists_tetrahedron : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4
  apex : ∀ t ∈ L.faces, t.card = 3 → ∃ a, ∀ x, (x ∉ t ∧ insert x t ∈ K.faces) ↔ x = a
  two_apexes : ∀ t ∈ K.faces, t.card = 3 → t ∉ L.faces →
    ∃ a b, a ≠ b ∧ ∀ x, (x ∉ t ∧ insert x t ∈ K.faces) ↔ (x = a ∨ x = b)
  card_le_three : ∀ s ∈ L.faces, s.card ≤ 3
  isCircle_link : ∀ v, ({v} : Finset V) ∈ L.faces → (L.link {v}).IsCircle
  connected_link : ∀ e ∈ K.faces, e.card = 2 → ∀ a b, ({a} : Finset V) ∈ (K.link e).faces →
    ({b} : Finset V) ∈ (K.link e).faces →
      Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ (K.link e).faces) a b

variable {K L : PreAbstractSimplicialComplex V} {g : V}

/-- The faces off the apex are those of the complex, for a subcomplex. -/
theorem mem_coneCompletion_of_notMem (h : L ≤ K) {s : Finset V} (hs : g ∉ s) :
    s ∈ (K.coneCompletion L g).faces ↔ s ∈ K.faces := by
  refine ⟨?_, Or.inl⟩
  rintro (hK | ⟨-, hL | ⟨rfl, -⟩⟩)
  · exact hK
  · rw [erase_eq_of_notMem hs] at hL
    exact h hL
  · exact absurd (mem_singleton_self g) hs

omit [DecidableEq V] in
/-- An apex outside the complex is on none of its faces. -/
theorem notMem_of_singleton_notMem (hg : ({g} : Finset V) ∉ K.faces) {s : Finset V}
    (hs : s ∈ K.faces) : g ∉ s := fun h =>
  hg ((K.isRelLowerSet_faces hs).2 (singleton_subset_iff.2 h) (singleton_nonempty g))

/-- The faces at the apex are the cones over the faces of the subcomplex. -/
theorem insert_mem_coneCompletion (hg : ({g} : Finset V) ∉ K.faces) {s : Finset V}
    (hs : g ∉ s) (hne : s.Nonempty) :
    insert g s ∈ (K.coneCompletion L g).faces ↔ s ∈ L.faces := by
  constructor
  · rintro (h | ⟨-, h | ⟨h, -⟩⟩)
    · exact absurd (mem_insert_self g s) (notMem_of_singleton_notMem hg h)
    · rwa [erase_insert hs] at h
    · obtain ⟨x, hx⟩ := hne
      have : x ∈ ({g} : Finset V) := h ▸ mem_insert_of_mem hx
      exact absurd (mem_singleton.1 this ▸ hx) hs
  · exact fun h => Or.inr ⟨insert_nonempty g s, Or.inl (by rwa [erase_insert hs])⟩

/-- Whether a set joins an injective image as a further vertex, read in the source. -/
theorem insert_mem_faces_map_iff {f : V → W} (hf : Injective f) {t : Finset V} {x : W} :
    x ∉ t.image f ∧ insert x (t.image f) ∈ (K.map f).faces ↔
      ∃ y, f y = x ∧ y ∉ t ∧ insert y t ∈ K.faces := by
  constructor
  · rintro ⟨hx, u, hu, h⟩
    replace h : u.image f = insert x (t.image f) := h
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (h ▸ mem_insert_self x (t.image f) : x ∈ u.image f)
    refine ⟨y, rfl, fun h => hx (mem_image_of_mem f h), ?_⟩
    rw [← image_insert] at h
    exact image_injective hf h ▸ hu
  · rintro ⟨y, rfl, hy, hyt⟩
    refine ⟨fun h => hy ((Finset.mem_image.1 h).elim fun z hz => hf hz.2 ▸ hz.1), ?_⟩
    rw [← image_insert]
    exact (image_mem_faces_map hf).2 hyt


/-- The positive orderings of the completion: those of `P`, and an ordering of a tetrahedron at
the apex when putting the apex of the tetrahedron of `K` on its base in the place of `g` gives
an ordering outside `P`. -/
def coneOrientation (K L : PreAbstractSimplicialComplex V) (g : V) (P : Set (Fin 4 → V)) :
    Set (Fin 4 → V) :=
  P ∪ {v | Injective v ∧ univ.image v ∈ (K.coneCompletion L g).faces ∧
    ∃ i a, v i = g ∧ Injective (update v i a) ∧ univ.image (update v i a) ∈ K.faces ∧
      update v i a ∉ P}

/-- The list with the entry at `i` replaced by `a`, as a set. -/
theorem image_update_eq {n : ℕ} {v : Fin n → V} (hv : Injective v) (i : Fin n) (a : V) :
    univ.image (update v i a) = insert a ((univ.image v).erase (v i)) := by
  ext z
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_erase]
  constructor
  · rintro ⟨p, rfl⟩
    rcases eq_or_ne p i with rfl | hp
    · exact Or.inl (update_self _ _ _)
    · rw [update_of_ne hp]
      exact Or.inr ⟨hv.ne hp, p, rfl⟩
  · rintro (rfl | ⟨hz, p, rfl⟩)
    · exact ⟨i, update_self _ _ _⟩
    · exact ⟨p, update_of_ne (fun h => hz (congrArg v h)) _ _⟩

/-- An injective list stays injective when an entry is replaced by a point outside the others. -/
theorem injective_update {n : ℕ} {v : Fin n → V} (hv : Injective v) (i : Fin n) {a : V}
    (ha : a ∉ (univ.image v).erase (v i)) : Injective (update v i a) := by
  intro p q hpq
  have key : ∀ p, p ≠ i → v p ≠ a := fun p hp h =>
    ha (mem_erase.2 ⟨h ▸ hv.ne hp, h ▸ mem_image_of_mem v (mem_univ p)⟩)
  simp only [update_apply] at hpq
  split_ifs at hpq with hp hq hq
  · rw [hp, hq]
  · exact absurd hpq.symm (key q hq)
  · exact absurd hpq (key p hp)
  · exact hv hpq

namespace IsManifoldPair

/-- A renaming keeps the properties of a manifold with boundary. -/
theorem map (h : IsManifoldPair K L) {f : V → W} (hf : Injective f) :
    IsManifoldPair (K.map f) (L.map f) := by
  refine ⟨h.finite.image _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact card_image_le.trans (h.card_le s hs)
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, h.le hs, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hst, h4⟩ := h.exists_tetrahedron s hs
    exact ⟨t.image f, ⟨t, ht, rfl⟩, image_subset_image hst,
      by rw [card_image_of_injective _ hf, h4]⟩
  · rintro _ ⟨t, ht, rfl⟩ h3
    rw [card_image_of_injective _ hf] at h3
    obtain ⟨a, ha⟩ := h.apex t ht h3
    refine ⟨f a, fun x => (insert_mem_faces_map_iff hf).trans ?_⟩
    exact ⟨fun ⟨y, hy, hy'⟩ => by rw [← hy, (ha y).1 hy'],
      fun hx => ⟨a, hx.symm, (ha a).2 rfl⟩⟩
  · rintro _ ⟨t, ht, rfl⟩ h3 hL
    rw [card_image_of_injective _ hf] at h3
    obtain ⟨a, b, hab, hiff⟩ := h.two_apexes t ht h3 fun h' => hL ⟨t, h', rfl⟩
    refine ⟨f a, f b, hf.ne hab, fun x => (insert_mem_faces_map_iff hf).trans ?_⟩
    constructor
    · rintro ⟨y, rfl, hy⟩
      exact ((hiff y).1 hy).imp (congrArg f) (congrArg f)
    · rintro (rfl | rfl)
      · exact ⟨a, rfl, (hiff a).2 (Or.inl rfl)⟩
      · exact ⟨b, rfl, (hiff b).2 (Or.inr rfl)⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact card_image_le.trans (h.card_le_three s hs)
  · rintro v ⟨s, hs, hsv : s.image f = {v}⟩
    obtain ⟨y, hy⟩ := (L.isRelLowerSet_faces hs).1
    obtain rfl : f y = v := mem_singleton.1 (hsv ▸ mem_image_of_mem f hy)
    have hy' : ({y} : Finset V) ∈ L.faces :=
      (L.isRelLowerSet_faces hs).2 (singleton_subset_iff.2 hy) (singleton_nonempty y)
    rw [← image_singleton f y, link_map L hf]
    exact (h.isCircle_link y hy').map hf
  · rintro _ ⟨e, he, rfl⟩ h2 a b ha hb
    rw [card_image_of_injective _ hf] at h2
    have hv : ∀ {c : W}, ({c} : Finset W) ∈ ((K.map f).link (e.image f)).faces →
        ∃ c', f c' = c ∧ ({c'} : Finset V) ∈ (K.link e).faces := fun {c} hc => by
      obtain ⟨hce, hc⟩ := mem_vertices_link.1 hc
      obtain ⟨y, hy, hy'⟩ := (insert_mem_faces_map_iff hf).1 ⟨hce, hc⟩
      exact ⟨y, hy, mem_vertices_link.2 hy'⟩
    obtain ⟨a', rfl, ha'⟩ := hv ha
    obtain ⟨b', rfl, hb'⟩ := hv hb
    refine Relation.ReflTransGen.lift f ?_ _ _ (h.connected_link e he h2 a' b' ha' hb')
    intro x y hxy
    rw [link_map K hf]
    exact ⟨_, hxy, by simp [image_insert]⟩

variable (h : IsManifoldPair K L) (hg : ({g} : Finset V) ∉ K.faces)
include h

/-- The completion has finitely many faces, of at most four vertices. -/
theorem finite_and_card_le_coneCompletion :
    (K.coneCompletion L g).faces.Finite ∧ ∀ s ∈ (K.coneCompletion L g).faces, s.card ≤ 4 := by
  refine ⟨?_, ?_⟩
  · refine ((h.finite.union ((h.finite.subset h.le).image (insert g))).union
      (Set.finite_singleton {g})).subset ?_
    rintro s (hs | ⟨-, hs | ⟨rfl, -⟩⟩)
    · exact Or.inl (Or.inl hs)
    · by_cases hgs : g ∈ s
      · exact Or.inl (Or.inr ⟨_, hs, insert_erase hgs⟩)
      · rw [erase_eq_of_notMem hgs] at hs
        exact Or.inl (Or.inl (h.le hs))
    · exact Or.inr rfl
  · rintro s (hs | ⟨-, hs | ⟨rfl, -⟩⟩)
    · exact h.card_le s hs
    · have := h.card_le_three _ hs
      have := pred_card_le_card_erase (a := g) (s := s)
      omega
    · simp

include hg

/-- In the completion every triangle has two apexes. -/
theorem two_apexes_coneCompletion {t : Finset V} (ht : t ∈ (K.coneCompletion L g).faces)
    (h3 : t.card = 3) : ∃ a b, a ≠ b ∧
      ∀ x, (x ∉ t ∧ insert x t ∈ (K.coneCompletion L g).faces) ↔ (x = a ∨ x = b) := by
  by_cases hgt : g ∈ t
  · obtain ⟨e, hge, rfl⟩ : ∃ e, g ∉ e ∧ insert g e = t :=
      ⟨t.erase g, notMem_erase g t, insert_erase hgt⟩
    rw [card_insert_of_notMem hge] at h3
    have he : e ∈ L.faces :=
      (insert_mem_coneCompletion hg hge (card_pos.1 (by omega))).1 ht
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (show e.card = 2 by omega)
    have hv : v ∈ (L.link {u}).vertices :=
      mem_vertices_link.2 ⟨fun hm => huv (mem_singleton.1 hm).symm, by rwa [pair_comm]⟩
    obtain ⟨a, b, hab, hiff⟩ := (h.isCircle_link u ((L.isRelLowerSet_faces he).2
      (by simp) (singleton_nonempty u))).exists_two_neighbours hv
    refine ⟨a, b, hab, fun x => (Iff.intro ?_ ?_).trans (hiff x)⟩
    · rintro ⟨hx, hf⟩
      simp only [mem_insert, mem_singleton, not_or] at hx
      rw [insert_comm] at hf
      have hx' := (insert_mem_coneCompletion hg (by simp [Ne.symm hx.1, mem_insert] at hge ⊢; tauto)
        (insert_nonempty _ _)).1 hf
      refine ⟨hx.2.2, insert_nonempty _ _, ?_, ?_⟩
      · simp [Ne.symm hx.2.1, huv]
      · convert hx' using 1
        ext z; simp; tauto
    · rintro ⟨hxv, -, hdis, hf⟩
      have hxu : x ≠ u := by simp at hdis; tauto
      have hf' : insert x {u, v} ∈ L.faces := by
        convert hf using 1
        ext z; simp; tauto
      have hgf := notMem_of_singleton_notMem hg (h.le hf')
      simp only [mem_insert, mem_singleton, not_or] at hgf ⊢
      refine ⟨⟨Ne.symm hgf.1, hxu, hxv⟩, ?_⟩
      rw [insert_comm]
      exact (insert_mem_coneCompletion hg (by simpa using hgf) (insert_nonempty _ _)).2 hf'
  have htK := (mem_coneCompletion_of_notMem h.le hgt).1 ht
  have hx : ∀ x, x ≠ g →
      (insert x t ∈ (K.coneCompletion L g).faces ↔ insert x t ∈ K.faces) := fun x hx =>
    mem_coneCompletion_of_notMem h.le (by simp [hgt, hx.symm])
  have hgx : insert g t ∈ (K.coneCompletion L g).faces ↔ t ∈ L.faces :=
    insert_mem_coneCompletion hg hgt (card_pos.1 (by omega))
  have hne : ∀ x, insert x t ∈ K.faces → x ≠ g := fun x hK hx =>
    notMem_of_singleton_notMem hg hK (hx ▸ mem_insert_self x t)
  by_cases hL : t ∈ L.faces
  · obtain ⟨a, ha⟩ := h.apex t hL h3
    refine ⟨g, a, (hne a ((ha a).2 rfl).2).symm, fun x => ?_⟩
    rcases eq_or_ne x g with rfl | hxg
    · simp [hgt, hgx.2 hL]
    · simp only [hx x hxg, hxg, false_or]
      exact ha x
  · obtain ⟨a, b, hab, hiff⟩ := h.two_apexes t htK h3 hL
    refine ⟨a, b, hab, fun x => ?_⟩
    rcases eq_or_ne x g with rfl | hxg
    · simp only [hgx, hL, and_false, false_iff, not_or]
      exact ⟨fun e => hne a ((hiff a).2 (Or.inl rfl)).2 e.symm,
        fun e => hne b ((hiff b).2 (Or.inr rfl)).2 e.symm⟩
    · rw [hx x hxg]
      exact hiff x

/-- A complex with boundary, completed by the cone over its boundary, is a singular manifold. -/
theorem isSingularManifold_coneCompletion : (K.coneCompletion L g).IsSingularManifold := by
  obtain ⟨hfin, hcard⟩ := h.finite_and_card_le_coneCompletion (g := g)
  refine ⟨hfin, hcard, fun e he h2 => ?_, fun t ht h3 => ?_⟩
  swap
  · obtain ⟨a, b, hab, hiff⟩ := h.two_apexes_coneCompletion hg ht h3
    refine isTwoPoints_iff.2 ⟨a, b, hab, fun u => ⟨fun hu => ?_, ?_⟩⟩
    · obtain ⟨x, rfl⟩ := card_eq_one.1 (le_antisymm (by
        have := hcard _ hu.2.2
        rw [card_union_of_disjoint hu.2.1, h3] at this
        omega) hu.1.card_pos)
      exact ((hiff x).1 (mem_vertices_link.1 hu)).imp (congrArg _) (congrArg _)
    · rintro (rfl | rfl)
      · exact mem_vertices_link.2 ((hiff a).2 (Or.inl rfl))
      · exact mem_vertices_link.2 ((hiff b).2 (Or.inr rfl))
  by_cases hge : g ∈ e
  · obtain ⟨v, hv⟩ : ∃ v, e.erase g = {v} :=
      card_eq_one.1 (by rw [card_erase_of_mem hge, h2])
    have hgv : v ≠ g := (mem_erase.1 (hv ▸ mem_singleton_self v : v ∈ e.erase g)).1
    obtain rfl : insert g {v} = e := hv ▸ insert_erase hge
    have hvL : ({v} : Finset V) ∈ L.faces :=
      (insert_mem_coneCompletion hg (by simpa using hgv.symm) (singleton_nonempty v)).1 he
    have hlink : (K.coneCompletion L g).link {g, v} = L.link {v} := by
      ext s
      simp only [mem_faces_link, union_insert, disjoint_insert_right]
      constructor
      · rintro ⟨hs, ⟨hgs, hvs⟩, hf⟩
        exact ⟨hs, hvs, (insert_mem_coneCompletion hg (by simp [hgs, hgv.symm])
          (singleton_nonempty v |>.mono subset_union_right)).1 hf⟩
      · rintro ⟨hs, hvs, hf⟩
        have hgf := notMem_of_singleton_notMem hg (h.le hf)
        exact ⟨hs, ⟨fun hm => hgf (mem_union_left _ hm), hvs⟩,
          (insert_mem_coneCompletion hg hgf (hs.mono subset_union_left)).2 hf⟩
    rw [hlink]
    exact h.isCircle_link v hvL
  have heK := (mem_coneCompletion_of_notMem h.le hge).1 he
  refine isCircle_of_two_neighbours
    (hfin.subset fun _ hs => mem_faces_of_mem_faces_link hs) ?_ (fun t ht => ?_) (fun x hx => ?_)
    fun a b ha hb => ?_
  · obtain ⟨t, ht, het, h4⟩ := h.exists_tetrahedron e heK
    exact ⟨_, sdiff_mem_faces_link (Or.inl ht) het (by omega)⟩
  · have := hcard _ ht.2.2
    rw [card_union_of_disjoint ht.2.1] at this
    omega
  · obtain ⟨hxe, hxf⟩ := mem_vertices_link.1 hx
    obtain ⟨a, b, hab, hiff⟩ :=
      h.two_apexes_coneCompletion hg hxf (by rw [card_insert_of_notMem hxe, h2])
    refine ⟨a, b, hab, fun w => ?_⟩
    rw [← hiff w, mem_faces_link]
    simp only [mem_insert, not_or, disjoint_insert_left, disjoint_singleton_left,
      insert_union, singleton_union, insert_nonempty, true_and]
    rw [insert_comm]
    tauto
  · set R := fun x y => ({x, y} : Finset V) ∈ ((K.coneCompletion L g).link e).faces
    have hmono : (K.link e).faces ⊆ ((K.coneCompletion L g).link e).faces :=
      fun _ hs => ⟨hs.1, hs.2.1, Or.inl hs.2.2⟩
    have hstep : ∀ c, ({c} : Finset V) ∈ ((K.coneCompletion L g).link e).faces →
        ∃ c', ({c'} : Finset V) ∈ (K.link e).faces ∧ Relation.ReflTransGen R c c' ∧
          Relation.ReflTransGen R c' c := by
      intro c hc
      rcases eq_or_ne c g with rfl | hcg
      swap
      · refine ⟨c, ?_, .refl, .refl⟩
        obtain ⟨hce, hcf⟩ := mem_vertices_link.1 hc
        exact mem_vertices_link.2 ⟨hce,
          (mem_coneCompletion_of_notMem h.le (by simp [hcg.symm, hge])).1 hcf⟩
      have heL : e ∈ L.faces := (insert_mem_coneCompletion hg hge (card_pos.1 (by omega))).1
        (mem_vertices_link.1 hc).2
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 h2
      obtain ⟨a, b, -, hiff⟩ := (h.isCircle_link u ((L.isRelLowerSet_faces heL).2 (by simp)
        (singleton_nonempty u))).exists_two_neighbours (v := v)
        (mem_vertices_link.2 ⟨fun hm => huv (mem_singleton.1 hm).symm, by rwa [pair_comm]⟩)
      obtain ⟨hav, -, hdis, hf⟩ := (hiff a).2 (Or.inl rfl)
      have hau : a ≠ u := by simp at hdis; tauto
      have haL : insert a {u, v} ∈ L.faces := by
        convert hf using 1
        ext z; simp; tauto
      have hgf := notMem_of_singleton_notMem hg (h.le haL)
      have haf : ({c, a} : Finset V) ∈ ((K.coneCompletion L c).link {u, v}).faces := by
        refine ⟨insert_nonempty _ _, ?_, ?_⟩
        · simp only [mem_insert, mem_singleton, not_or] at hgf
          simp [Ne.symm hau, Ne.symm hav, Ne.symm hgf.2.1, Ne.symm hgf.2.2]
        · rw [insert_union, singleton_union]
          exact (insert_mem_coneCompletion hg hgf (insert_nonempty _ _)).2 haL
      refine ⟨a, mem_vertices_link.2 ⟨?_, h.le haL⟩, .single haf,
        .single (show ({a, c} : Finset V) ∈ _ by rwa [pair_comm a c])⟩
      simp [hau, hav]
    obtain ⟨a', ha', h₁, -⟩ := hstep a ha
    obtain ⟨b', hb', -, h₂⟩ := hstep b hb
    exact (h₁.trans (Relation.ReflTransGen.mono (fun x y hxy => hmono hxy) _ _
      (h.connected_link e heK h2 a' b' ha' hb'))).trans h₂


variable {P : Set (Fin 4 → V)} (hP : K.IsOrientation P)
include hP

omit h hg hP in
/-- Away from the apex the extended orientation is that of the complex. -/
theorem mem_coneOrientation_of_notMem {v : Fin 4 → V} (hv : g ∉ univ.image v) :
    v ∈ coneOrientation K L g P ↔ v ∈ P := by
  refine ⟨?_, Or.inl⟩
  rintro (h' | ⟨-, -, i, a, hi, -⟩)
  · exact h'
  · exact absurd (hi ▸ mem_image_of_mem v (mem_univ i)) hv

/-- At the apex the extended orientation is opposite to that of the tetrahedron of `K` on the
base, of which there is one. -/
theorem exists_mem_coneOrientation_iff {v : Fin 4 → V} (hv : Injective v)
    (hf : univ.image v ∈ (K.coneCompletion L g).faces) {i : Fin 4} (hi : v i = g) :
    ∃ a, Injective (update v i a) ∧ univ.image (update v i a) ∈ K.faces ∧
      (∀ b, b ∉ (univ.image v).erase g → insert b ((univ.image v).erase g) ∈ K.faces → b = a) ∧
      (v ∈ coneOrientation K L g P ↔ update v i a ∉ P) := by
  have hgv : g ∈ univ.image v := hi ▸ mem_image_of_mem v (mem_univ i)
  have hcard : ((univ.image v).erase g).card = 3 := by
    rw [card_erase_of_mem hgv, card_image_of_injective _ hv, card_univ, Fintype.card_fin]
  have hL : (univ.image v).erase g ∈ L.faces := by
    rw [← insert_erase hgv] at hf
    exact (insert_mem_coneCompletion hg (notMem_erase g _) (card_pos.1 (by omega))).1 hf
  obtain ⟨a, ha⟩ := h.apex _ hL hcard
  obtain ⟨haL, haK⟩ := (ha a).2 rfl
  refine ⟨a, injective_update hv i (hi ▸ haL), by rwa [image_update_eq hv, hi],
    fun b hb hbK => (ha b).1 ⟨hb, hbK⟩, ⟨?_, fun hA => Or.inr ⟨hv, hf, i, a, hi,
      injective_update hv i (hi ▸ haL), by rwa [image_update_eq hv, hi], hA⟩⟩⟩
  rintro (h' | ⟨-, -, j, b, hj, hinj, hbK, hb⟩)
  · exact absurd hgv (notMem_of_singleton_notMem hg (hP.1 v h').2)
  · obtain rfl : j = i := hv (hj.trans hi.symm)
    rw [image_update_eq hv, hj] at hbK
    have hb' : b ∉ (univ.image v).erase g := fun hm => by
      obtain ⟨p, -, hp⟩ := mem_image.1 (mem_erase.1 hm).2
      have hpj : p = j := hinj (by
        rw [update_self]
        rcases eq_or_ne p j with rfl | hne
        · rw [update_self]
        · rw [update_of_ne hne, hp])
      exact (mem_erase.1 hm).1 (by rw [← hp, hpj, hj])
    rwa [← (ha b).1 ⟨hb', hbK⟩]

/-- Two tetrahedra at the apex with a common triangle through it get opposite orientations: the
tetrahedra of `K` round the opposite edge join their bases. -/
theorem mem_coneOrientation_iff_notMem {v w : Fin 4 → V} (hv : Injective v)
    (hvf : univ.image v ∈ (K.coneCompletion L g).faces) (hw : Injective w)
    (hwf : univ.image w ∈ (K.coneCompletion L g).faces) (h0 : v 0 ≠ w 0)
    (hoff : ∀ j : Fin 4, j ≠ 0 → v j = w j) {i : Fin 4} (hi0 : i ≠ 0) (hi : v i = g) :
    v ∈ coneOrientation K L g P ↔ w ∉ coneOrientation K L g P := by
  have hwi : w i = g := by rw [← hoff i hi0, hi]
  obtain ⟨a, hainj, haK, -, hvA⟩ := h.exists_mem_coneOrientation_iff hg hP hv hvf hi
  obtain ⟨b, hbinj, hbK, -, hwB⟩ := h.exists_mem_coneOrientation_iff hg hP hw hwf hwi
  rw [hvA, hwB]
  set e : Finset V := ((univ : Finset (Fin 4)) \ {0, i}).image v with he
  set T : V → V → Fin 4 → V := fun x y => update (update v 0 x) i y with hT
  have hpe : ∀ p, p ≠ 0 → p ≠ i → v p ∈ e := fun p hp hp' =>
    mem_image_of_mem v (by simp [hp, hp'])
  have himg : ∀ x y, univ.image (T x y) = {x, y} ∪ e := by
    intro x y
    ext z
    simp only [mem_image, mem_univ, true_and, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨p, rfl⟩
      rcases eq_or_ne p i with rfl | hpi
      · exact Or.inl (Or.inr (update_self _ _ _))
      rcases eq_or_ne p 0 with rfl | hp0
      · exact Or.inl (Or.inl (by simp [T, hpi]))
      · exact Or.inr (by simpa [T, hpi, hp0] using hpe p hp0 hpi)
    · rintro ((rfl | rfl) | hz)
      · exact ⟨0, by simp [T, hi0.symm]⟩
      · exact ⟨i, update_self _ _ _⟩
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
        simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hp
        exact ⟨p, by simp [T, hp.2.1, hp.2.2]⟩
  have hinj : ∀ {x y}, x ∉ e → y ∉ e → x ≠ y → Injective (T x y) := by
    intro x y hx hy hxy p q hpq
    simp only [T, update_apply] at hpq
    split_ifs at hpq <;> first | exact hv hpq | simp_all
  have hTv : T (v 0) g = v := by simp [T, ← hi]
  have hTw : T (w 0) g = w := funext fun p => by
    rcases eq_or_ne p i with rfl | hpi
    · simp [T, hwi]
    rcases eq_or_ne p 0 with rfl | hp0
    · simp [T, hpi]
    · simp [T, hpi, hp0, hoff p hp0]
  have hA : update v i a = T (v 0) a := by simp [T]
  have hB : update w i b = T (w 0) b := by
    funext p
    rcases eq_or_ne p i with rfl | hpi
    · simp [T]
    rcases eq_or_ne p 0 with rfl | hp0
    · simp [T, hpi]
    · simp [T, hpi, hp0, hoff p hp0]
  have he2 : e.card = 2 := by
    rw [he, card_image_of_injective _ hv, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, card_pair hi0.symm]
  have hge : g ∉ e := fun hm => by
    obtain ⟨p, hp, hpg⟩ := mem_image.1 hm
    obtain rfl := hv (hpg.trans hi.symm)
    simp at hp
  have hlink : ∀ {x y}, ({x, y} : Finset V) ∪ e ∈ (K.coneCompletion L g).faces →
      x ∉ e → y ∉ e → ({x, y} : Finset V) ∈ ((K.coneCompletion L g).link e).faces :=
    fun hxy hx hy => ⟨insert_nonempty _ _, by simp [hx, hy], hxy⟩
  have hve : ∀ {u : Fin 4 → V}, Injective u → (∀ j : Fin 4, j ≠ 0 → v j = u j) →
      u 0 ∉ e := fun {u} hu hoff' hm => by
    obtain ⟨p, hp, hpu⟩ := mem_image.1 hm
    have hp0 : p ≠ 0 := fun h' => by simp [h'] at hp
    exact hp0 (hu ((hoff' p hp0).symm.trans hpu))
  have hsing := h.isSingularManifold_coneCompletion hg
  obtain ⟨n, c, hn, hc, hfaces⟩ := hsing.2.2.1 e
    ((PreAbstractSimplicialComplex.isRelLowerSet_faces _ hvf).2 (image_subset_image
      (subset_univ _)) (card_pos.1 (by omega))) he2
  have hedge : ∀ {x y : V}, x ≠ y → ({x, y} : Finset V) ∈
      ((K.coneCompletion L g).link e).faces →
      ∃ j : ZMod n, x = c j ∧ y = c (j + 1) ∨ x = c (j + 1) ∧ y = c j := by
    intro x y hxy hmem
    rw [hfaces] at hmem
    obtain ⟨j, hj | hj⟩ := hmem
    · have := congrArg Finset.card hj
      rw [card_pair hxy, card_singleton] at this
      omega
    · have hx : x = c j ∨ x = c (j + 1) := by simpa using (hj ▸ mem_insert_self x {y} :
        x ∈ ({c j, c (j + 1)} : Finset V))
      have hy : y = c j ∨ y = c (j + 1) := by
        simpa using (hj ▸ mem_insert_of_mem (mem_singleton_self y) :
          y ∈ ({c j, c (j + 1)} : Finset V))
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | exact ⟨j, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨j, Or.inr ⟨rfl, rfl⟩⟩
  have hmemc : ∀ j : ZMod n, c j ∉ e ∧
      ({c j, c (j + 1)} : Finset V) ∪ e ∈ (K.coneCompletion L g).faces := fun j => by
    have hj : ({c j, c (j + 1)} : Finset V) ∈ ((K.coneCompletion L g).link e).faces := by
      rw [hfaces]
      exact ⟨j, Or.inr rfl⟩
    exact ⟨disjoint_left.1 hj.2.1 (mem_insert_self _ _), hj.2.2⟩
  -- the two neighbours of the apex
  have hgv : ∀ {u : Fin 4 → V}, Injective u → univ.image u ∈ (K.coneCompletion L g).faces →
      (∀ j : Fin 4, j ≠ 0 → v j = u j) → T (u 0) g = u →
      u 0 ≠ g ∧ ({g, u 0} : Finset V) ∈ ((K.coneCompletion L g).link e).faces := by
    intro u hu huf hoff' hTu
    refine ⟨fun h' => hi0 (hu ((hoff' i hi0).symm.trans (hi.trans h'.symm))), ?_⟩
    rw [pair_comm]
    exact hlink (by rwa [← himg, hTu]) (hve hu hoff') hge
  obtain ⟨hv0, hv0g⟩ := hgv hv hvf (fun _ _ => rfl) hTv
  obtain ⟨hw0, hw0g⟩ := hgv hw hwf hoff hTw
  obtain ⟨j, hj⟩ : ∃ j : ZMod n, g = c j := by
    obtain ⟨j, ⟨hj, -⟩ | ⟨hj, -⟩⟩ := hedge hv0.symm hv0g
    · exact ⟨j, hj⟩
    · exact ⟨j + 1, hj⟩
  have hnb : ∀ {p : ZMod n} {y : V}, c p ≠ y → ({c p, y} : Finset V) ∈
      ((K.coneCompletion L g).link e).faces → y = c (p + 1) ∨ y = c (p - 1) := by
    intro p y hpy hmem
    obtain ⟨q, ⟨hq, rfl⟩ | ⟨hq, rfl⟩⟩ := hedge hpy hmem
    · exact Or.inl (by rw [hc hq])
    · exact Or.inr (by rw [hc hq, add_sub_cancel_right])
  have hapex : ∀ {u : Fin 4 → V} {a : V}, T (u 0) a = update u i a →
      univ.image (update u i a) ∈ K.faces → u 0 ∉ e → Injective (update u i a) →
      u 0 ≠ a ∧ a ≠ g ∧ ({u 0, a} : Finset V) ∈ ((K.coneCompletion L g).link e).faces := by
    intro u a hTu huK hue huinj
    have hae : a ∉ e := fun hm => by
      obtain ⟨p, hp, hpa⟩ := mem_image.1 hm
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hp
      rw [← hTu] at huinj
      exact hp.2.2 (huinj (by simp [T, hp.2.1, hp.2.2, hpa]))
    refine ⟨fun h' => hi0 (huinj (by simp [hi0.symm, h'] : update u i a i = update u i a 0)),
      fun h' => notMem_of_singleton_notMem hg huK ?_,
      hlink (by rw [← himg, hTu]; exact Or.inl huK) hue hae⟩
    exact h' ▸ mem_image.2 ⟨i, mem_univ _, update_self _ _ _⟩
  obtain ⟨hva, hag, hvaf⟩ := hapex hA.symm haK (hve hv fun _ _ => rfl) hainj
  obtain ⟨hwb, hbg, hwbf⟩ := hapex hB.symm hbK (hve hw hoff) hbinj
  have hK : ∀ p : ZMod n, c p ≠ g → c (p + 1) ≠ g →
      Injective (T (c p) (c (p + 1))) ∧ univ.image (T (c p) (c (p + 1))) ∈ K.faces :=
    fun p hp hp' => by
    refine ⟨hinj (hmemc p).1 (hmemc _).1 fun h' => ZMod.add_one_ne_self hn p (hc h').symm, ?_⟩
    rw [himg]
    exact (mem_coneCompletion_of_notMem h.le
      (by simp [hp.symm, hp'.symm, hge])).1 (hmemc p).2
  have hswap : ∀ p : ZMod n, c p ≠ g → c (p + 1) ≠ g →
      (T (c (p + 1)) (c p) ∈ P ↔ T (c p) (c (p + 1)) ∉ P) := by
    intro p hp hp'
    obtain ⟨hi', hf'⟩ := hK p hp hp'
    have h2 := hP.2.1 _ hi' hf' (Equiv.swap 0 i)
    rw [Equiv.Perm.sign_swap hi0.symm] at h2
    have hcomp : T (c p) (c (p + 1)) ∘ Equiv.swap 0 i = T (c (p + 1)) (c p) := funext fun q => by
      rcases eq_or_ne q i with rfl | hqi
      · simp [T, hi0.symm]
      rcases eq_or_ne q 0 with rfl | hq0
      · simp [T, hqi]
      · simp [T, hqi, hq0, Equiv.swap_apply_of_ne_of_ne hq0 hqi]
    rw [hcomp] at h2
    simpa using h2
  have hstep : ∀ p : ZMod n, c p ≠ g → c (p + 1) ≠ g → c (p + 1 + 1) ≠ g →
      (T (c p) (c (p + 1)) ∈ P ↔ T (c (p + 1)) (c (p + 1 + 1)) ∈ P) := by
    intro p hp hp1 hp2
    obtain ⟨hi₁, hf₁⟩ := hK p hp hp1
    obtain ⟨hi₂, hf₂⟩ := hK (p + 1) hp1 hp2
    have h3 := hP.2.2.1 _ (T (c (p + 1 + 1)) (c (p + 1))) hi₁ hf₁
      (hinj (hmemc _).1 (hmemc _).1 fun h' => ZMod.add_one_ne_self hn (p + 1) (hc h'))
      (by rwa [himg, pair_comm, ← himg]) ?_ fun q hq => ?_
    · rw [h3, hswap _ hp1 hp2, not_not]
    · simp only [T, ne_eq, hi0.symm, not_false_eq_true, update_of_ne, update_self]
      intro h'
      refine ZMod.add_one_ne_sub_one hn (p + 1) ?_
      rw [add_sub_cancel_right]
      exact (hc h').symm
    · rcases eq_or_ne q i with rfl | hqi
      · simp [T]
      · simp [T, hqi, hq]
  have hne : ∀ k : ℕ, 1 ≤ k → k < n → c (j + k) ≠ g := by
    intro k hk hkn h'
    have h0 : ((k : ℕ) : ZMod n) = 0 := add_eq_left.1 (hc (h'.trans hj))
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd hk h0) (not_le.2 hkn)
  have hchain : ∀ k : ℕ, k + 3 ≤ n →
      (T (c (j + 1)) (c (j + 1 + 1)) ∈ P ↔
        T (c (j + (k + 1 : ℕ))) (c (j + (k + 1 : ℕ) + 1)) ∈ P) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h1 := hne (k + 1) (by omega) (by omega)
      have h2 := hne (k + 2) (by omega) (by omega)
      have h3 := hne (k + 3) (by omega) (by omega)
      push_cast at h1 h2 h3 ih ⊢
      rw [ih (by omega), hstep (j + (↑k + 1)) h1 (by convert h2 using 2; ring)
        (by convert h3 using 2; ring)]
      ring_nf
  have hkey : T (c (j + 1)) (c (j + 1 + 1)) ∈ P ↔ T (c (j - 1)) (c (j - 1 - 1)) ∉ P := by
    have hcast : j + ((n - 3 + 1 : ℕ) : ZMod n) = j - 1 - 1 := by
      have : ((n - 3 + 1 + 2 : ℕ) : ZMod n) = 0 := by
        rw [show n - 3 + 1 + 2 = n by omega, ZMod.natCast_self]
      push_cast at this ⊢
      linear_combination this
    have hsub : j - 1 - 1 + 1 = j - 1 := sub_add_cancel _ _
    rw [hchain (n - 3) (by omega), hcast, hsub]
    have h1 := hne (n - 3 + 1) (by omega) (by omega)
    have h2 : c (j - 1 - 1 + 1) ≠ g := fun h' => by
      have h0 := hc (h'.trans hj)
      rw [hsub] at h0
      exact ZMod.add_one_ne_self hn (j - 1) (by rw [sub_add_cancel]; exact h0.symm)
    rw [hcast] at h1
    have := hswap _ h1 h2
    rw [hsub] at this
    rw [this, not_not]
  rw [hA, hB]
  subst hj
  rcases hnb hv0.symm hv0g with hv' | hv' <;> rcases hnb hw0.symm hw0g with hw' | hw'
  · exact absurd (hv'.trans hw'.symm) h0
  · rw [hv'] at hva hvaf
    rw [hw'] at hwb hwbf
    rcases hnb hva hvaf with ha' | ha'
    swap
    · exact absurd (by rwa [add_sub_cancel_right] at ha') hag
    rcases hnb hwb hwbf with hb' | hb'
    · exact absurd (by rwa [sub_add_cancel] at hb') hbg
    rw [hv', hw', ha', hb', hkey]
  · rw [hv'] at hva hvaf
    rw [hw'] at hwb hwbf
    rcases hnb hva hvaf with ha' | ha'
    · exact absurd (by rwa [sub_add_cancel] at ha') hag
    rcases hnb hwb hwbf with hb' | hb'
    swap
    · exact absurd (by rwa [add_sub_cancel_right] at hb') hbg
    rw [hv', hw', ha', hb', hkey]
    tauto
  · exact absurd (hv'.trans hw'.symm) h0

/-- The extended orientation orients the completion. -/
theorem isOrientation_coneOrientation :
    (K.coneCompletion L g).IsOrientation (coneOrientation K L g P) := by
  obtain ⟨hfin, hcard⟩ := h.finite_and_card_le_coneCompletion (g := g)
  refine ⟨?_, fun v hv hvf π => ?_, fun v w hv hvf hw hwf h0 hoff => ?_, hfin, hcard⟩
  · rintro v (hv | hv)
    · exact ⟨(hP.1 v hv).1, Or.inl (hP.1 v hv).2⟩
    · exact ⟨hv.1, hv.2.1⟩
  · have himg : univ.image (v ∘ π) = univ.image v := by
      rw [← image_image, image_univ_equiv]
    by_cases hgv : g ∈ univ.image v
    · obtain ⟨i, -, hi⟩ := mem_image.1 hgv
      obtain ⟨a, hainj, haK, -, hA⟩ := h.exists_mem_coneOrientation_iff hg hP hv hvf hi
      obtain ⟨b, -, hbK, huniq, hB⟩ := h.exists_mem_coneOrientation_iff hg hP
        (hv.comp π.injective) (by rwa [himg]) (i := π.symm i) (by simp [hi])
      have hab : a = b := by
        refine huniq a (fun hm => ?_) ?_
        · obtain ⟨hag, hm⟩ := mem_erase.1 hm
          obtain ⟨p, -, hp⟩ := mem_image.1 (himg ▸ hm)
          have : p = i := hainj (by
            rcases eq_or_ne p i with rfl | hne
            · rfl
            · rw [update_of_ne hne, update_self, hp])
          exact hag (by rw [← hp, this, hi])
        · rw [himg]
          rwa [image_update_eq hv, hi] at haK
      subst hab
      have hcomp : update (v ∘ π) (π.symm i) a = update v i a ∘ π :=
        (update_comp_equiv v π i a).symm
      rw [hA, hB, hcomp, hP.2.1 _ hainj haK π]
      tauto
    · rw [mem_coneOrientation_of_notMem hgv, mem_coneOrientation_of_notMem (by rwa [himg])]
      exact hP.2.1 v hv ((mem_coneCompletion_of_notMem h.le hgv).1 hvf) π
  · by_cases hgi : ∃ i : Fin 4, i ≠ 0 ∧ v i = g
    · obtain ⟨i, hi0, hi⟩ := hgi
      exact h.mem_coneOrientation_iff_notMem hg hP hv hvf hw hwf h0 hoff hi0 hi
    push Not at hgi
    have key : ∀ {v w : Fin 4 → V}, Injective v → univ.image v ∈ (K.coneCompletion L g).faces →
        Injective w → univ.image w ∈ (K.coneCompletion L g).faces → v 0 = g → w 0 ≠ g →
        (∀ i : Fin 4, i ≠ 0 → v i = w i) →
        g ∉ univ.image w ∧ (v ∈ coneOrientation K L g P ↔ w ∉ P) := by
      intro v w hv hvf hw hwf hv0 hw0 hoff
      have hgw : g ∉ univ.image w := fun hm => by
        obtain ⟨p, -, hp⟩ := mem_image.1 hm
        rcases eq_or_ne p 0 with rfl | hp0
        · exact hw0 hp
        · exact hp0 (hv (((hoff p hp0).trans hp).trans hv0.symm))
      obtain ⟨a, -, -, huniq, hA⟩ := h.exists_mem_coneOrientation_iff hg hP hv hvf hv0
      have hupd : update v 0 (w 0) = w := funext fun p => by
        rcases eq_or_ne p 0 with rfl | hp0
        · exact update_self _ _ _
        · rw [update_of_ne hp0, hoff p hp0]
      have hwa : w 0 = a := by
        refine huniq _ (fun hm => ?_) ?_
        · obtain ⟨p, -, hp⟩ := mem_image.1 (mem_erase.1 hm).2
          rcases eq_or_ne p 0 with rfl | hp0
          · exact hw0 (hp.symm.trans hv0)
          · exact hp0 (hw ((hoff p hp0).symm.trans hp))
        · rw [← hv0, ← image_update_eq hv, hupd]
          exact (mem_coneCompletion_of_notMem h.le hgw).1 hwf
      rw [← hwa, hupd] at hA
      exact ⟨hgw, hA⟩
    by_cases hv0 : v 0 = g
    · obtain ⟨hgw, hA⟩ := key hv hvf hw hwf hv0 (fun h' => h0 (hv0.trans h'.symm)) hoff
      rw [hA, mem_coneOrientation_of_notMem hgw]
    by_cases hw0 : w 0 = g
    · obtain ⟨hgv, hB⟩ := key hw hwf hv hvf hw0 hv0 fun i hi => (hoff i hi).symm
      rw [hB, mem_coneOrientation_of_notMem hgv, not_not]
    have hgv : g ∉ univ.image v := by
      simp only [mem_image, mem_univ, true_and, not_exists]
      intro p
      rcases eq_or_ne p 0 with rfl | hp0
      · exact hv0
      · exact hgi p hp0
    have hgw : g ∉ univ.image w := by
      simp only [mem_image, mem_univ, true_and, not_exists]
      intro p
      rcases eq_or_ne p 0 with rfl | hp0
      · exact hw0
      · exact hoff p hp0 ▸ hgi p hp0
    rw [mem_coneOrientation_of_notMem hgv, mem_coneOrientation_of_notMem hgw]
    exact hP.2.2.1 v w hv ((mem_coneCompletion_of_notMem h.le hgv).1 hvf) hw
      ((mem_coneCompletion_of_notMem h.le hgw).1 hwf) h0 hoff

end IsManifoldPair

end PreAbstractSimplicialComplex
