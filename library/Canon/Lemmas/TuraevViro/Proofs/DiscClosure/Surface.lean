/-
The complex of a closure by discs is a surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.ClosureUnique
import Canon.Lemmas.StateSum.Swap
import Canon.Lemmas.TuraevViro.Proofs.DiscClosure.Triangles

/-!
# The complex of a closure by discs is a surface

A closure by discs `S : TuraevViro.DiscClosure K P v` turns about every vertex of `K` and passes at
most one disc there, so that the triangles at the vertex form one chain.  Hence `K` is a
triangulation of a surface with boundary.

## Main results

* `TuraevViro.DiscClosure.isCombinatorialManifoldWithBoundary`: the standard realisation of `K` is a
  combinatorial surface with boundary.
-/

noncomputable section

namespace TuraevViro.DiscClosure

open PreAbstractSimplicialComplex Finset ShortProofs.TuraevViro Canon.TriangleSurface
open Published2.Links.TriangleSurface (complex mem_complex)

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}

/-- The ends of a side of a triangle are vertices of it. -/
theorem side_subset_verts (t : K.OrdTriangle) (b : Bool) (i : Fin 3) :
    {(t.side b i).1.1, (t.side b i).1.2} ⊆ t.verts := by
  cases b <;> fin_cases i <;>
    simp [OrdTriangle.verts, OrdTriangle.side, Dart.swap, insert_subset_iff]

/-- Every edge of a triangle is a side of it in one of its two directions. -/
theorem exists_side (t : K.OrdTriangle) (b : Bool) {d : K.Dart} (hd : {d.1.1, d.1.2} ⊆ t.verts) :
    ∃ i, t.side b i = d ∨ t.side b i = d.swap := by
  obtain ⟨⟨a, b', c⟩, hab, hbc, hf⟩ := t
  obtain ⟨⟨x, y⟩, hxy, hxyf⟩ := d
  simp only [OrdTriangle.verts, insert_subset_iff, singleton_subset_iff, mem_insert,
    mem_singleton] at hd
  obtain ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ := hd <;> first
    | exact absurd rfl hxy
    | (cases b <;> first
        | exact ⟨0, Or.inl rfl⟩
        | exact ⟨0, Or.inr rfl⟩
        | exact ⟨1, Or.inl rfl⟩
        | exact ⟨1, Or.inr rfl⟩
        | exact ⟨2, Or.inl rfl⟩
        | exact ⟨2, Or.inr rfl⟩)

/-- At every vertex of a triangle one of its sides starts. -/
theorem exists_side_fst (t : K.OrdTriangle) (b : Bool) {x : Fin n} (hx : x ∈ t.verts) :
    ∃ i, (t.side b i).1.1 = x := by
  simp only [OrdTriangle.verts, mem_insert, mem_singleton] at hx
  obtain rfl | rfl | rfl := hx <;> cases b <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

/-- The two directions of an edge are not both sides of a triangle. -/
theorem side_ne_swap (t : K.OrdTriangle) (b : Bool) (i j : Fin 3) :
    t.side b i ≠ (t.side b j).swap := by
  obtain ⟨⟨a, b', c⟩, hab, hbc, hf⟩ := t
  intro h
  have h₁ := congrArg (fun d : K.Dart => d.1.1) h
  have h₂ := congrArg (fun d : K.Dart => d.1.2) h
  simp only at hab hbc
  cases b <;> fin_cases i <;> fin_cases j <;> simp [OrdTriangle.side, Dart.swap] at h₁ h₂ <;> order

variable (S : DiscClosure K P v)

/-- A dart with a triangle on its left is an edge of it. -/
theorem subset_verts_of_face {d : K.Dart} {t : K.OrdTriangle} (h : S.face d = .inl t) :
    {d.1.1, d.1.2} ⊆ t.verts := by
  obtain ⟨t', i, rfl⟩ := isTriangleSide_of_face S h
  rw [face_triangle_side] at h
  obtain rfl := Sum.inl_injective h
  exact side_subset_verts _ _ _

/-- A triangle at an edge is the 2-cell on one of its sides. -/
theorem face_eq_or_face_swap_eq {d : K.Dart} {t : K.OrdTriangle} (h : {d.1.1, d.1.2} ⊆ t.verts) :
    S.face d = .inl t ∨ S.face d.swap = .inl t := by
  classical
  obtain ⟨i, hi | hi⟩ := exists_side t (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) h
  · exact .inl (hi ▸ face_triangle_side S t i)
  · exact .inr (hi ▸ face_triangle_side S t i)

/-- The two sides of an edge do not lie in one triangle. -/
theorem face_swap_ne {d : K.Dart} {t : K.OrdTriangle} (h : S.face d = .inl t) :
    S.face d.swap ≠ .inl t := by
  intro h'
  obtain ⟨t₁, i, hi⟩ := isTriangleSide_of_face S h
  obtain ⟨t₂, j, hj⟩ := isTriangleSide_of_face S h'
  rw [← hi, face_triangle_side] at h
  rw [← hj, face_triangle_side] at h'
  obtain rfl := Sum.inl_injective h
  obtain rfl := Sum.inl_injective h'
  exact side_ne_swap _ _ _ _ (hi.trans (by rw [hj, Dart.swap_swap]))

include S in
/-- Every edge lies in a triangle. -/
theorem exists_subset_verts (d : K.Dart) : ∃ t : K.OrdTriangle, {d.1.1, d.1.2} ⊆ t.verts := by
  rcases h : S.face d with t | j
  · exact ⟨t, S.subset_verts_of_face h⟩
  · obtain ⟨t, ht⟩ := S.disc_opposite d j h
    refine ⟨t, ?_⟩
    rw [pair_comm]
    exact S.subset_verts_of_face ht

/-- The next dart about a vertex starts at it. -/
theorem rot_fst (d : K.Dart) : (S.rot d).1.1 = d.1.1 :=
  ((S.vert_eq_iff d (S.rot d)).2 ⟨1, by rw [zpow_one]⟩).symm

/-- The 2-cell to the left of a dart is to the right of the next dart about its first vertex. -/
theorem face_swap_rot (d : K.Dart) : S.face (S.rot d).swap = S.face d := by
  refine (S.face_eq_iff _ _).2 ⟨1, ?_⟩
  rw [zpow_one, Equiv.Perm.mul_apply, Dart.flip_apply, Dart.swap_swap]
  exact S.rot.symm_apply_apply d

/-- The triangles are the sets of vertices of the ordered triangles. -/
theorem mem_triangles_iff {s : Finset (Fin n)} :
    s ∈ triangles K ↔ ∃ t : K.OrdTriangle, t.verts = s := by
  rw [mem_triangles]
  exact ⟨fun h => OrdTriangle.exists_verts_eq h.1 h.2,
    fun ⟨t, ht⟩ => ht ▸ ⟨t.verts_mem, t.card_verts⟩⟩

include S in
/-- Every simplex lies in a triangle. -/
theorem exists_triangle_of_mem {s : Finset (Fin n)} (hs : s ∈ K.faces) :
    ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3 := by
  have h3 := S.card_le_three s hs
  have hpos := (K.isRelLowerSet_faces hs).1.card_pos
  obtain h | h | h : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  · obtain ⟨x, rfl⟩ := card_eq_one.1 h
    obtain ⟨d, rfl⟩ := S.vert_surjective x
    obtain ⟨t, ht⟩ := S.exists_subset_verts d
    exact ⟨_, t.verts_mem, (singleton_subset_iff.2 (mem_insert_self _ _)).trans ht, t.card_verts⟩
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h
    obtain ⟨t, ht⟩ := S.exists_subset_verts ⟨(x, y), hxy, hs⟩
    exact ⟨_, t.verts_mem, ht, t.card_verts⟩
  · exact ⟨s, hs, subset_rfl, h⟩

include S in
/-- An edge lies in at most two triangles. -/
theorem degree_le (d : K.Dart) : degree (triangles K) {d.1.1, d.1.2} ≤ 2 := by
  classical
  let g : K.OrdTriangle ⊕ ι → Finset (Fin n) := Sum.elim OrdTriangle.verts fun _ => ∅
  refine (card_le_card (t := ({S.face d, S.face d.swap} : Finset _).image g) fun s hs => ?_).trans
    (card_image_le.trans card_le_two)
  obtain ⟨hs, hds⟩ := mem_filter.1 hs
  obtain ⟨t, rfl⟩ := mem_triangles_iff.1 hs
  obtain h | h := S.face_eq_or_face_swap_eq hds
  · exact mem_image.2 ⟨_, mem_insert_self _ _, congrArg g h⟩
  · exact mem_image.2 ⟨_, mem_insert_of_mem (mem_singleton_self _), congrArg g h⟩

/-- Triangles that follow each other about a vertex have an edge at it in common. -/
theorem adj_of_face {d : K.Dart} {t t' : K.OrdTriangle} (h : S.face d = .inl t)
    (h' : S.face (S.rot d) = .inl t') :
    Adj (triangles K) (d.1.1 ∈ ·) t.verts t'.verts := by
  have hs := S.subset_verts_of_face h'
  have ht' : t'.verts ∈ triangles K := mem_triangles_iff.2 ⟨t', rfl⟩
  refine ⟨mem_triangles_iff.2 ⟨t, rfl⟩, ht', {(S.rot d).1.1, (S.rot d).1.2},
    mem_edges.2 ⟨card_pair (S.rot d).2.1, _, ht', hs⟩, ?_, ?_, hs⟩
  · rw [S.rot_fst]
    exact mem_insert_self _ _
  · rw [pair_comm]
    exact S.subset_verts_of_face ((S.face_swap_rot d).trans h)

/-- Triangles that follow each other about a vertex are joined. -/
theorem reflTransGen_pow {g : K.Dart} {t₁ : K.OrdTriangle} (h₁ : S.face (S.rot g) = .inl t₁) :
    ∀ k : ℕ, (∀ i, i ≤ k → ∃ t, S.face ((S.rot ^ (i + 1)) g) = .inl t) →
      ∀ t, S.face ((S.rot ^ (k + 1)) g) = .inl t →
        Relation.ReflTransGen (Adj (triangles K) (g.1.1 ∈ ·)) t₁.verts t.verts
  | 0, _, t, ht => by
    rw [zero_add, pow_one, h₁] at ht
    rw [Sum.inl_injective ht]
  | k + 1, h, t, ht => by
    obtain ⟨t', ht'⟩ := h k (Nat.le_succ k)
    refine (reflTransGen_pow h₁ k (fun i hi => h i (hi.trans (Nat.le_succ k))) t' ht').tail ?_
    have hg : ((S.rot ^ (k + 1)) g).1.1 = g.1.1 :=
      (S.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (.refl _ _))
    have := S.adj_of_face ht' (by rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact ht)
    rwa [hg] at this

/-- At most one dart that starts at a vertex has a disc on its left. -/
theorem exists_start (x : Fin n) :
    ∃ g : K.Dart, g.1.1 = x ∧ ∀ d j, d.1.1 = x → S.face d = .inr j → d = g := by
  by_cases h : ∃ g j, g.1.1 = x ∧ S.face g = .inr j
  · obtain ⟨g, j, hg, hj⟩ := h
    exact ⟨g, hg, fun d j' hd hj' => S.disc_vertex_inj d g j' j hj' hj (hd.trans hg.symm)⟩
  · obtain ⟨g, hg⟩ := S.vert_surjective x
    exact ⟨g, hg, fun d j hd hj => (h ⟨d, j, hd, hj⟩).elim⟩

/-- From the dart of `exists_start` every triangle at the vertex is reached before any disc. -/
theorem exists_pow {g d : K.Dart} (hg : ∀ d j, d.1.1 = g.1.1 → S.face d = .inr j → d = g)
    (hd : d.1.1 = g.1.1) {t : K.OrdTriangle} (ht : S.face d = .inl t) :
    ∃ k : ℕ, (S.rot ^ (k + 1)) g = d ∧ ∀ i, i ≤ k → ∃ t, S.face ((S.rot ^ (i + 1)) g) = .inl t := by
  classical
  have hex : ∃ k : ℕ, (S.rot ^ (k + 1)) g = d := by
    obtain ⟨i, hi, -, h⟩ := ((S.vert_eq_iff g d).1 hd.symm).exists_pow_eq''
    exact ⟨i - 1, by rwa [Nat.sub_add_cancel hi]⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => ?_⟩
  obtain hi | rfl := hi.lt_or_eq
  · rcases h : S.face ((S.rot ^ (i + 1)) g) with t' | j
    · exact ⟨t', rfl⟩
    have hgi : ((S.rot ^ (i + 1)) g).1.1 = g.1.1 :=
      (S.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (.refl _ _))
    have hfix := hg _ j hgi h
    refine absurd (Nat.find_min' hex (m := Nat.find hex - (i + 1)) ?_) (by omega)
    have hsum : Nat.find hex - (i + 1) + 1 + (i + 1) = Nat.find hex + 1 := by omega
    refine (congrArg (fun y => (S.rot ^ (Nat.find hex - (i + 1) + 1)) y) hfix.symm).trans ?_
    rw [← Equiv.Perm.mul_apply, ← pow_add, hsum]
    exact Nat.find_spec hex
  · exact ⟨t, by rw [Nat.find_spec hex]; exact ht⟩

include S in
/-- The triangles at a vertex are joined through edges at it. -/
theorem star_connected (x : Fin n) (s : Finset (Fin n)) (hs : s ∈ triangles K) (hxs : x ∈ s)
    (t : Finset (Fin n)) (ht : t ∈ triangles K) (hxt : x ∈ t) :
    Relation.ReflTransGen (Adj (triangles K) (x ∈ ·)) s t := by
  classical
  obtain ⟨g, rfl, hg⟩ := S.exists_start x
  obtain ⟨s, rfl⟩ := mem_triangles_iff.1 hs
  obtain ⟨t, rfl⟩ := mem_triangles_iff.1 ht
  have key (t : K.OrdTriangle) (hx : g.1.1 ∈ t.verts) : ∃ t₁, S.face (S.rot g) = .inl t₁ ∧
      Relation.ReflTransGen (Adj (triangles K) (g.1.1 ∈ ·)) t₁.verts t.verts := by
    obtain ⟨i, hi⟩ := exists_side_fst t (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) hx
    obtain ⟨k, hk, hk'⟩ := S.exists_pow hg hi (face_triangle_side S t i)
    obtain ⟨t₁, h₁⟩ := hk' 0 (Nat.zero_le k)
    rw [zero_add, pow_one] at h₁
    exact ⟨t₁, h₁, S.reflTransGen_pow h₁ k hk' t (by rw [hk, face_triangle_side])⟩
  obtain ⟨t₁, h₁, hs⟩ := key s hxs
  obtain ⟨t₂, h₂, ht⟩ := key t hxt
  obtain rfl := Sum.inl_injective (h₁.symm.trans h₂)
  have : Std.Symm (Adj (triangles K) (g.1.1 ∈ ·)) :=
    ⟨fun _ _ ⟨h, h', e, he, hxe, h₁, h₂⟩ => ⟨h', h, e, he, hxe, h₂, h₁⟩⟩
  exact (Std.Symm.symm _ _ hs).trans ht

include S in
/-- The triangles of the complex form a surface. -/
theorem isSurface : IsSurface (triangles K) where
  card_eq t ht := by
    obtain ⟨t, rfl⟩ := mem_triangles_iff.1 ht
    exact t.card_verts
  degree_le e he := by
    obtain ⟨he, t, ht, het⟩ := mem_edges.1 he
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 he
    obtain ⟨t, rfl⟩ := mem_triangles_iff.1 ht
    exact S.degree_le ⟨(x, y), hxy,
      (K.isRelLowerSet_faces t.verts_mem).2 het (insert_nonempty _ _)⟩
  star_connected := S.star_connected

include S in
/-- **The complex of a closure by discs** is a combinatorial surface with boundary. -/
theorem isCombinatorialManifoldWithBoundary :
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).IsCombinatorialManifoldWithBoundary 2 := by
  have h := (Published2.Links.TriangleSurface.isSurface_iff.1 S.isSurface).2
  rwa [complex_triangles fun _ => S.exists_triangle_of_mem] at h

end TuraevViro.DiscClosure

end
