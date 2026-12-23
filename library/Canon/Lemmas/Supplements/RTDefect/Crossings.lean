/-
Triangles of decorated spheres across edges.
-/
import Canon.Lemmas.FurtherNotions.DefectData.UnderlyingIso
import Canon.Lemmas.FurtherNotions.RTDefect.SphereCycles

/-!
# Paths on decorated spheres and the triangles around them

A path does not separate the triangles of a sphere: one comes from every triangle to every other one
across edges outside of the path.  So two vertices can be joined by a new path of edges in the
regions that does not meet the first one, after the edges that it crosses have been cut.

## Main definitions

* `Supplements.AreJoined S A s t`: the triangles `s` and `t` have a common edge outside of `A`.
* `Supplements.IsEdgeCut B S S'`: an edge of `S` outside of `B` is cut in `S'`.

## Main results

* `Supplements.reflTransGen_areJoined`: a path does not separate the triangles.
* `Supplements.exists_connection`: two vertices are joined by edges in the regions.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex FurtherNotions.RTDefect

universe u

namespace Supplements

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1}

/-- Two triangles with a common edge outside the set `A`. -/
def AreJoined (S : StratifiedComplex L 1) (A : Set (Finset ℕ)) (s t : Finset ℕ) : Prop :=
  s ∈ facesOf S 3 ∧ t ∈ facesOf S 3 ∧ (s ∩ t).card = 2 ∧ s ∩ t ∉ A

instance {A : Set (Finset ℕ)} : Std.Symm (AreJoined S A) :=
  ⟨fun s t h => ⟨h.2.1, h.1, inter_comm s t ▸ h.2.2⟩⟩

/-- The edges of a path. -/
def pathEdges (l : List ℕ) : Set (Finset ℕ) :=
  {e | ∃ u v, [u, v] <:+: l ∧ e = {u, v}}

section Vertex

variable {v : ℕ} (C : CyclicOrder (S.link v)) {A : Set (Finset ℕ)}

theorem vertex_ne_add_two (i : ℕ) : C.vertex i ≠ C.vertex (i + 2) := fun h => by
  have h₃ := C.three_le
  have h := (Nat.modEq_iff_dvd' (by omega : i ≤ i + 2)).1 (C.vertex_eq_iff.1 h)
  have := Nat.le_of_dvd (by omega) h
  omega

/-- The triangles on both sides of an edge at a vertex. -/
theorem areJoined_vertex {i : ℕ} (h : {v, C.vertex (i + 1)} ∉ A) :
    AreJoined S A {v, C.vertex i, C.vertex (i + 1)} {v, C.vertex (i + 1), C.vertex (i + 2)} := by
  have h₀ := C.vertex_ne_succ i
  have h₁ := C.vertex_ne_succ (i + 1)
  have h₂ := vertex_ne_add_two C i
  have h₃ := ne_vertex C i
  have h₄ := ne_vertex C (i + 1)
  have h₅ := ne_vertex C (i + 2)
  have he : ({v, C.vertex i, C.vertex (i + 1)} : Finset ℕ) ∩
      {v, C.vertex (i + 1), C.vertex (i + 2)} = {v, C.vertex (i + 1)} := by
    ext x
    simp only [mem_inter, mem_insert, mem_singleton]
    grind
  refine ⟨triangle_mem_facesOf C i, triangle_mem_facesOf C (i + 1), ?_, ?_⟩
  · rw [he, card_pair h₄]
  · rwa [he]

/-- There are only two triangles at an edge. -/
theorem eq_or_eq_of_subset {i : ℕ} {t : Finset ℕ} (ht : t ∈ facesOf S 3)
    (h : {v, C.vertex (i + 1)} ⊆ t) :
    t = {v, C.vertex i, C.vertex (i + 1)} ∨ t = {v, C.vertex (i + 1), C.vertex (i + 2)} := by
  obtain ⟨j, rfl⟩ := exists_triangle C ht (h (mem_insert_self _ _))
  have h := h (mem_insert_of_mem (mem_singleton_self _))
  rw [mem_insert, mem_insert, mem_singleton] at h
  rcases h.resolve_left (ne_vertex C _).symm with h | h
  · exact .inr (by rw [h, C.vertex_eq_iff.2 (Nat.ModEq.add_right 1 (C.vertex_eq_iff.1 h))])
  · exact .inl (by rw [h, C.vertex_eq_iff.2 (Nat.ModEq.add_right_cancel' 1 (C.vertex_eq_iff.1 h))])

/-- Triangles around a vertex. -/
theorem reflTransGen_areJoined_vertex (i n : ℕ)
    (h : ∀ j < n, {v, C.vertex (i + j + 1)} ∉ A) :
    Relation.ReflTransGen (AreJoined S A) {v, C.vertex i, C.vertex (i + 1)}
      {v, C.vertex (i + n), C.vertex (i + n + 1)} := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (ih fun j hj => h j (by omega)).tail (areJoined_vertex C (h n (by omega)))

end Vertex

/-- The edges of a longer path. -/
theorem mem_pathEdges_cons_cons {a b : ℕ} {l : List ℕ} {e : Finset ℕ} :
    e ∈ pathEdges (a :: b :: l) ↔ e = {a, b} ∨ e ∈ pathEdges (b :: l) := by
  simp only [pathEdges, Set.mem_ofPred_eq, List.infix_cons_iff (l₂ := b :: l)]
  constructor
  · rintro ⟨u, v, h | h, rfl⟩
    · obtain ⟨rfl, rfl⟩ : a = u ∧ b = v := by simpa [eq_comm] using h
      exact .inl rfl
    · exact .inr ⟨u, v, h, rfl⟩
  · rintro (rfl | ⟨u, v, h, rfl⟩)
    · exact ⟨a, b, .inl ⟨l, rfl⟩, rfl⟩
    · exact ⟨u, v, .inr h, rfl⟩

theorem subset_of_mem_pathEdges {l : List ℕ} {e : Finset ℕ} (he : e ∈ pathEdges l) {v : ℕ}
    (hv : v ∈ e) : v ∈ l := by
  obtain ⟨a, b, h, rfl⟩ := he
  rw [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact h.subset (by simp)
  · exact h.subset (by simp)

section Path

variable {D : DefectTQFT.DefectData.{u} 3} {S : StratifiedComplex D.Label 1}
  (hS : IsDefectSphere D.adjacency (i := 0) S)
include hS

/-- A path does not separate the triangles of a sphere. -/
theorem reflTransGen_areJoined {l : List ℕ} (hl : l.Nodup) {s t : Finset ℕ}
    (hs : s ∈ facesOf S 3) (ht : t ∈ facesOf S 3) :
    Relation.ReflTransGen (AreJoined S (pathEdges l)) s t := by
  have h₀ {A : Set (Finset ℕ)} (hA : ∀ a b, {a, b} ∉ A) {s t : Finset ℕ}
      (hs : s ∈ facesOf S 3) (ht : t ∈ facesOf S 3) :
      Relation.ReflTransGen (AreJoined S A) s t := by
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces (mem_facesOf.1 hs).1
    obtain ⟨w, hw⟩ := nonempty_of_mem_faces (mem_facesOf.1 ht).1
    have key {v : ℕ} {s t : Finset ℕ} (hs : s ∈ facesOf S 3) (ht : t ∈ facesOf S 3) (hvs : v ∈ s)
        (hvt : v ∈ t) : Relation.ReflTransGen (AreJoined S A) s t := by
      obtain ⟨C⟩ := nonempty_cyclicOrder hS (mem_vertices_of_mem (mem_facesOf.1 hs).1 hvs)
      obtain ⟨i, rfl⟩ := exists_triangle C hs hvs
      obtain ⟨j, rfl⟩ := exists_triangle C ht hvt
      have h := reflTransGen_areJoined_vertex (A := A) C i (j + i * C.size - i) fun k _ => hA _ _
      have hi : i ≤ i * C.size := Nat.le_mul_of_pos_right i C.size_pos
      have hp (x : ℕ) : C.vertex (x + i * C.size) = C.vertex x := C.periodic.nsmul i x
      rwa [show i + (j + i * C.size - i) = j + i * C.size by omega, hp, add_right_comm, hp] at h
    refine mem_of_adjacent (preconnectedSpace hS)
      (O := {u | ∀ t ∈ facesOf S 3, u ∈ t → Relation.ReflTransGen (AreJoined S A) s t})
      (mem_vertices_of_mem (mem_facesOf.1 hs).1 hv) (fun t ht hvt => key hs ht hv hvt) ?_
      (mem_vertices_of_mem (mem_facesOf.1 ht).1 hw) t ht hw
    intro a b hab ha t ht hbt
    rcases eq_or_ne b a with rfl | hne
    · exact ha t ht hbt
    obtain ⟨C⟩ := nonempty_cyclicOrder hS (mem_vertices_of_mem hab (v := b) (by simp))
    obtain ⟨i, rfl⟩ := exists_vertex_eq C (u := a)
      (mem_faces_link.2 ⟨by simpa using hne, by simp, pair_comm a b ▸ hab⟩)
    exact (ha _ (triangle_mem_facesOf C (i + 1)) (by simp)).trans
      (key (triangle_mem_facesOf C _) ht (by simp) hbt)
  match l with
  | [] => exact h₀ (fun a b h => by simp [pathEdges] at h) hs ht
  | [_] =>
    refine h₀ (fun a b h => ?_) hs ht
    obtain ⟨_, _, h, -⟩ := h
    simpa using h.length_le
  | a :: b :: l =>
    refine Relation.ReflTransGen.trans_induction_on (reflTransGen_areJoined hl.of_cons hs ht)
      (fun _ => .refl) (fun {s t} h => ?_) fun _ _ h h' => h.trans h'
    obtain ⟨hs, ht, hc, he⟩ := h
    by_cases h : s ∩ t = {a, b}
    · have hab : a ≠ b := by simpa using (List.nodup_cons.1 hl).1 ∘ (by rintro rfl; simp)
      have hst : s ≠ t := by
        rintro rfl
        rw [inter_self, (mem_facesOf.1 hs).2] at hc
        omega
      have hs' : {a, b} ⊆ s := h ▸ inter_subset_left
      have ht' : {a, b} ⊆ t := h ▸ inter_subset_right
      have hf : {a, b} ∈ S.faces := S.isSome_of_subset (mem_facesOf.1 hs).1 hs' (by simp)
      obtain ⟨C⟩ := nonempty_cyclicOrder hS (mem_vertices_of_mem hf (v := a) (by simp))
      obtain ⟨i, rfl⟩ := exists_vertex_eq C (u := b)
        (mem_faces_link.2 ⟨by simpa using hab, by simp, hf⟩)
      let A := pathEdges (a :: C.vertex (i + 1) :: l)
      have key : Relation.ReflTransGen (AreJoined S A)
          {a, C.vertex (i + 1), C.vertex (i + 2)} {a, C.vertex i, C.vertex (i + 1)} := by
        have h₁ := C.size_pos
        have h := reflTransGen_areJoined_vertex (A := A) C (i + 1) (C.size - 1) fun j hj h => ?_
        · have hp (x : ℕ) : C.vertex (x + C.size) = C.vertex x := C.periodic x
          rwa [show i + 1 + (C.size - 1) = i + C.size by omega, hp, add_right_comm i C.size,
            hp] at h
        · rcases mem_pathEdges_cons_cons.1 h with h | h
          · have h : C.vertex (i + 1) = C.vertex (i + 1 + j + 1) := by
              have h := h.symm.subset (mem_insert_of_mem (mem_singleton_self _))
              exact (mem_insert.1 h).resolve_left hab.symm |> mem_singleton.1
            have h := (Nat.modEq_iff_dvd' (by omega)).1 (C.vertex_eq_iff.1 h)
            have := Nat.le_of_dvd (by omega) h
            omega
          · exact (List.nodup_cons.1 hl).1 (subset_of_mem_pathEdges h (by simp))
      rcases eq_or_eq_of_subset C hs hs' with rfl | rfl <;>
        rcases eq_or_eq_of_subset C ht ht' with rfl | rfl
      · exact absurd rfl hst
      · exact Relation.ReflTransGen.stdSymm.symm _ _ key
      · exact key
      · exact absurd rfl hst
    · exact .single ⟨hs, ht, hc, fun h' => (mem_pathEdges_cons_cons.1 h').elim h he⟩

end Path

section Cut

variable {L : Fin 4 → Type u} {S S' : StratifiedComplex L 1} {B : Set (Finset ℕ)}

/-- `S'` is `S` with an edge outside of `B` cut at a new vertex. -/
def IsEdgeCut (B : Set (Finset ℕ)) (S S' : StratifiedComplex L 1) : Prop :=
  ∃ a b w, a ≠ b ∧ {a, b} ∈ S.faces ∧ {a, b} ∉ B ∧ w ∉ S.vertices ∧ S' = S.starEdge a b w

theorem IsEdgeCut.mono {B' : Set (Finset ℕ)} (h : IsEdgeCut B S S') (hB : B' ⊆ B) :
    IsEdgeCut B' S S' := by
  obtain ⟨a, b, w, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨a, b, w, h₁, h₂, fun h => h₃ (hB h), h₄⟩

/-- The vertices and the edges in `B` keep their labels. -/
theorem label_of_isEdgeCut (h : Relation.ReflTransGen (IsEdgeCut B) S S') {u v : ℕ}
    (huv : {u, v} ∈ S.faces) (hB : u ≠ v → {u, v} ∈ B) : S'.label {u, v} = S.label {u, v} := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨a, b, w, hab, he, heB, hw, rfl⟩ := h
    have hf := mem_faces.2 (ih ▸ mem_faces.1 huv)
    rw [label_starEdge, starLabel, if_neg, starParent_of_notMem (notMem_of_mem_faces hw hf), ih]
    intro h
    have h' : u ≠ v := by
      rintro rfl
      simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, or_self] at h
      exact hab (h.1.trans h.2.symm)
    refine heB (eq_of_subset_of_card_le h ?_ ▸ hB h')
    rw [card_pair hab, card_pair h']

end Cut

variable {D : DefectTQFT.DefectData.{u} 3} {S : StratifiedComplex D.Label 1}

theorem mem_facesOf_of_isChain {A : Set (Finset ℕ)} :
    ∀ {t : Finset ℕ} {l : List (Finset ℕ)}, (t :: l).IsChain (AreJoined S A) →
      ∀ s ∈ l, s ∈ facesOf S 3
  | _, [], _, _, hs => nomatch hs
  | _, _ :: _, h, _, hs => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hs with rfl | hs
    exacts [h.1.2.1, mem_facesOf_of_isChain h.2 _ hs]

/-- The edges at a vertex in a region are in the same region. -/
theorem exists_label_pair (hS : IsDefectSphere D.adjacency (i := 0) S) {u v : ℕ}
    (hf : {u, v} ∈ S.faces) (hv : ∃ c, S.label {v} = some ⟨3, c⟩) :
    ∃ c, S.label {u, v} = some ⟨3, c⟩ := by
  obtain ⟨c, hc⟩ := hv
  obtain ⟨⟨i, x⟩, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hf)
  refine ⟨c, hx.trans ?_⟩
  obtain h | h := frontier_of_isModelledAt D.exists_isDefectSphere S hS.1 hx (by simp) hc
  · exact congrArg some h.symm
  · exact absurd h (Fin.le_last i).not_gt

/-- Two vertices in triangles that are not separated can be joined by edges in regions, after some
other edges are cut. -/
theorem exists_connection {A : Set (Finset ℕ)} {e q : ℕ} {t : Finset ℕ} {l : List (Finset ℕ)}
    (hS : IsDefectSphere D.adjacency (i := 0) S) (hn : (t :: l).Nodup)
    (hc : (t :: l).IsChain (AreJoined S A)) (ht : t ∈ facesOf S 3) (he : e ∈ t)
    (hq : ∃ s ∈ t :: l, q ∈ s) (heq : e ≠ q) (hr : ∃ c, S.label {q} = some ⟨3, c⟩) :
    ∃ S' W, Relation.ReflTransGen (IsEdgeCut (A ∪ {s | q ∈ s})) S S' ∧ W.Nodup ∧
      (∀ w ∈ W, w ∉ S.vertices) ∧
      (e :: W ++ [q]).IsChain fun u v => ∃ c, S'.label {u, v} = some ⟨3, c⟩ := by
  have key {e t} {S : StratifiedComplex D.Label 1} (hS : IsDefectSphere D.adjacency (i := 0) S)
      {A : Set (Finset ℕ)} (ht : t ∈ facesOf S 3) (he : e ∈ t) (hqt : q ∈ t)
      (hr : ∃ c, S.label {q} = some ⟨3, c⟩) :
      ∃ S' W, Relation.ReflTransGen (IsEdgeCut (A ∪ {s | q ∈ s})) S S' ∧ W.Nodup ∧
        (∀ w ∈ W, w ∉ S.vertices) ∧
        (e :: W ++ [q]).IsChain fun u v => ∃ c, S'.label {u, v} = some ⟨3, c⟩ := by
    have hf : {e, q} ∈ S.faces := S.isSome_of_subset (mem_facesOf.1 ht).1
      (insert_subset he (singleton_subset_iff.2 hqt)) (by simp)
    exact ⟨S, [], .refl, .nil, by simp, List.isChain_pair.2 (exists_label_pair hS hf hr)⟩
  induction l generalizing S A t e with
  | nil => exact key hS ht he (by simpa using hq) hr
  | cons t₁ l ih =>
    by_cases hqt : q ∈ t
    · exact key hS ht he hqt hr
    replace hq : ∃ s ∈ t₁ :: l, q ∈ s := by simpa [hqt] using hq
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨-, ht₁, hi, hA⟩, hc⟩ := hc
    by_cases he₁ : e ∈ t₁
    · exact ih hS hn.of_cons hc ht₁ he₁ hq heq hr
    obtain ⟨x, y, hxy, hε⟩ := card_eq_two.1 hi
    have hxt : {x, y} ⊆ t := hε ▸ inter_subset_left
    have hxt₁ : {x, y} ⊆ t₁ := hε ▸ inter_subset_right
    have hf : {x, y} ∈ S.faces := S.isSome_of_subset (mem_facesOf.1 ht).1 hxt (by simp)
    have htt₁ : t ≠ t₁ := fun h => he₁ (h ▸ he)
    have hu {s : Finset ℕ} (hs : s ∈ facesOf S 3) (h : {x, y} ⊆ s) : s = t ∨ s = t₁ := by
      obtain ⟨C⟩ := nonempty_cyclicOrder hS (mem_vertices_of_mem hf (v := x) (by simp))
      obtain ⟨i, rfl⟩ := exists_vertex_eq C (u := y)
        (mem_faces_link.2 ⟨by simpa using hxy, by simp, hf⟩)
      have h₁ := eq_or_eq_of_subset C hs h
      have h₂ := eq_or_eq_of_subset C ht hxt
      have h₃ := eq_or_eq_of_subset C ht₁ hxt₁
      grind
    have hl {s : Finset ℕ} (hs : s ∈ l) (hs' : s ∈ facesOf S 3) : ¬ {x, y} ⊆ s := fun h => by
      rcases hu hs' h with rfl | rfl
      · exact (List.nodup_cons.1 hn).1 (List.mem_cons_of_mem _ hs)
      · exact (List.nodup_cons.1 hn.of_cons).1 hs
    have hxe : e ∉ ({x, y} : Finset ℕ) := fun h => he₁ (hxt₁ h)
    have het : {e, x, y} = t := eq_of_subset_of_card_le (insert_subset he hxt)
      (by rw [(mem_facesOf.1 ht).2, card_insert_of_notMem hxe, card_pair hxy])
    obtain ⟨f, hft, hf₂, hfe, hfl⟩ : ∃ f ⊆ t₁, f.card = 2 ∧ f ≠ {x, y} ∧
        ∀ t₂ ∈ l.head?, t₁ ∩ t₂ = f := by
      rcases l with _ | ⟨t₂, l⟩
      · refine ⟨t₁.erase x, erase_subset _ _, ?_, fun h => ?_, by simp⟩
        · rw [card_erase_of_mem (hxt₁ (by simp)), (mem_facesOf.1 ht₁).2]
        · exact notMem_erase x t₁ (h ▸ mem_insert_self _ _)
      · obtain ⟨-, ht₂, hi₂, -⟩ := (List.isChain_cons_cons.1 hc).1
        exact ⟨t₁ ∩ t₂, inter_subset_left, hi₂,
          fun h => hl (List.mem_cons_self ..) ht₂ (h ▸ inter_subset_right), by simp⟩
    obtain ⟨w, hw⟩ := S.finite_vertices.exists_notMem
    have hw' {s : Finset ℕ} (hs : s ∈ S.faces) : w ∉ s := notMem_of_mem_faces hw hs
    have hfS : f ∈ S.faces := S.isSome_of_subset (mem_facesOf.1 ht₁).1 hft
      (card_pos.1 (by omega))
    have hS₁ : IsDefectSphere D.adjacency (i := 0) (S.starEdge x y w) :=
      FurtherNotions.DefectData.isDefectSphere_of_equivalent ⟨isoStarEdge hxy hw hf⟩ hS
    have hlab {s : Finset ℕ} (hs : s ∈ S.faces) (h : ¬ {x, y} ⊆ s) :
        (S.starEdge x y w).label s = S.label s := by
      rw [label_starEdge, starLabel, if_neg h, starParent_of_notMem (hw' hs)]
    have hold {s : Finset ℕ} (hs : s ∈ facesOf S 3) (h : ¬ {x, y} ⊆ s) :
        s ∈ facesOf (S.starEdge x y w) 3 :=
      mem_facesOf.2 ⟨mem_faces.2 (hlab (mem_facesOf.1 hs).1 h ▸ (mem_facesOf.1 hs).1),
        (mem_facesOf.1 hs).2⟩
    have hxf : ¬ {x, y} ⊆ f := fun h =>
      hfe (eq_of_subset_of_card_le h (by rw [hf₂, card_pair hxy])).symm
    have hxw : ¬ {x, y} ⊆ insert w f := fun h => hxf fun z hz =>
      (mem_insert.1 (h hz)).resolve_left (ne_of_mem_of_not_mem hz (hw' hf))
    have hnew : insert w f ∈ facesOf (S.starEdge x y w) 3 := by
      refine mem_facesOf.2 ⟨mem_faces_starEdge.2 ⟨hxw, ?_⟩, by
        rw [card_insert_of_notMem (hw' hfS), hf₂]⟩
      rw [starParent, if_pos (mem_insert_self _ _), erase_insert (hw' hfS)]
      exact S.isSome_of_subset (mem_facesOf.1 ht₁).1 (union_subset hft hxt₁) (by simp)
    have hls := mem_facesOf_of_isChain hc
    have hwl {s : Finset ℕ} (hs : s ∈ l) : w ∉ s := hw' (mem_facesOf.1 (hls s hs)).1
    have hn' : (insert w f :: l).Nodup := List.nodup_cons.2
      ⟨fun h => hwl h (mem_insert_self _ _), hn.of_cons.of_cons⟩
    have hc' : (insert w f :: l).IsChain (AreJoined (S.starEdge x y w) (insert {e, w} A)) := by
      rw [List.isChain_cons] at hc ⊢
      have hA' {s : Finset ℕ} (h : w ∉ s) (h' : s ∉ A) : s ∉ insert {e, w} A := fun h'' =>
        h''.elim (fun e => h (e ▸ by simp)) h'
      refine ⟨fun t₂ ht₂ => ?_, hc.2.imp_of_mem_imp fun s s' hs hs' h => ?_⟩
      · obtain ⟨-, h₂, h₃, h₄⟩ := hc.1 t₂ ht₂
        have hm := List.mem_of_mem_head? ht₂
        have hi : insert w f ∩ t₂ = f := by
          rw [insert_inter_of_notMem (hwl hm), inter_eq_left, ← hfl t₂ ht₂]
          exact inter_subset_right
        exact ⟨hnew, hold h₂ (hl hm h₂), by rw [hi, hf₂],
          by rw [hi]; exact hA' (hw' hfS) (hfl t₂ ht₂ ▸ h₄)⟩
      · exact ⟨hold h.1 (hl hs h.1), hold h.2.1 (hl hs' h.2.1), h.2.2.1,
          hA' (fun h => hwl hs (mem_inter.1 h).1) h.2.2.2⟩
    have hq' : ∃ s ∈ insert w f :: l, q ∈ s := by
      obtain ⟨s, hs, hqs⟩ := hq
      rcases List.mem_cons.1 hs with rfl | hs
      · refine ⟨_, List.mem_cons_self .., mem_insert_of_mem (by_contra fun h => hfe ?_)⟩
        have hcard : (s.erase q).card = 2 := by
          rw [card_erase_of_mem hqs, (mem_facesOf.1 ht₁).2]
        have h₁ : f = s.erase q := eq_of_subset_of_card_le
          (fun z hz => mem_erase.2 ⟨fun e => h (e ▸ hz), hft hz⟩) (by rw [hcard, hf₂])
        have h₂ : {x, y} = s.erase q := eq_of_subset_of_card_le
          (fun z hz => mem_erase.2 ⟨fun e => hqt (e ▸ hxt hz), hxt₁ hz⟩)
          (by rw [hcard, card_pair hxy])
        exact h₁.trans h₂.symm
      · exact ⟨s, List.mem_cons_of_mem _ hs, hqs⟩
    have hqS : {q} ∈ S.faces := by
      obtain ⟨c, hc⟩ := hr
      exact mem_faces.2 (by rw [hc]; rfl)
    have hwq : w ≠ q := fun h => hw' hqS (mem_singleton.2 h)
    have hr' : ∃ c, (S.starEdge x y w).label {q} = some ⟨3, c⟩ := by
      rwa [hlab hqS]
      simp only [insert_subset_iff, singleton_subset_iff, mem_singleton]
      exact fun h => hxy (h.1.trans h.2.symm)
    obtain ⟨S', W, h₁, h₂, h₃, h₄⟩ := ih hS₁ hn' hc' hnew (mem_insert_self _ _) hq' hwq hr'
    have hwV : w ∈ (S.starEdge x y w).vertices := by
      rw [← mem_vertexFinset, vertexFinset_starEdge hxy hw hf]
      exact mem_insert_self _ _
    have hSV {v : ℕ} (hv : v ∈ S.vertices) : v ∈ (S.starEdge x y w).vertices := by
      rw [← mem_vertexFinset, vertexFinset_starEdge hxy hw hf]
      exact mem_insert_of_mem (mem_vertexFinset.2 hv)
    have h₀ : (S.starEdge x y w).label {e, w} = S.label t := by
      have hew : ¬ {x, y} ⊆ ({e, w} : Finset ℕ) := fun h => by
        have h := h (mem_insert_self x _)
        rw [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl
        exacts [hxe (mem_insert_self _ _), hw' hf (mem_insert_self _ _)]
      have hwe : w ∉ ({e} : Finset ℕ) := fun h =>
        hw' (mem_facesOf.1 ht).1 (mem_singleton.1 h ▸ he)
      rw [label_starEdge, starLabel, if_neg hew, starParent, if_pos (by simp), pair_comm e w,
        erase_insert hwe, singleton_union, het]
    have h₅ : ∃ c, S'.label {e, w} = some ⟨3, c⟩ := by
      rw [label_of_isEdgeCut h₁ (mem_faces.2 (h₀ ▸ (mem_facesOf.1 ht).1)) fun _ => .inl (.inl rfl),
        h₀]
      obtain ⟨⟨i, c⟩, hi⟩ := Option.isSome_iff_exists.1 (mem_faces.1 (mem_facesOf.1 ht).1)
      have h₁ := S.card_le hi
      rw [(mem_facesOf.1 ht).2] at h₁
      obtain rfl : i = 3 := Fin.le_antisymm (Fin.le_last i) (by simpa [Fin.le_def] using h₁)
      exact ⟨c, hi⟩
    refine ⟨S', w :: W, .head ⟨x, y, w, hxy, hf, ?_, hw, rfl⟩ (h₁.lift id fun _ _ h =>
      h.mono (Set.union_subset_union_left _ (Set.subset_insert _ _))),
      List.nodup_cons.2 ⟨fun h => h₃ w h hwV, h₂⟩, ?_, List.isChain_cons_cons.2 ⟨h₅, h₄⟩⟩
    · rintro (h | h)
      · exact hA (hε ▸ h)
      · exact hqt (hxt h)
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      exacts [hw, fun h => h₃ v hv (hSV h)]

end Supplements
