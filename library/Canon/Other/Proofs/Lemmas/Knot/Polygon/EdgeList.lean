import Canon.Other.Proofs.Lemmas.Knot.Polygon.EdgeCycle
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate

/-!
# Polygons given by lists of vertices

A list of vertices of an embedded set of triangles, with consecutive ones joined by edges, read
cyclically, is a polygon. The type is unchanged by rotating the list, by triangle moves inside
the set and by replacing the apex of a fan of triangles by the path around it.
-/

noncomputable section

open Set

namespace Canon.Polygon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The vertices of a list, repeated periodically. -/
def loop (l : List E) (k : ℕ) : E := l.getD (k % l.length) 0

theorem loop_map {α : Type*} (x : α → E) (l : List α) {k : ℕ} (hk : k < l.length) :
    loop (l.map x) k = x l[k] := by
  simp only [loop, List.length_map, Nat.mod_eq_of_lt hk]
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]

/-- A list of vertices is an embedded polygon of the given type. -/
def IsLoopOfType (l : List E) (κ : KnotType) : Prop :=
  ∃ h : IsEmbedded l.length (loop l), type (loop l) h = κ

/-- Rotating the list keeps the type. -/
theorem IsLoopOfType.rotate {l l' : List E} {κ : KnotType} (h : IsLoopOfType l κ)
    (hl : l ~r l') : IsLoopOfType l' κ := by
  obtain ⟨n, rfl⟩ := hl
  obtain ⟨he, hκ⟩ := h
  have hlen : (l.rotate n).length = l.length := l.length_rotate n
  have hloop : ∀ k, loop (l.rotate n) k = Polygon.rotate l.length n (loop l) k := fun k => by
    simp only [loop, Polygon.rotate, hlen, Nat.mod_mod]
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact Nat.mod_lt _ he.pos),
      List.getD_eq_getElem _ _ (Nat.mod_lt _ he.pos), List.getElem_rotate]
    simp only [Nat.mod_add_mod]
  rw [IsLoopOfType, hlen, funext hloop]
  exact ⟨he.rotate n, (type_rotate he n).trans hκ⟩

end Canon.Polygon

namespace Canon.PLDisc

open Finset TriangleSurface Polygon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {x : α → E} {κ : KnotType}

/-- A list of distinct vertices joined cyclically by edges of the set. -/
structure IsEdgeList (T : Finset (Finset α)) (l : List α) : Prop where
  three_le : 3 ≤ l.length
  nodup : l.Nodup
  chain : List.IsChain (fun a b => ({a, b} : Finset α) ∈ edges T) (l ++ l)

namespace IsEdgeList

variable {l : List α}

/-- It is enough that the edges of the list and the one back to its start belong to the set. -/
theorem of_chain {a : α} {m : List α} (h3 : 2 ≤ m.length) (hn : (a :: m).Nodup)
    (hc : List.IsChain (fun a b => ({a, b} : Finset α) ∈ edges T) (a :: m ++ [a])) :
    IsEdgeList T (a :: m) := by
  refine ⟨by simp only [List.length_cons]; omega, hn, ?_⟩
  refine (hc.left_of_append).append (hc.left_of_append) fun c hc' d hd => ?_
  exact (List.isChain_append.1 hc).2.2 c hc' d (by simpa using hd)

/-- Rotations of an edge list are edge lists. -/
theorem rotate {l' : List α} (h : IsEdgeList T l) (hl : l ~r l') : IsEdgeList T l' := by
  refine ⟨hl.perm.length_eq ▸ h.three_le, hl.nodup_iff.1 h.nodup, ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.1 hl
  rw [List.rotate_eq_drop_append_take hn]
  have h3 : List.IsChain (fun a b => ({a, b} : Finset α) ∈ edges T) (l ++ l ++ l) :=
    h.chain.append_overlap h.chain (by intro e; simpa [e] using h.three_le)
  refine h3.infix ⟨l.take n, l.drop n, ?_⟩
  conv_rhs => rw [← List.take_append_drop n l]
  simp only [List.append_assoc]

/-- The vertex map of an edge list is an edge cycle. -/
theorem isEdgeCycle (h : IsEdgeList T l) :
    IsEdgeCycle T l.length fun k => l[k % l.length]'(Nat.mod_lt _ (by have := h.three_le; omega)) := by
  have hpos : 0 < l.length := by have := h.three_le; omega
  refine ⟨h.three_le, by simp, fun i hi j hj e => ?_, fun i hi => ?_⟩
  · have := (h.nodup.getElem_inj_iff (i := i % l.length) (j := j % l.length)
      (hi := Nat.mod_lt _ hpos) (hj := Nat.mod_lt _ hpos)).1 e
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  · have hrel := List.isChain_iff_getElem.1 h.chain i (by simp; omega)
    rw [List.getElem_append_left hi] at hrel
    simp only [Nat.mod_eq_of_lt hi]
    rcases (show i + 1 < l.length ∨ i + 1 = l.length by omega) with h' | h'
    · rw [List.getElem_append_left h'] at hrel
      simpa only [Nat.mod_eq_of_lt h'] using hrel
    · rw [List.getElem_append_right (by omega)] at hrel
      simpa only [h', Nat.mod_self, Nat.sub_self] using hrel

/-- An edge list in embedded triangles is an embedded polygon. -/
theorem isEmbedded (h : IsEdgeList T l) (hx : IsEmbedded T x) :
    Polygon.IsEmbedded (l.map x).length (loop (l.map x)) := by
  have e : loop (l.map x) = fun k =>
      x (l[k % l.length]'(Nat.mod_lt _ (by have := h.three_le; omega))) := funext fun k => by
    simp only [loop, List.length_map]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact Nat.mod_lt _ (by
      have := h.three_le; omega)), List.getElem_map]
  rw [List.length_map, e]
  exact h.isEdgeCycle.isEmbedded hx

end IsEdgeList

/-- A triangle move inside an embedded set of triangles, on the edge from the last vertex of a
list back to the first. -/
theorem isLoopOfType_snoc_iff (hx : IsEmbedded T x) {a b c : α} {l : List α}
    (h : IsEdgeList T (b :: l ++ [a])) (h' : IsEdgeList T (b :: l ++ [a, c]))
    (ht : ({a, b, c} : Finset α) ∈ T) :
    IsLoopOfType ((b :: l ++ [a, c]).map x) κ ↔ IsLoopOfType ((b :: l ++ [a]).map x) κ := by
  set L := b :: l ++ [a] with hL
  have hm : L.length = l.length + 2 := by simp [L]
  have hget : ∀ k (hk : k < L.length), (b :: l ++ [a, c])[k]'(by simp at hk ⊢; omega) = L[k] :=
    fun k hk => by
      simp only [L, show b :: l ++ [a, c] = (b :: l ++ [a]) ++ [c] by simp]
      exact List.getElem_append_left hk
  have hlast : L[L.length - 1]'(by omega) = a := by simp [L]
  have hne : ∀ k (hk : k < L.length), c ≠ L[k] := fun k hk e => by
    have hc : (b :: l ++ [a, c])[l.length + 2]'(by simp) = c := by simp
    have := h'.nodup.getElem_inj_iff.1 ((hget k hk).trans (e.symm.trans hc.symm))
    omega
  have hfree : IsFreeTriangle L.length (loop (L.map x)) (x c) := by
    have hv : ∀ k, loop (L.map x) k = x (L[k % L.length]'(Nat.mod_lt _ (by omega))) := fun k => by
      simp only [loop, List.length_map]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact Nat.mod_lt _ (by omega)),
        List.getElem_map]
    rw [funext hv]
    refine hx.isFreeTriangle ?_ fun i hi => ⟨h.isEdgeCycle.edge_mem i (by omega), hne _ _, hne _ _⟩
    simp only [Nat.mod_self, Nat.mod_eq_of_lt (show L.length - 1 < L.length by omega), hlast]
    simpa [L] using ht
  have key : ∀ hq : Polygon.IsEmbedded (L.map x).length (loop (L.map x)),
      ∀ hq' : Polygon.IsEmbedded ((b :: l ++ [a, c]).map x).length
        (loop ((b :: l ++ [a, c]).map x)),
      type _ hq' = type _ hq := fun hq hq' => by
    have hlen : ((b :: l ++ [a, c]).map x).length = (L.map x).length + 1 := by simp [L]
    have e : ∀ k ≤ (L.map x).length + 1,
        loop ((b :: l ++ [a, c]).map x) k = insertLast (L.map x).length (loop (L.map x)) (x c) k :=
      fun k hk => by
        simp only [insertLast, List.length_map]
        simp only [List.length_map] at hk
        split_ifs with h₁ h₂
        · rw [loop_map x _ (by simp at h₁ ⊢; omega), loop_map x _ h₁, hget k h₁]
        · subst h₂
          simp [loop, L]
        · obtain rfl : k = L.length + 1 := by omega
          simp [loop, L]
    have hfree' : IsFreeTriangle (L.map x).length (loop (L.map x)) (x c) := by
      rwa [List.length_map]
    rw [← type_triangleMove hq hfree']
    revert hq'
    rw [hlen]
    exact fun hq' => type_congr hq' _ e
  exact ⟨fun ⟨hq, hκ⟩ => ⟨h.isEmbedded hx, (key _ hq).symm.trans hκ⟩,
    fun ⟨hq, hκ⟩ => ⟨h'.isEmbedded hx, (key hq _).trans hκ⟩⟩

/-- The apex of a fan of triangles may be replaced by the path around it. -/
theorem isLoopOfType_fan_iff (hx : IsEmbedded T x) {v b : α} {w : List α} :
    ∀ {a : α} {l : List α}, IsEdgeList T (b :: l ++ [a, v]) →
      (b :: l ++ a :: v :: w).Nodup → 0 < l.length + w.length →
      List.IsChain (fun c d => ({v, c, d} : Finset α) ∈ T) (a :: w ++ [b]) →
      IsEdgeList T (b :: l ++ a :: w) ∧
        (IsLoopOfType ((b :: l ++ a :: w).map x) κ ↔
          IsLoopOfType ((b :: l ++ [a, v]).map x) κ) := by
  induction w with
  | nil =>
    intro a l h hn hlw ht
    have hab : ({v, a, b} : Finset α) ∈ T := List.isChain_pair.1 ht
    have h₀ : IsEdgeList T (b :: l ++ [a]) := by
      refine .of_chain (by simp at hlw ⊢; omega) ?_ ?_
      · show (b :: l ++ [a]).Nodup
        exact hn.sublist (List.Sublist.append_left (by simp) _)
      refine List.IsChain.append (h.chain.infix ⟨[], [v] ++ (b :: l ++ [a, v]), by simp⟩)
        (List.isChain_singleton _) fun c hc d hd => ?_
      change c ∈ (b :: l ++ [a]).getLast? at hc
      rw [List.getLast?_concat] at hc
      obtain rfl : a = c := Option.some.inj hc
      obtain rfl : b = d := by simpa using hd
      exact mem_edges.2 ⟨card_pair (ne_of_card_triple (hx.card_eq _ hab)).2.2, _, hab, by
        simp⟩
    refine ⟨h₀, (isLoopOfType_snoc_iff hx h₀ h ?_).symm⟩
    convert hab using 1
    ext; simp; tauto
  | cons c w ih =>
    intro a l h hn hlw ht
    obtain ⟨hac, ht'⟩ := List.isChain_cons_cons.1 ht
    have hedge : ∀ {p q : α}, p ≠ q → p ∈ ({v, a, c} : Finset α) → q ∈ ({v, a, c} : Finset α) →
        ({p, q} : Finset α) ∈ edges T := fun hpq hp hq =>
      mem_edges.2 ⟨card_pair hpq, _, hac, Finset.insert_subset_iff.2 ⟨hp, singleton_subset_iff.2 hq⟩⟩
    have hne := ne_of_card_triple (hx.card_eq _ hac)
    have hnd : (b :: l ++ [a, c, v]).Nodup := by
      refine (List.Perm.nodup_iff ?_).1 (hn.sublist
        (List.Sublist.append_left (l₁ := [a, v, c]) (by simp) (b :: l)))
      exact (List.Perm.cons a (List.Perm.swap c v [])).append_left (b :: l)
    have h₁ : IsEdgeList T (b :: l ++ [a, c, v]) := by
      refine .of_chain (by simp) hnd ?_
      have e : b :: (l ++ [a, c, v]) ++ [b] = (b :: l ++ [a]) ++ [c, v, b] := by simp
      show List.IsChain _ (b :: (l ++ [a, c, v]) ++ [b])
      rw [e]
      refine List.IsChain.append (h.chain.infix ⟨[], [v] ++ (b :: l ++ [a, v]), by simp⟩) ?_ ?_
      · refine List.isChain_cons_cons.2 ⟨hedge hne.2.1.symm (by simp) (by simp),
          List.isChain_pair.2 ?_⟩
        exact List.isChain_pair.1 (h.chain.infix ⟨b :: l ++ [a], l ++ [a, v], by simp⟩)
      · intro p hp q hq
        rw [List.getLast?_concat] at hp
        obtain rfl : a = p := Option.some.inj hp
        obtain rfl : c = q := by simpa using hq
        exact hedge hne.2.2 (by simp) (by simp)
    have hstep : IsLoopOfType ((b :: l ++ [a, c, v]).map x) κ ↔
        IsLoopOfType ((b :: l ++ [a, v]).map x) κ := by
      have r₁ : b :: l ++ [a, c, v] ~r v :: (b :: l) ++ [a, c] := by
        have : b :: l ++ [a, c, v] = (b :: l ++ [a, c]) ++ [v] := by simp
        rw [this]
        exact List.isRotated_append
      have r₂ : b :: l ++ [a, v] ~r v :: (b :: l) ++ [a] := by
        have : b :: l ++ [a, v] = (b :: l ++ [a]) ++ [v] := by simp
        rw [this]
        exact List.isRotated_append
      have := isLoopOfType_snoc_iff (κ := κ) hx (h.rotate r₂) (h₁.rotate r₁) (by
        convert hac using 1; ext; simp; tauto)
      exact ⟨fun hl => ((this.1 (hl.rotate (r₁.map x))).rotate (r₂.map x).symm),
        fun hl => ((this.2 (hl.rotate (r₂.map x))).rotate (r₁.map x).symm)⟩
    have hn' : (b :: (l ++ [a]) ++ c :: v :: w).Nodup := by
      refine (List.Perm.nodup_iff ?_).1 hn
      rw [List.cons_append, List.cons_append, List.append_assoc]
      exact ((List.Perm.swap c v w).cons a).append_left l |>.cons b
    have := ih (a := c) (l := l ++ [a]) (by simpa using h₁) hn' (by simp) ht'
    simp only [List.cons_append, List.append_assoc, List.nil_append] at this hstep ⊢
    exact ⟨this.1, this.2.trans hstep⟩

end Canon.PLDisc
