/-
Graphs with beads: legs of a new colour attached along the edges of a diagram.
-/
import Canon.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.Linked
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Legs attached along the edges of a diagram

Let `D` be a diagram with sites `S` and `n` a function that gives a number to each half-edge.
The diagram `attach D n` has one site more, a new colour `x`: on the edge of the half-edge `h`,
followed from `h` to the other half, the first `n h` new vertices carry a leg of the colour `x`
each, on the right of the edge for counterclockwise orders at the vertices, and the edge then
meets the `n (pair h)` vertices of the other half, whose legs are on the right for the opposite
direction. A bead marked by a series `f` on the edge of `h` is expanded through these diagrams,
`n h` running over the degrees of `f`.

## Main definitions

* `SkeinStructure.LoopExpansion.Beads.attach`: the diagram with the legs attached.

## Main results

* `SkeinStructure.LoopExpansion.Beads.degree_attach`: the degree.
-/

noncomputable section

open Jacobi Jacobi.Diagram

namespace SkeinStructure.LoopExpansion.Beads

variable {V L : Type*}

/-- The new vertices: `n h` of them for the half-edge `h`, numbered from `h` onwards. -/
abbrev Bead (n : HalfEdge V L → ℕ) : Type _ := Σ h : HalfEdge V L, Fin (n h)

/-- The half-edges of the graph with the legs attached. -/
abbrev BeadedHalfEdge (n : HalfEdge V L → ℕ) : Type _ := HalfEdge (V ⊕ Bead n) (L ⊕ Bead n)

/-- An old half-edge among the new ones. -/
def oldHalf (n : HalfEdge V L → ℕ) : HalfEdge V L → BeadedHalfEdge n
  | Sum.inl (v, i) => Sum.inl (Sum.inl v, i)
  | Sum.inr l => Sum.inr (Sum.inl l)

/-- Where one arrives on entering the edge at the half-edge `h` from its vertex. -/
def enter (G : Diagram V L) (n : HalfEdge V L → ℕ) (h : HalfEdge V L) : BeadedHalfEdge n :=
  if hh : 0 < n h then Sum.inl (Sum.inr ⟨h, ⟨0, hh⟩⟩, 2)
  else if hp : 0 < n (G.pair h) then
    Sum.inl (Sum.inr ⟨G.pair h, ⟨n (G.pair h) - 1, Nat.sub_lt hp Nat.one_pos⟩⟩, 1)
  else oldHalf n (G.pair h)

/-- Where one arrives beyond the last vertex of the half-edge `h`. -/
def beyond (G : Diagram V L) (n : HalfEdge V L → ℕ) (h : HalfEdge V L) : BeadedHalfEdge n :=
  if hp : 0 < n (G.pair h) then
    Sum.inl (Sum.inr ⟨G.pair h, ⟨n (G.pair h) - 1, Nat.sub_lt hp Nat.one_pos⟩⟩, 1)
  else oldHalf n (G.pair h)

/-- The edges of the graph with the legs attached, as a map of half-edges. -/
def attachFun (G : Diagram V L) (n : HalfEdge V L → ℕ) : BeadedHalfEdge n → BeadedHalfEdge n
  | Sum.inr (Sum.inr b) => Sum.inl (Sum.inr b, 0)
  | Sum.inr (Sum.inl l) => enter G n (Sum.inr l)
  | Sum.inl (Sum.inl v, i) => enter G n (Sum.inl (v, i))
  | Sum.inl (Sum.inr ⟨h, i⟩, j) =>
    if j = 0 then Sum.inr (Sum.inr ⟨h, i⟩)
    else if j = 1 then
      if hi : i.1 + 1 < n h then Sum.inl (Sum.inr ⟨h, ⟨i.1 + 1, hi⟩⟩, 2) else beyond G n h
    else
      if hi : 0 < i.1 then Sum.inl (Sum.inr ⟨h, ⟨i.1 - 1, by omega⟩⟩, 1) else oldHalf n h

variable (G : Diagram V L) (n : HalfEdge V L → ℕ)

/-- An old half-edge is paired with the place where one arrives on entering its edge. -/
theorem attachFun_oldHalf (h : HalfEdge V L) : attachFun G n (oldHalf n h) = enter G n h := by
  rcases h with ⟨v, i⟩ | l <;> rfl

/-- The last new vertex of a half-edge is paired with the place beyond it. -/
theorem attachFun_last {h : HalfEdge V L} (hh : 0 < n h) :
    attachFun G n (Sum.inl (Sum.inr ⟨h, ⟨n h - 1, Nat.sub_lt hh Nat.one_pos⟩⟩, 1)) =
      beyond G n h := by
  have h1 : ¬(n h - 1 + 1 < n h) := by omega
  simp [attachFun, h1]

/-- The first new vertex of a half-edge is paired with the half-edge. -/
theorem attachFun_first {h : HalfEdge V L} (hh : 0 < n h) :
    attachFun G n (Sum.inl (Sum.inr ⟨h, ⟨0, hh⟩⟩, 2)) = oldHalf n h := by
  simp [attachFun]

/-- The place where one arrives on entering an edge is paired with the half-edge. -/
theorem attachFun_enter (h : HalfEdge V L) : attachFun G n (enter G n h) = oldHalf n h := by
  unfold enter
  split_ifs with hh hp
  · exact attachFun_first G n hh
  · rw [attachFun_last G n hp, beyond]
    simp only [G.pair_pair]
    rw [dif_neg hh]
  · rw [attachFun_oldHalf, enter]
    simp only [G.pair_pair]
    rw [dif_neg hp, dif_neg hh]

/-- The last new vertices of equal half-edges are equal. -/
theorem lastBead_congr {h h' : HalfEdge V L} (e : h' = h) (hh' : 0 < n h') (hh : 0 < n h) :
    (Sum.inl (Sum.inr ⟨h', ⟨n h' - 1, Nat.sub_lt hh' Nat.one_pos⟩⟩, 1) : BeadedHalfEdge n) =
      Sum.inl (Sum.inr ⟨h, ⟨n h - 1, Nat.sub_lt hh Nat.one_pos⟩⟩, 1) := by
  subst e
  rfl

/-- The place beyond the last new vertex of a half-edge is paired with that vertex. -/
theorem attachFun_beyond {h : HalfEdge V L} (hh : 0 < n h) :
    attachFun G n (beyond G n h) =
      Sum.inl (Sum.inr ⟨h, ⟨n h - 1, Nat.sub_lt hh Nat.one_pos⟩⟩, 1) := by
  unfold beyond
  split_ifs with hp
  · rw [attachFun_last G n hp, beyond, dif_pos (by rwa [G.pair_pair])]
    exact lastBead_congr n (G.pair_pair h) (by rwa [G.pair_pair]) hh
  · rw [attachFun_oldHalf, enter, dif_neg hp, dif_pos (by rwa [G.pair_pair])]
    exact lastBead_congr n (G.pair_pair h) (by rwa [G.pair_pair]) hh

/-- The map of half-edges is an involution. -/
theorem attachFun_attachFun (x : BeadedHalfEdge n) : attachFun G n (attachFun G n x) = x := by
  rcases x with ⟨v | ⟨h, i⟩, j⟩ | l | b
  · exact attachFun_enter G n (Sum.inl (v, j))
  · fin_cases j
    · rfl
    · by_cases hi : i.1 + 1 < n h
      · simp [attachFun, hi]
      · have e : i = ⟨n h - 1, Nat.sub_lt i.pos Nat.one_pos⟩ :=
          Fin.ext (show i.1 = n h - 1 by omega)
        rw [e]
        exact (congrArg _ (attachFun_last G n i.pos)).trans (attachFun_beyond G n i.pos)
    · by_cases hi : 0 < i.1
      · have h2 : i.1 - 1 + 1 < n h := by omega
        have e : (⟨i.1 - 1 + 1, h2⟩ : Fin (n h)) = i :=
          Fin.ext (show i.1 - 1 + 1 = i.1 by omega)
        simp [attachFun, hi, h2, e]
      · have e : i = ⟨0, i.pos⟩ := Fin.ext (show i.1 = 0 by omega)
        rw [e]
        exact (congrArg _ (attachFun_first G n i.pos)).trans
          ((attachFun_oldHalf G n h).trans (by rw [enter, dif_pos i.pos]; rfl))
  · exact attachFun_enter G n (Sum.inr l)
  · rfl

/-- Distinct old half-edges stay distinct. -/
theorem oldHalf_injective : Function.Injective (oldHalf n) := by
  intro a b hab
  rcases a with ⟨v, i⟩ | l <;> rcases b with ⟨w, j⟩ | m <;> simp_all [oldHalf]

/-- No half-edge is sent to itself. -/
theorem attachFun_ne (x : BeadedHalfEdge n) : attachFun G n x ≠ x := by
  have key : ∀ h, enter G n h ≠ oldHalf n h := by
    intro h
    unfold enter
    split_ifs
    · rcases h with ⟨v, i⟩ | l <;> simp [oldHalf]
    · rcases h with ⟨v, i⟩ | l <;> simp [oldHalf]
    · exact fun he => G.pair_ne h (oldHalf_injective n he)
  rcases x with ⟨v | ⟨h, i⟩, j⟩ | l | b
  · exact key (Sum.inl (v, j))
  · fin_cases j
    · simp [attachFun]
    · by_cases hi : i.1 + 1 < n h
      · simp [attachFun, hi]
      · simp only [attachFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false, dif_neg hi]
        simp only [if_pos trivial]
        unfold beyond
        split_ifs
        · simp [G.pair_ne h]
        · cases hp : G.pair h <;> simp [oldHalf]
    · by_cases hi : 0 < i.1
      · simp [attachFun, hi]
      · simp only [attachFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false, dif_neg hi]
        rcases h with ⟨w, m⟩ | m <;> simp [oldHalf]
  · exact key (Sum.inr l)
  · simp [attachFun]

/-- Finitely many half-edges receive finitely many new vertices. -/
theorem finite_add_bead (G : Diagram V L) (n : HalfEdge V L → ℕ) :
    Finite (V ⊕ Bead n) ∧ Finite (L ⊕ Bead n) :=
  haveI := G.finite_vertices
  haveI := G.finite_legs
  ⟨inferInstance, inferInstance⟩

/-- The graph with the legs attached. -/
def attachGraph : Diagram (V ⊕ Bead n) (L ⊕ Bead n) where
  pair := Function.Involutive.toPerm (attachFun G n) (attachFun_attachFun G n)
  pair_pair := attachFun_attachFun G n
  pair_ne := attachFun_ne G n
  finite_vertices := (finite_add_bead G n).1
  finite_legs := (finite_add_bead G n).2

/-- The pairing of the graph with the legs attached. -/
@[simp]
theorem attachGraph_pair (x : BeadedHalfEdge n) : (attachGraph G n).pair x = attachFun G n x :=
  rfl

/-- A new vertex is joined to its leg. -/
theorem linked_bead (b : Bead n) :
    (attachGraph G n).Linked (Sum.inl (Sum.inr b)) (Sum.inr (Sum.inr b)) :=
  linked_pair (attachGraph G n) (Sum.inl (Sum.inr b, 0))

/-- The place of an old vertex or leg in the new graph. -/
def oldPlace (n : HalfEdge V L → ℕ) : V ⊕ L → (V ⊕ Bead n) ⊕ (L ⊕ Bead n) :=
  Sum.map Sum.inl Sum.inl

/-- An old half-edge starts at the place of its old vertex or leg. -/
theorem vertexOf_oldHalf (h : HalfEdge V L) :
    vertexOf (oldHalf n h) = oldPlace n (vertexOf h) := by
  rcases h with ⟨v, i⟩ | l <;> rfl

/-- A vertex that was joined to a leg is joined to one. -/
theorem exists_linked_leg {a : V ⊕ L} {l : L} (hal : G.Linked a (Sum.inr l)) :
    ∃ m, (attachGraph G n).Linked (oldPlace n a) (Sum.inr m) := by
  induction hal using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨Sum.inl l, Linked.refl _ _⟩
  | head hab _ ih =>
    obtain ⟨x, rfl, rfl⟩ := hab
    have h := linked_pair (attachGraph G n) (oldHalf n x)
    rw [attachGraph_pair, attachFun_oldHalf, vertexOf_oldHalf] at h
    unfold enter at h
    split_ifs at h
    · exact ⟨_, h.trans (linked_bead G n _)⟩
    · exact ⟨_, h.trans (linked_bead G n _)⟩
    · rw [vertexOf_oldHalf] at h
      exact ih.imp fun _ hm => h.trans hm

variable {S : Type}

/-- The diagram `D` with `n h` legs of the new colour `none` attached along the edge of each
half-edge `h`; the legs keep their sites. -/
def attach (D : TangleDiagram S) (n : HalfEdge D.V D.L → ℕ) : TangleDiagram (Option S) where
  V := D.V ⊕ Bead n
  L := D.L ⊕ Bead n
  graph := attachGraph D.graph n
  legs
    | some s => (D.legs s).map Sum.inl
    | none => (Finset.univ : Finset (Bead n)).toList.map Sum.inr
  legs_nodup
    | some s => (D.legs_nodup s).map Sum.inl_injective
    | none => (Finset.nodup_toList _).map Sum.inr_injective
  legs_disjoint := by
    rintro (_ | s) (_ | t) hst a ha hb
    · exact hst rfl
    · simp only [List.mem_map] at ha hb
      obtain ⟨x, -, rfl⟩ := ha
      obtain ⟨y, -, hy⟩ := hb
      simp at hy
    · simp only [List.mem_map] at ha hb
      obtain ⟨x, -, rfl⟩ := ha
      obtain ⟨y, -, hy⟩ := hb
      simp at hy
    · simp only [List.mem_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, hyx⟩ := hb
      obtain rfl := Sum.inl_injective hyx
      exact D.legs_disjoint s t (fun h => hst (congrArg some h)) hx hy
  legs_cover
    | Sum.inl l => (D.legs_cover l).elim fun s hs => ⟨some s, List.mem_map_of_mem hs⟩
    | Sum.inr b => ⟨none, List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ b))⟩
  linked_leg
    | Sum.inl v => (D.linked_leg v).elim fun _ hl => exists_linked_leg D.graph n hl
    | Sum.inr b => ⟨_, linked_bead D.graph n b⟩

/-- Every new leg adds one to the degree. -/
theorem degree_attach (D : TangleDiagram S) (n : HalfEdge D.V D.L → ℕ) :
    (attach D n).degree = D.degree + ∑ h, n h := by
  change (Fintype.card (D.V ⊕ Bead n) + Fintype.card (D.L ⊕ Bead n)) / 2 = _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma, TangleDiagram.degree]
  simp only [Fintype.card_fin]
  omega

/-- The new colour receives one leg for every new vertex. -/
theorem numLegs_attach_none (D : TangleDiagram S) (n : HalfEdge D.V D.L → ℕ) :
    (attach D n).numLegs none = ∑ h, n h := by
  change ((Finset.univ : Finset (Bead n)).toList.map Sum.inr).length = _
  simp

/-- The other sites keep their numbers of legs. -/
theorem numLegs_attach_some (D : TangleDiagram S) (n : HalfEdge D.V D.L → ℕ) (s : S) :
    (attach D n).numLegs (some s) = D.numLegs s :=
  List.length_map _

end SkeinStructure.LoopExpansion.Beads

end
