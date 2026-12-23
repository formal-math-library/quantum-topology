import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Closing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelFlags
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebClasses

/-!
# Closing the webs of a braid word

For all levels of the letters of a coloured braid word, the closed web arises from the open one: the
two outer edges are identified. This is compatible with the moves between the levels. Here the
strands of these edges are split into strands of colour one.

## Main definitions

* `WebsterWilliamson.LevelWebs.closing`: the map from the closed web to the open one.
* `WebsterWilliamson.LevelWebs.closingMove`: the closing of a move.

## Main results

* `WebsterWilliamson.LevelWebs.isClosing_closing`: two edges are identified.
* `WebsterWilliamson.LevelWebs.isClosing_closingMove`: this is compatible with the moves.
-/

open Soergel

noncomputable section

namespace WebsterWilliamson

/-- A map of webs gives a map after the strands of some edges are split. -/
def Web.Hom.flagsAt {N : ℕ} {V W : Web N} (f : V.Hom W) {s : Set V.Edge} {s' : Set W.Edge}
    (h : ∀ x ∈ s', f.edge x ∈ s) : (V.flagsAt s).Hom (W.flagsAt s') where
  vertex := f.vertex
  edge := f.edge
  left_vertex := f.left_vertex
  right_vertex := f.right_vertex
  vertex_eq := f.vertex_eq
  edge_eq x i j hij := by
    by_cases hx : x ∈ s'
    · rw [flagsAt_edge_of_mem (h x hx)] at hij
      exact congrArg _ hij
    · rw [flagsAt_edge_of_notMem hx]
      exact f.edge_eq x i j ((V.fromFlagsAt s).edge_eq _ i j hij)

theorem ofNat_eq_ofNat_iff {m : ℕ} (x y : Fin (m + 2)) :
    Fin.ofNat (m + 1) x = Fin.ofNat (m + 1) y ↔
      x = y ∨ x = 0 ∧ y = Fin.last _ ∨ x = Fin.last _ ∧ y = 0 := by
  have h (x : Fin (m + 2)) : (x : ℕ) % (m + 1) = if (x : ℕ) = m + 1 then 0 else (x : ℕ) := by
    split_ifs with hx
    · rw [hx, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  simp only [Fin.ext_iff, Fin.val_ofNat, h, Fin.val_zero, Fin.val_last]
  split_ifs <;> omega

/-- The edges of the closed web, except for the closing edge, are edges of the open web. -/
theorem closedWeb_edge_eq {N m : ℕ} (K : Fin (m + 1) → Set ℕ) {a : Fin (m + 1)} (ha : a ≠ 0) :
    (closedWeb (N := N) K).edge a = (openWeb K).edge a.castSucc := by
  refine congrArg intervals (Set.ext fun c ↦ exists_congr fun b ↦ and_congr_left fun _ ↦
    or_congr Fin.castSucc_inj.symm ?_)
  obtain rfl | hb := eq_or_ne b (Fin.last m)
  · refine iff_of_false (fun h ↦ ha (h.symm.trans (Fin.last_add_one m))) fun h ↦ ?_
    exact a.castSucc_lt_last.ne (h.symm.trans (Fin.succ_last m))
  · rw [Fin.ext_iff, Fin.ext_iff, Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hb)]
    rfl

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

namespace LevelWebs

/-- The map from the closed web to the open one, after the strands of the closing edge are split. -/
def closing (I : Levels μ w) :
    ((closed.flagsAt closingEdge).web I).Hom ((opened.flagsAt outerEdges).web I) :=
  (closedWeb.toOpenWeb fun a ↦ colourStarts (wordColours μ w (fun t ↦ I t) a)).flagsAt <| by
    rintro _ (rfl | rfl)
    exacts [Fin.ext (Nat.zero_mod _), Fin.ext (Nat.mod_self _)]

variable (I : Levels μ w)

theorem closing_edge_castSucc (a : Fin (2 * w.length + 1)) : (closing I).edge a.castSucc = a :=
  Fin.ext (Nat.mod_eq_of_lt a.2)

/-- The other edges do not change. -/
theorem closing_edge_eq {a : Fin (2 * w.length + 1)} (ha : a ≠ 0) :
    ((closed.flagsAt closingEdge).web I).edge a =
      ((opened.flagsAt outerEdges).web I).edge a.castSucc := by
  refine (Web.flagsAt_edge_of_notMem ha).trans ((closedWeb_edge_eq _ ha).trans
    (Web.flagsAt_edge_of_notMem (W := openWordWeb μ w fun t ↦ I t)
      (s := {(0 : Fin (2 * w.length + 2)), Fin.last _}) ?_).symm)
  rintro (h | h)
  exacts [ha (Fin.castSucc_eq_zero_iff.1 h), a.castSucc_lt_last.ne h]

theorem outerEdges_edge_eq_id {x : Fin (2 * w.length + 2)} (hx : x = 0 ∨ x = Fin.last _) :
    ((opened.flagsAt outerEdges).web I).edge x = id :=
  Web.flagsAt_edge_of_mem (W := openWordWeb μ w fun t ↦ I t) hx

theorem isOpen_flagsAt_outerEdges : ((opened.flagsAt outerEdges).web I).IsOpen :=
  have h := isOpen_openWeb (N := ∑ r, μ r) fun a ↦ colourStarts (wordColours μ w (fun t ↦ I t) a)
  ⟨h.injective_right, h.exists_lt⟩

/-- The closed web arises from the open one by the identification of the two outer edges. -/
theorem isClosing_closing :
    (closing I).IsClosing (0 : Fin (2 * w.length + 2)) (Fin.last (2 * w.length + 1)) where
  bijective_vertex := Function.bijective_id
  surjective_edge x := ⟨_, closing_edge_castSucc I x⟩
  vertex_eq _ _ _ := id
  edge_eq (x : Fin (2 * w.length + 2)) i j hij := by
    by_cases hx : x = 0 ∨ x = Fin.last _
    · rw [outerEdges_edge_eq_id I hx] at hij
      exact congrArg _ hij
    · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (not_or.1 hx).2
      have h := closing_edge_eq I (a := a) fun h ↦ hx (.inl (congrArg Fin.castSucc h))
      rw [closing_edge_castSucc, h]
      exact hij
  ne := Fin.last_pos.ne
  edge_eq_iff := ofNat_eq_ofNat_iff
  injective_left := outerEdges_edge_eq_id I (.inl rfl) ▸ Function.injective_id
  injective_right := outerEdges_edge_eq_id I (.inr rfl) ▸ Function.injective_id

variable {I}

/-- The closing of the webs respects the moves. -/
def closingMove {t : Fin w.length} {J : Levels μ w} (h : I.IsNext t J) :
    ((closed.flagsAt closingEdge).move h).Hom ((opened.flagsAt outerEdges).move h) where
  source := closing I
  target := closing J
  vertex_apply _ := rfl
  edge_apply _ := rfl
  center_eq := rfl
  index_eq := rfl
  injective_vertex := Function.injective_id
  source_vertex_eq _ _ _ := id
  target_vertex_eq _ _ _ := id
  target_edge_eq i j hij := by
    have h' := closing_edge_eq J fun h' ↦ closingEdge.left_notMem h h'
    exact (congrFun h' i).trans (hij.trans (congrFun h' j).symm)

theorem isClosing_closingMove {t : Fin w.length} {J : Levels μ w} (h : I.IsNext t J) :
    (closingMove h).IsClosing (0 : Fin (2 * w.length + 2)) (Fin.last (2 * w.length + 1)) where
  source := isClosing_closing I
  target := isClosing_closing J
  left_ne := not_or.1 (outerEdges.left_notMem h)
  right_ne := not_or.1 (outerEdges.right_notMem h)
  isOpen_source := isOpen_flagsAt_outerEdges I
  isOpen_target := isOpen_flagsAt_outerEdges J

end LevelWebs

end WebsterWilliamson
