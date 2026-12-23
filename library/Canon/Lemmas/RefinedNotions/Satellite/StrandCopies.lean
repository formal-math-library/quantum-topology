/-
The parallels of the components of a framed link diagram in its cable.
-/
import Canon.Lemmas.FoamCategories.Kirby.CabledLayerMoves
import Canon.Lemmas.RefinedNotions.Satellite.CodeNumbering

/-!
# The parallels in a cable

The parallels of the components of a diagram are different components of its cable, so the cable has
at least as many components as there are parallels.

## Main results

* `RefinedNotions.exists_copies_path`: the cable as a diagram with named parallels.
* `RefinedNotions.sum_le_numComponentsB`: **the number of components of a cable**, from below.
-/

open Diagram Diagram.Layered FoamCat BarNatan

namespace RefinedNotions

variable {r R : ℕ}

/-! ### The parallels -/

section Copies

variable (w : Option (Fin r) → ℕ) (c : Option (Fin r) → ℕ → Option (Fin R))

/-- The parallels of a strand, from the left, with the names `c`. -/
def copies (x : TangleStrand r) : List (TangleStrand R) :=
  let X := (List.range (w x.1)).map fun q => (c x.1 q, x.2)
  if x.2 then X else X.reverse

theorem mem_copies {x : TangleStrand r} {x' : TangleStrand R} :
    x' ∈ copies w c x ↔ ∃ q < w x.1, (c x.1 q, x.2) = x' := by
  unfold copies
  split_ifs <;> simp

theorem length_copies (x : TangleStrand r) : (copies w c x).length = w x.1 := by
  unfold copies
  split_ifs <;> simp

theorem copies_reverse (x : TangleStrand r) :
    copies w c x.reverse = ((copies w c x).map TangleStrand.reverse).reverse := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [copies, TangleStrand.reverse, Function.comp_def]

theorem length_flatMap_copies (u : List (TangleStrand r)) :
    (u.flatMap (copies w c)).length = cabledWidth w u := by
  rw [List.length_flatMap, cabledWidth]
  simp only [length_copies]

/-- The parallels at a layer. -/
theorem exists_copies_layer (l : TangleLayer r) : ∃ L : List (TangleLayer R),
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
        ((l.dom TangleStrand.reverse PEmpty.elim).flatMap (copies w c)) L
        ((l.cod TangleStrand.reverse PEmpty.elim).flatMap (copies w c)) ∧
      L.map PlanarPiece.ofLayer =
        (cabledPiece w l.2.1).map (PlanarPiece.move (cabledWidth w l.1)) := by
  obtain ⟨u, p, v⟩ := l
  let P := u.flatMap (copies w c)
  let Q := v.flatMap (copies w c)
  have hP : P.length = cabledWidth w u := length_flatMap_copies w c u
  rcases p with e | x | x | ⟨x, y, o⟩
  · exact e.elim
  · let X := copies w c x
    have hX : X.length = w x.1 := length_copies w c x
    refine ⟨X.mapIdx fun j z => (P ++ ((X.drop (j + 1)).map TangleStrand.reverse).reverse, .cap z,
        X.drop (j + 1) ++ Q), ?_, ?_⟩
    · convert isPath_caps P Q X using 1
      · simp [Layer.dom, Piece.dom, copies_reverse, P, Q, X]
      · simp [Layer.cod, Piece.cod, P, Q]
    · refine List.ext_getElem (by simp [cabledPiece, nestedCaps_eq, hX]) fun j h h' => ?_
      simp only [List.length_map, List.length_mapIdx] at h
      simp [cabledPiece, nestedCaps_eq, PlanarPiece.ofLayer, Piece.cap, hP]
      omega
  · let X := copies w c x
    have hX : X.length = w x.1 := length_copies w c x
    refine ⟨X.mapIdx fun j z => (P ++ X.take j, .cup z,
        ((X.take j).map TangleStrand.reverse).reverse ++ Q), ?_, ?_⟩
    · have h := isPath_cups P Q X []
      simpa [Layer.dom, Layer.cod, Piece.dom, Piece.cod, copies_reverse, P, Q, X] using h
    · refine List.ext_getElem (by simp [cabledPiece, nestedCups_eq, hX]) fun j h h' => ?_
      simp only [List.length_map, List.length_mapIdx] at h
      simp [cabledPiece, nestedCups_eq, PlanarPiece.ofLayer, Piece.cup, hP, Nat.min_eq_left h.le]
  · let X := copies w c x
    let Y := copies w c y
    refine ⟨(X.mapIdx fun j z => (Layer.pass z o [] Y).map
        (Layer.whisker (P ++ X.take j) (X.drop (j + 1) ++ Q))).reverse.flatten, ?_, ?_⟩
    · convert isPath_grid o Y Q X P using 1
      · simp [Layer.dom, Piece.dom, P, Q, X, Y]
      · simp [Layer.cod, Piece.cod, P, Q, X, Y]
    · rw [map_ofLayer_rows, length_copies, length_copies, length_flatMap_copies]
      rfl

/-- The words of the upper of two diagrams. -/
theorem regionWord_append {ls' : List (TangleLayer r)} {j : ℕ} :
    ∀ {ls : List (TangleLayer r)} {u v : List (TangleStrand r)},
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim u ls v →
        regionWord u (ls ++ ls') (ls.length + j) = regionWord v ls' j
  | [], _, _, rfl => by rw [List.nil_append, List.length_nil, Nat.zero_add]
  | l :: ls, u, v, ⟨_, h⟩ => by
    rw [← regionWord_append h, List.length_cons, Nat.add_right_comm]
    cases ls.length + j <;> rfl

/-- **The cable of a diagram with named parallels.** -/
theorem exists_copies_path : ∀ {ls : List (TangleLayer r)} {u v : List (TangleStrand r)},
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim u ls v → ∃ L : List (TangleLayer R),
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.flatMap (copies w c)) L
          (v.flatMap (copies w c)) ∧
        L.map PlanarPiece.ofLayer = cabledWord w ls ∧ ∀ j ≤ ls.length, ∃ j' ≤ L.length,
          regionWord (u.flatMap (copies w c)) L j' = (regionWord u ls j).flatMap (copies w c)
  | [], u, v, h => by
    obtain rfl : u = v := h
    refine ⟨[], rfl, rfl, fun j hj => ⟨0, le_rfl, ?_⟩⟩
    rw [Nat.le_zero.1 hj]
    rfl
  | l :: ls, u, v, ⟨hu, h⟩ => by
    subst hu
    obtain ⟨L₁, h₁, e₁⟩ := exists_copies_layer w c l
    obtain ⟨L₂, h₂, e₂, H⟩ := exists_copies_path h
    refine ⟨L₁ ++ L₂, isPath_append_layers h₁ h₂, by rw [List.map_append, e₁, e₂]; rfl,
      fun j hj => ?_⟩
    rcases j with - | j
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨i, hi, h'⟩ := H j (Nat.succ_le_succ_iff.1 hj)
      refine ⟨L₁.length + i, by rw [List.length_append]; omega,
        (regionWord_append h₁).trans (h'.trans (congrArg _ ?_))⟩
      cases j <;> rfl

end Copies

/-- **The number of components of a cable**, from below: the parallels of the components are
different. -/
theorem sum_le_numComponentsB (T : FramedTangle r [] []) (m : Fin r → ℕ)
    (hf : Fits 0 (cabledWord (cableBase m) T.layers))
    (hw : wordAfter 0 (cabledWord (cableBase m) T.layers) = 0) :
    ∑ i, m i ≤ (wordCode _ hf hw).numComponentsB := by
  classical
  let e := Fintype.equivFin (Σ i, Fin (m i))
  let c : Option (Fin r) → ℕ → Option (Fin (Fintype.card (Σ i, Fin (m i)))) := fun i q =>
    i.elim none fun i => if h : q < m i then some (e ⟨i, q, h⟩) else none
  obtain ⟨L, hL, hcab, H⟩ := exists_copies_path (cableBase m) c T.isPath
  revert hf hw
  rw [← hcab]
  intro hf hw
  have h := card_le_numComponentsB hL hf hw (N := Finset.univ.image some) fun i hi => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨⟨i, q⟩, rfl⟩ := e.surjective k
    obtain ⟨j, hj, x, hx, hi⟩ := exists_mem_regionWord T i
    obtain ⟨j', hj', h'⟩ := H j hj
    refine ⟨j', hj', (some (e ⟨i, q⟩), x.2), h'.symm ▸ List.mem_flatMap.2
      ⟨x, hx, (mem_copies _ _).2 ⟨q, ?_, ?_⟩⟩, rfl⟩
    · rw [hi]
      exact q.isLt
    · simp [hi, c]
  refine le_trans (le_of_eq ?_) h
  rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
    Fintype.card_fin, Fintype.card_sigma]
  simp

end RefinedNotions
