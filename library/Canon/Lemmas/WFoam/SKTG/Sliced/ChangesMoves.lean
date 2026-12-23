/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Isotopy.Hop
import Canon.Lemmas.WFoam.SKTG.Sliced.Changes

/-!
# Moves of slices that keep the pieces

Most moves of sliced diagrams replace some slices by others with the same pieces, up to a renaming
of the marks: a crossing is pushed past a maximum or a minimum, a strand is moved across a crossing,
a curl is moved to the other side of its strand, a vertex is turned by half a turn, and slices side
by side are met in the other order.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*}

/-- Marks at other crossings are not exchanged. -/
theorem swapFun_of_chord {i j : ℕ} {o o' : Bool} {y : Mark} (hi : y.chord ≠ some i)
    (hj : y.chord ≠ some j) : swapFun (pieceMark o i) (pieceMark o' j) y = y := by
  rw [swapFun, if_neg fun e => hi (by rw [e, chord_pieceMark]),
    if_neg fun e => hj (by rw [e, chord_pieceMark])]

/-- A crossing is pushed past a maximum. -/
theorem changes_cap (z x : TangleEnd I) (o : Bool) (i j : ℕ) : Changes id [x.flip, z, x]
    [(([x.flip], .inr (.inr (.inr (z, x, o))), []), i), (([], .inr (.inl x), [z]), j)]
    [(([], .inr (.inr (.inr (x.flip, z, !o))), [x]), i), (([z], .inr (.inl x), []), j)] := by
  refine ⟨fun X Q hX _ => ?_, fun _ _ => rfl, ?_, .refl _, .refl _, ?_⟩
  · rcases X with - | ⟨⟨a, d⟩, - | ⟨⟨b, e⟩, - | ⟨⟨c, f⟩, - | ⟨_, X⟩⟩⟩⟩ <;> simp at hX
    obtain ⟨rfl, rfl, rfl⟩ := hX
    obtain ⟨x, d⟩ := x
    simp [row, pieces, next, feet, ending, portMark, TangleEnd.flip, piece_not]
    exact List.perm_append_comm (l₁ := [_])
  · simp [coloured, TangleEnd.flip]
    exact .swap _ _ _
  · obtain ⟨z, e⟩ := z
    obtain ⟨x, d⟩ := x
    cases e <;> cases d <;> simp [signs, TangleEnd.flip]

/-- A crossing is pushed past a minimum. -/
theorem changes_cup (z x : TangleEnd I) (o : Bool) {i j : ℕ} (hij : i ≠ j) :
    Changes (swapFun (.over j) (pieceMark (!o) i)) [z]
      [(([z], .inr (.inr (.inl x)), []), j), (([], .inr (.inr (.inr (z, x, o))), [x.flip]), i)]
      [(([], .inr (.inr (.inl x)), [z]), j),
        (([x], .inr (.inr (.inr (x.flip, z, !o))), []), i)] := by
  have h1 : ∀ o, pieceMark o i ≠ .over j := fun o h =>
    hij (pieceMark_eq_iff (o' := true).1 h).2
  refine ⟨fun X Q hX h0 => ?_, fun y hy => ?_, ?_, .refl _, .refl _, ?_⟩
  · rcases X with - | ⟨⟨a, d⟩, - | ⟨_, X⟩⟩ <;> simp at hX
    subst hX
    obtain ⟨x, d⟩ := x
    simp at h0
    simp [row, pieces, next, feet, ending, TangleEnd.flip, map_piece, h0, portMark_inl, piece_not,
      swapFun, pieceMark_eq_iff, h1]
    exact .swap _ _ _
  · simp at hy
    exact swapFun_of_chord (o := true) hy.1 hy.2
  · simp [coloured, TangleEnd.flip, swapFun, pieceMark_eq_iff, h1]
    exact List.perm_append_comm (l₁ := [_])
  · obtain ⟨z, e⟩ := z
    obtain ⟨x, d⟩ := x
    cases e <;> cases d <;> simp [signs, TangleEnd.flip]

/-- A strand is moved across a crossing. -/
theorem changes_triangle (x y z : TangleEnd I) (o : Bool) {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : Changes (triangleMap o (!o) i j k) [x, y, z]
      [(([], .inr (.inr (.inr (x, y, o))), [z]), i), (([y], .inr (.inr (.inr (x, z, o))), []), j),
        (([], .inr (.inr (.inr (y, z, o))), [x]), k)]
      [(([x], .inr (.inr (.inr (y, z, o))), []), k), (([], .inr (.inr (.inr (x, z, o))), [y]), j),
        (([z], .inr (.inr (.inr (x, y, o))), []), i)] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := triangleMap_apply o (!o) hij hik hjk
  simp only [legMark_eq, Bool.not_not] at h1 h2 h3 h4
  refine ⟨fun X Q hX h0 => ?_, fun y hy => ?_, ?_, List.reverse_perm [i, j, k], .refl _, ?_⟩
  · rcases X with - | ⟨⟨a, d⟩, - | ⟨⟨b, e⟩, - | ⟨⟨c, f⟩, - | ⟨_, X⟩⟩⟩⟩ <;> simp at hX
    obtain ⟨rfl, rfl, rfl⟩ := hX
    simp at h0
    simp [row, pieces, next, feet, ending, map_piece, h0, portMark_inl, h1, h2, h3, h4, h5, h6]
    refine List.perm_iff_count.2 fun p => ?_
    simp only [List.count_cons]
    ring
  · simp at hy
    exact h7 y hy.1 hy.2.1 hy.2.2
  · simp [coloured, h1, h2, h3, h4, h5, h6]
    classical
    refine List.perm_iff_count.2 fun p => ?_
    simp only [List.count_cons]
    ring
  · exact List.reverse_perm [_, _, _]

/-- A curl is moved to the other side of its strand. -/
theorem changes_curl (a : TangleEnd I) (o : Bool) {i j : ℕ} (k : ℕ) (hij : i ≠ j) :
    Changes (swapFun (.over i) (.under i)) [a]
      [(([a], .inr (.inr (.inl a)), []), j), (([], .inr (.inr (.inr (a, a, o))), [a.flip]), i),
        (([a], .inr (.inl a.flip), []), k)]
      [(([], .inr (.inr (.inl a.flip)), [a]), j), (([a.flip], .inr (.inr (.inr (a, a, o))), []), i),
        (([], .inr (.inl a), [a]), k)] := by
  have h1 : swapFun (.over i) (.under i) (.over j) = .over j :=
    swapFun_of_chord (o := true) (o' := false) (by simpa [Mark.chord] using hij.symm)
      (by simpa [Mark.chord] using hij.symm)
  have h2 : ∀ o, swapFun (.over i) (.under i) (pieceMark o i) = pieceMark (!o) i := fun o => by
    cases o
    exacts [(if_neg (over_ne _ _).symm).trans (if_pos rfl), if_pos rfl]
  refine ⟨fun X Q hX h0 => ?_, fun y hy => ?_, ?_, .refl _, .refl _, ?_⟩
  · rcases X with - | ⟨⟨b, d⟩, - | ⟨_, X⟩⟩ <;> simp at hX
    subst hX
    obtain ⟨a, d⟩ := a
    simp at h0
    simp [row, pieces, next, feet, ending, TangleEnd.flip, map_piece, h0, h1, h2, portMark_inl,
      piece_not]
    exact .swap _ _ _
  · simp at hy
    exact swapFun_of_chord (o := true) (o' := false) hy.2.1 hy.2.1
  · simp [coloured, TangleEnd.flip, h1, h2]
    exact .swap _ _ _
  · simp [signs]

/-- A coupon turned by half a turn in one direction is the coupon turned in the other direction. -/
theorem changes_turn (x y z : TangleEnd I) (v i j k l : ℕ) : Changes id []
    [(([], .inr (.inr (.inl x)), []), i), (([x], .inr (.inr (.inl y)), [x.flip]), j),
      (([x, y], .inr (.inr (.inl z)), [y.flip, x.flip]), k),
      (([], .inl v, [z.flip, y.flip, x.flip]), l)]
    [(([], .inr (.inr (.inl z.flip)), []), k), (([z.flip], .inr (.inr (.inl y.flip)), [z]), j),
      (([z.flip, y.flip], .inr (.inr (.inl x.flip)), [y, z]), i),
      (([z.flip, y.flip, x.flip], .inl v, []), l)] := by
  refine ⟨fun X Q hX _ => ?_, fun _ _ => rfl, ?_, ?_, ?_, .refl _⟩
  · obtain rfl := List.map_eq_nil_iff.1 hX
    simp [row, pieces, next, feet, ending, TangleEnd.flip, portMark]
  · simp [coloured, TangleEnd.flip]
    exact List.reverse_perm [_, _, _]
  · exact (List.reverse_perm [i, j, k]).append_right [l]
  · exact List.reverse_perm [i, j, k]

/-- The lower ends next to an elementary tangle stay as they are. -/
theorem feet_append {bot top : ℕ → List (TangleEnd I)} (hbot : ∀ v, (bot v).length = 3)
    (htop : ∀ v, top v = []) (g : ElementaryTangle I ℕ) (j : ℕ) {A : List Foot}
    (hA : A.length = (g.dom TangleEnd.flip bot).length) (Q : List Foot) :
    feet j g (A ++ Q) = feet j g A ++ Q ∧ ending j g (A ++ Q) = ending j g A ∧
      (feet j g A).length = (g.cod TangleEnd.flip top).length := by
  rcases g with v | x | x | ⟨x, y, o⟩
  · obtain ⟨a, b, c, rfl⟩ : ∃ a b c, A = [a, b, c] :=
      List.length_eq_three.1 (by simpa [Piece.dom, hbot] using hA)
    exact ⟨rfl, rfl, by simp [feet, Piece.cod, htop]⟩
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (show A.length = 2 from hA)
    exact ⟨rfl, rfl, rfl⟩
  · obtain rfl := List.length_eq_zero_iff.1 (show A.length = 0 from hA)
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (show A.length = 2 from hA)
    exact ⟨rfl, rfl, rfl⟩

/-- Two elementary tangles side by side are met in either order. -/
theorem changes_far {bot top : ℕ → List (TangleEnd I)} (hbot : ∀ v, (bot v).length = 3)
    (htop : ∀ v, top v = []) (g h : ElementaryTangle I ℕ) (m : List (TangleEnd I)) (i j : ℕ) :
    Changes id (g.dom TangleEnd.flip bot ++ (m ++ h.dom TangleEnd.flip bot))
      [(([], g, m ++ h.dom TangleEnd.flip bot), i), ((g.cod TangleEnd.flip top ++ m, h, []), j)]
      [((g.dom TangleEnd.flip bot ++ m, h, []), j),
        (([], g, m ++ h.cod TangleEnd.flip top), i)] := by
  refine ⟨fun X Q hX _ => ?_, fun _ _ => rfl, ?_, .swap _ _ _, ?_, ?_⟩
  · obtain ⟨A, X, rfl, hA, hX⟩ := List.map_eq_append_iff.1 (hX.trans List.map_append)
    obtain ⟨P, B, rfl, hP, hB⟩ := List.map_eq_append_iff.1 (hX.trans List.map_append)
    have hA' := length_eq_of_map hA
    have hB' := length_eq_of_map hB
    have hP' := length_eq_of_map hP
    have hg := fun Q => feet_append hbot htop g i hA' Q
    have hh := fun Q => feet_append hbot htop h j hB' Q
    have e : Prod.map (portMark id) id = (id : Foot → Foot) := by
      funext a; rcases a with ⟨_ | _, _⟩ <;> rfl
    have e' : Prod.map (portMark id) (portMark id) = id := by
      funext a; rcases a with ⟨_ | _, _ | _⟩ <;> rfl
    have h1 : (A ++ P).length = (g.dom TangleEnd.flip bot ++ m).length := by simp [hA', hP']
    have h2 : (feet i g A ++ P).length = (g.cod TangleEnd.flip top ++ m).length := by
      simp [(hg []).2.2, hP']
    have h3 := fun L => row_of_length h1 L
    have h4 := fun L => row_of_length h2 L
    have h5 := fun L => pieces_of_length h1 L
    have h6 := fun L => pieces_of_length h2 L
    have h7 := fun L => row_of_length (I := I) (P := []) (p := []) rfl L
    have h8 := fun L => pieces_of_length (I := I) (P := []) (p := []) rfl L
    simp only [List.append_assoc, List.nil_append] at h3 h4 h5 h6 h7 h8
    rw [e, e', List.map_id, List.map_id]
    have h9 : ∀ L : List Foot, row (I := I) L [] = L := fun _ => rfl
    have h10 : ∀ L : List Foot, pieces (I := I) L [] = [] := fun _ => rfl
    simp only [List.append_assoc, h3, h4, h5, h6, h7, h8, h9, h10, hg, hh, List.append_nil]
    exact ⟨trivial, List.perm_append_comm⟩
  · have e : Prod.map id id = (id : Mark × I → Mark × I) := rfl
    rw [e, List.map_id]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.perm_append_comm
  · show (minima ([_] ++ [_])).Perm (minima ([_] ++ [_]))
    rw [minima_append, minima_append]
    exact List.perm_append_comm
  · show (signs ([_] ++ [_])).Perm (signs ([_] ++ [_]))
    rw [signs_append, signs_append]
    exact List.perm_append_comm

end WFoamB.SKTG.Sliced
