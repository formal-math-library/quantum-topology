import Canon.Lemmas.WFoam.SKTG.Sliced.ChangesMoves
import Canon.Lemmas.WFoam.SKTG.Sliced.Moved

/-!
# The first move comes from an isotopy of sliced diagrams

## Main results

* `WFoamB.SKTG.Sliced.moved_of_moveR1s`.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot : ℕ → List (TangleEnd I)} {e : Port → TangleEnd I} {s : ℕ → Bool}

/-- A curl on the right of a strand, at the crossing `c`. -/
def curl (a : TangleEnd I) (o : Bool) (c j k : ℕ) : List (SimpleTangle I ℕ × ℕ) :=
  [(([a], .cup a, []), j), (([], .cross a a o, [a.flip]), c), (([a], .cap a.flip, []), k)]

theorem drawable_curl {c : ℕ} {a : TangleEnd I} (h₁ : e (.inl (pieceMark (s c) c, !a.2)) = a)
    (h₂ : e (.inl (pieceMark (!s c) c, a.2)) = a.flip) :
    Drawable bot e s [c]
      [piece (.inl (pieceMark (s c) c, a.2), a.2) (.inl (pieceMark (!s c) c, !a.2))]
      (fun N => ∃ j k, j ≠ c ∧ N = curl a (s c) c j k)
      [.inl (pieceMark (s c) c, !a.2), .inl (pieceMark (!s c) c, a.2)] := by
  intro k hk
  have hk := hk c List.mem_cons_self
  refine ⟨whisk [] [a.flip] (curl a (s c) c k (k + 1)) ++ [(([], .cap a.flip, []), k + 2)],
    ⟨?_, fun L hL => ⟨[k], ?_, ?_⟩⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, Piece.cap, Piece.cup,
      whisk, curl, Layer.whisker, h₁, h₂, TangleEnd.flip]
  · simp [minima, whisk, curl, Piece.cross, Piece.cap, Piece.cup, Layer.whisker]
  · simp only [List.map_cons, h₁, h₂, List.map_nil] at hL
    obtain ⟨⟨f₀, _⟩, ⟨f₁, _⟩, rfl⟩ := List.length_eq_two.1
      (show L.length = 2 by simpa using congrArg List.length hL)
    simp only [List.map_cons, List.cons.injEq] at hL
    obtain ⟨rfl, rfl, -⟩ := hL
    simp [pieces, ending, next, feet, Piece.cross, Piece.cap, Piece.cup, whisk, curl, Layer.whisker]
    rw [piece_not]
    refine .perm_left (List.perm_append_comm (l₁ := [_, _])) (refines_bend.perm_right ?_)
    exact List.perm_iff_count.2 fun y => by
      simp only [List.append_eq, List.nil_append, List.count_cons, List.count_nil]
      omega
  · simp [whisk, curl]
    omega
  · simp [whisk, curl]
  · simp [minima, whisk, curl, Piece.cross, Piece.cap, Piece.cup, Layer.whisker]
  · simp [signs, whisk, curl, Piece.cross, Piece.cap, Piece.cup, Layer.whisker]
  · exact ⟨[], _, _, [], [a.flip], ⟨k, k + 1, by omega, rfl⟩, rfl⟩

variable {c : List I} {d d' : Diagram Bool}

/-- **A kink is turned over** by an isotopy of sliced diagrams. -/
theorem moved_of_moveR1s (h : IsDiagram d) (he : Labels e d)
    (hbot : ∀ v, bot v = (aroundVertex v).map e)
    (hc : List.Forall₂ (fun w i => ∀ x ∈ w, (e (.inl (x, true))).1 = i) d.loops c)
    (hm : MoveR1s d d') : Moved bot ((tangleEnds d).map e) c d d' := by
  have h' := h.moveR1s hm
  obtain ⟨i, hi, hadj, rfl⟩ := hm
  have hi := List.mem_range.1 hi
  have hp := h.isPlain
  have hadj' : Adjacent (pieceMark (sgn d i) i) (pieceMark (!sgn d i) i) d := by
    cases sgn d i
    exacts [hadj.symm, hadj]
  have hj := joined_of_adjacent hadj'
  set b := decide (Before (pieceMark (sgn d i) i) (pieceMark (!sgn d i) i) d) with hb
  obtain ⟨ha, ha', -⟩ := hj.across hp.valid hp.wen
  have hX := fun b => he.inl hp hi (sgn d i) b
  have hY := fun b => he.inl hp hi (!sgn d i) b
  rw [← he.joined hp hi hi hj] at hY
  set x := (e (.inl (pieceMark (sgn d i) i, true))).1 with hx
  have hdr := drawable_curl (bot := bot) (e := e) (s := sgn d) (c := i) (a := (x, b)) (by simp [hX])
    (by simp [hY, TangleEnd.flip])
  have hr := isRotated_corners (sgn d i) b b i
  rw [beq_self_eq_true, beq_true] at hr
  obtain ⟨W, D, hW, h₁, h₂, B, N, C', p, q, ⟨j, k, hij, rfl⟩, rfl⟩ := exists_contains h he hbot hc
    (List.nodup_singleton i) List.nodup_nil (by simpa using hi) (by simp) (.cons hr .nil)
    (List.perm_iff_count.2 fun y => by
      simp only [corners, List.flatten_singleton, List.count_append, count_places_piece,
        List.count_cons, List.count_nil]
      simp [places]
      omega)
    (List.cons_subset.2 ⟨piece_mem_links hj, List.nil_subset _⟩)
    (fun C h => Drawn.erase (p := [_]) h ha') hdr (by
      rintro N ⟨j, k, -, rfl⟩ m hm y hy
      obtain rfl := List.mem_singleton.1 hm
      rcases eq_pieceMark_or hy (sgn d m) with rfl | rfl
      · simp [curl, coloured, Piece.cross, Piece.cup, Piece.cap, hX]
      · simp [curl, coloured, Piece.cross, Piece.cup, Piece.cap, hY])
  have hE : WordEquivalent (IsotopyMove bot fun _ => []) bot (fun _ => []) [(x, b)]
      ((curl (x, b) (sgn d i) i j k).map Prod.fst)
      [([], .cup (x, !b), [(x, b)]), ([(x, !b)], .cross (x, b) (x, b) (sgn d i), []),
        ([], .cap (x, b), [(x, b)])] [(x, b)] :=
    .of_rel (.inl (.inr ⟨(x, b), sgn d i, rfl, rfl⟩)) (by
      simp [curl, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, Piece.cap,
        Piece.cup, TangleEnd.flip]) (by
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, Piece.cap,
        Piece.cup, TangleEnd.flip])
  refine moved_of_changes (fun v => by simp [hbot, aroundVertex]) hW h₁ h₂ (by simp [curl])
    (changes_curl (x, b) (sgn d i) k hij.symm) hE (fun y => ?_) hp.valid h'.isPlain.valid
      (by simp [tangleEnds])
  have hcr : crossings (curl (x, b) (sgn d i) i j k) = [i] := rfl
  rw [hcr]
  by_cases hy : y.chord = some i
  · refine .inr ⟨i, List.mem_singleton_self i, i, List.mem_singleton_self i, hy, ?_⟩
    split_ifs
    exacts [rfl, rfl, hy]
  · exact .inl ⟨by simpa using hy, swapFun_of_chord (o := true) (o' := false) hy hy⟩

end WFoamB.SKTG.Sliced
