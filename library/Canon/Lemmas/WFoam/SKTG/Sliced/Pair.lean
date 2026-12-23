import Canon.Lemmas.WFoam.SKTG.Sliced.ErasesMoves
import Canon.Lemmas.WFoam.SKTG.Sliced.Moved

/-!
# The second move comes from an isotopy of sliced diagrams

## Main results

* `WFoamB.SKTG.Sliced.moved_of_moveR2`.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot : ℕ → List (TangleEnd I)} {e : Port → TangleEnd I} {s : ℕ → Bool}

/-- Two strands that cross twice, in opposite ways. -/
def bigon (x y : TangleEnd I) (o : Bool) (i j : ℕ) : List (SimpleTangle I ℕ × ℕ) :=
  [(([], .cross x y o, []), i), (([], .cross y x !o, []), j)]

theorem drawable_bigon {x y : TangleEnd I} {o : Bool} {i j : ℕ} (hij : i ≠ j)
    (hi : s i = (o == (x.2 == y.2))) (hj : s j = ((!o) == (y.2 == x.2)))
    (h₁ : e (.inl (pieceMark o i, !x.2)) = x) (h₂ : e (.inl (pieceMark (!o) i, !y.2)) = y)
    (h₃ : e (.inl (pieceMark (!o) j, y.2)) = y.flip) (h₄ : e (.inl (pieceMark o j, x.2)) = x.flip) :
    Drawable bot e s [i, j]
      [piece (.inl (pieceMark o i, x.2), x.2) (.inl (pieceMark o j, !x.2)),
        piece (.inl (pieceMark (!o) i, y.2), y.2) (.inl (pieceMark (!o) j, !y.2))]
      (fun N => N = bigon x y o i j)
      [.inl (pieceMark o i, !x.2), .inl (pieceMark (!o) i, !y.2), .inl (pieceMark (!o) j, y.2),
        .inl (pieceMark o j, x.2)] := by
  intro n hn
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hn
  obtain ⟨hi', hj'⟩ := hn
  refine ⟨whisk [] [y.flip, x.flip] (bigon x y o i j) ++
    [(([x], .cap y.flip, [x.flip]), n), (([], .cap x.flip, []), n + 1)],
      ⟨?_, fun L hL => ⟨[], ?_, .perm ?_⟩⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, Piece.cap,
      whisk, bigon, Layer.whisker, h₁, h₂, h₃, h₄]
  · simp [minima, whisk, bigon, Piece.cross, Piece.cap, Layer.whisker]
  · simp only [List.map_cons, h₁, h₂, h₃, h₄, List.map_nil] at hL
    rcases L with - | ⟨⟨f₀, _⟩, - | ⟨⟨f₁, _⟩, - | ⟨⟨f₂, _⟩, - | ⟨⟨f₃, _⟩, L⟩⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false] at hL
    obtain ⟨rfl, rfl, rfl, rfl, hL⟩ := hL
    obtain rfl := List.map_eq_nil_iff.1 hL
    simp [pieces, ending, next, feet, Piece.cross, Piece.cap, whisk, bigon, Layer.whisker]
    refine List.perm_iff_count.2 fun p => ?_
    simp only [List.count_cons, List.count_nil]
    omega
  · simp [whisk, bigon]
    omega
  · simp [whisk, bigon]
  · simp [minima, whisk, bigon, Piece.cross, Piece.cap, Layer.whisker]
  · simp [signs, whisk, bigon, Piece.cross, Piece.cap, Layer.whisker, hi, hj]
  · exact ⟨[], _, _, [], _, rfl, rfl⟩

variable {c : List I} {d d' : Diagram Bool} {t : List (TangleEnd I)}

/-- The two crossings of two strands that cross twice, in opposite ways, are drawn together. -/
theorem Drawn.bigon {σ : Port → Port} {C : List (List Port)} {o a b : Bool} {i j : ℕ}
    (h : Drawn σ (corners o a b i :: corners o a (!b) j :: C))
    (h₁ : σ (.inl (pieceMark o i, a)) = .inl (pieceMark o j, !a))
    (h₂ : σ (.inl (pieceMark (!o) j, !b)) = .inl (pieceMark (!o) i, b)) :
    Drawn σ ([.inl (pieceMark o i, !a), .inl (pieceMark (!o) i, !b), .inl (pieceMark (!o) j, b),
      .inl (pieceMark o j, a)] :: C) := by
  rw [corners, corners, Bool.not_not] at h
  exact Drawn.erase (p := [_, _, _, _]) (q := []) (Drawn.contract (p := [_, _]) (q := [_]) h h₁) h₂

/-- **The second move** comes from an isotopy of sliced diagrams. -/
theorem moved_of_moveR2 (h : IsDiagram d) (he : Labels e d)
    (hbot : ∀ v, bot v = (aroundVertex v).map e)
    (hc : List.Forall₂ (fun w i => ∀ x ∈ w, (e (.inl (x, true))).1 = i) d.loops c)
    (hm : MoveR2 d d') : Moved bot ((tangleEnds d).map e) c d d' := by
  have hp := h.isPlain
  obtain ⟨i, hi, j, hj, hs, hO, hU, rfl⟩ := hm
  have hij : i ≠ j := fun e => hs (e ▸ rfl)
  have hi := List.mem_range.1 hi
  have hj := List.mem_range.1 hj
  have hJO := joined_of_adjacent hO
  have hJU := joined_of_adjacent hU
  obtain ⟨o, a, b, h₁, h₂, hsi⟩ : ∃ o a b, Joined d (pieceMark o i, a) (pieceMark o j, !a) ∧
      Joined d (pieceMark (!o) i, b) (pieceMark (!o) j, !b) ∧ sgn d i = (o == (a == b)) := by
    by_cases hs' : sgn d i = (decide (Before (Mark.over i) (Mark.over j) d) ==
      decide (Before (Mark.under i) (Mark.under j) d))
    · exact ⟨true, _, _, hJO, hJU, by simpa using hs'⟩
    · have key : ∀ u v w : Bool, u ≠ (v == w) → u = (false == (w == v)) := by decide
      exact ⟨false, _, _, hJU, hJO, key _ _ _ hs'⟩
  have hsj : sgn d j = ((!o) == (b == a)) := by
    have key : ∀ u v w x y : Bool, u ≠ v → u = (w == (x == y)) → v = ((!w) == (y == x)) := by decide
    exact key _ _ _ _ _ hs hsi
  obtain ⟨e₁, -⟩ := h₁.across hp.valid hp.wen
  obtain ⟨-, e₂, -⟩ := h₂.across hp.valid hp.wen
  have hXi := fun b => he.inl hp hi o b
  have hXj := fun b => he.inl hp hj o b
  have hYi := fun b => he.inl hp hi (!o) b
  have hYj := fun b => he.inl hp hj (!o) b
  rw [← he.joined hp hi hj h₁] at hXj
  rw [← he.joined hp hi hj h₂] at hYj
  set x := (e (.inl (pieceMark o i, true))).1
  set y := (e (.inl (pieceMark (!o) i, true))).1
  have hdr := drawable_bigon (bot := bot) (e := e) (s := sgn d) (x := (x, a)) (y := (y, b)) hij hsi
    hsj (by simp [hXi]) (by simp [hYi]) (by simp [hYj, TangleEnd.flip])
    (by simp [hXj, TangleEnd.flip])
  have r₁ : aroundCrossing (sgn d i) i ~r corners o a b i := hsi ▸ isRotated_corners o a b i
  have r₂ : aroundCrossing (sgn d j) j ~r corners o a (!b) j := by
    have h₃ : sgn d j = (o == (a == !b)) := hsj.trans (by cases o <;> cases a <;> cases b <;> rfl)
    exact h₃ ▸ isRotated_corners o a (!b) j
  obtain ⟨W, D, hW, h₄, h₅, B, N, C', p, q, rfl, rfl⟩ := exists_contains h he hbot hc
    (cs := [i, j]) (by simp [hij]) List.nodup_nil (by simp [hi, hj]) (by simp)
    (.cons r₁ (.cons r₂ .nil))
    (List.perm_iff_count.2 fun y => by
      simp only [corners, List.flatten_cons, List.flatten_nil, List.count_append,
        count_places_piece, List.count_cons, List.count_nil]
      simp [places]
      omega)
    (List.cons_subset.2 ⟨piece_mem_links h₁, List.cons_subset.2 ⟨piece_mem_links h₂,
      List.nil_subset _⟩⟩)
    (fun C h => h.bigon e₁ e₂) hdr (by
      rintro N rfl m hm y hy
      rcases eq_pieceMark_or hy o with rfl | rfl <;> simp at hm <;> rcases hm with rfl | rfl <;>
        simp [bigon, coloured, Piece.cross, hXi, hXj, hYi, hYj])
  have hE : WordEquivalent (IsotopyMove bot fun _ => []) bot (fun _ => []) [(x, a), (y, b)]
      ((bigon (x, a) (y, b) o i j).map Prod.fst) [] [(x, a), (y, b)] :=
    .of_rel (.inl (.cancel _ _ _)) (by repeat' constructor) (by repeat' constructor)
  obtain ⟨hB, hC⟩ := isPath_context hW (by simp [bigon]) hE.1
  obtain ⟨hW₁, hW₂, hI⟩ := hE.context (B.map Prod.fst) (C'.map Prod.fst) p q rfl rfl hB hC
  have hb : ∀ v, (bot v).length = 3 := fun v => by simp [hbot, aroundVertex]
  have eW : B ++ whisk p q (bigon (x, a) (y, b) o i j) ++ C' =
      B ++ ((p, .cross (x, a) (y, b) o, q), i) :: ((p, .cross (y, b) (x, a) !o, q), j) :: C' := by
    simp [whisk, bigon, Layer.whisker]
  rw [eW] at hW h₄ h₅
  have hF := fits_of_isPath hb (fun _ => rfl) hW (L := []) rfl
  have hD : D.HasSkeleton := by
    have h₆ := hp.valid.1
    rw [← h₅, without, strandEnds_reword] at h₆
    exact h₆
  have hs₁ : (B ++ C').Sublist (B ++ ((p, .cross (x, a) (y, b) o, q), i) ::
      ((p, .cross (y, b) (x, a) !o, q), j) :: C') :=
    .append (.refl _) (.cons _ (.cons _ (.refl _)))
  have hx : ∀ z : Mark, z ∉ [pieceMark o i, pieceMark (!o) i, pieceMark (!o) j, pieceMark (!!o) j] ↔
      ∀ k ∈ [i, j], z.chord ≠ some k := fun z => by
    have h₁ := chord_eq_some_iff o (z := z) (i := i)
    have h₂ := chord_eq_some_iff (!o) (z := z) (i := j)
    simp [h₁, h₂]
    tauto
  have h₆ := h₄.erase hb (fun _ => rfl) hW (h₄.nodes_perm hF.1 hD)
    (erases_pair hb (fun _ => rfl) hW h₄.nodup) (fun z hz hz' => by
      rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons] at hz
      rw [List.flatMap_append]
      have hz' := (hx _).1 hz'
      rcases List.mem_append.1 hz with hz | hz
      · exact List.mem_append_left _ hz
      rcases List.mem_append.1 hz with hz | hz
      · exact absurd (chord_of_mem_coloured hz) (hz' i List.mem_cons_self)
      rcases List.mem_append.1 hz with hz | hz
      · exact absurd (chord_of_mem_coloured hz) (hz' j (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact List.mem_append_right _ hz) (hs₁.map _ |>.nodup h₄.nodup) (hs₁.filterMap _).subset
  obtain ⟨f, hf⟩ := (numbers_self hp.valid).without (cs := [i, j]) (by
    simp [names, hp.valid.mem_marks, hi, hj])
  have ht : (tangleEnds d).length = d.ends := by simp [tangleEnds]
  refine ⟨⟨_, hW₁⟩, ⟨_, hW₂⟩, ⟨_, sgn d, D, id, ?_, by simpa [ht] using h₄, ?_⟩,
    ⟨B ++ C', sgn d, erase [pieceMark o i, pieceMark (!o) i, pieceMark (!o) j, pieceMark (!!o) j] D,
      f, ?_, ?_, ?_⟩, hI⟩
  · simp [bigon, Layer.whisker]
  · rw [h₅]
    exact numbers_self hp.valid
  · simp
  · have h₇ : Marked d.ends (d.removeChords [i, j]).vertices c [] (sgn d) _ _ := h₆
    simpa [ht] using h₇
  · rw [List.map_id] at hf
    refine Eq.mp (congrArg (fun D => Numbers f (sgn d) D _) ?_) hf
    conv_lhs => rw [← h₅]
    unfold erase
    rw [without, without, without, mapWords_eq_reword, reword_reword, reword_reword]
    refine reword_congr (fun w hw => ?_) _
    rw [List.filter_filter, List.filter_filter]
    refine List.filter_congr fun z _ => ?_
    have hm : minima (B ++ ((p, .cross (x, a) (y, b) o, q), i) ::
        ((p, .cross (y, b) (x, a) !o, q), j) :: C') = minima (B ++ C') := by
      rw [minima_append, minima_append]
      rfl
    simp only [hx, hm, Bool.and_comm]

end WFoamB.SKTG.Sliced
