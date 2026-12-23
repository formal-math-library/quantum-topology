import Canon.Lemmas.WFoam.SKTG.Sliced.ChangesMoves
import Canon.Lemmas.WFoam.SKTG.Sliced.Moved

/-!
# The third move comes from an isotopy of sliced diagrams

## Main results

* `WFoamB.SKTG.Sliced.moved_of_moveR3`.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot : ℕ → List (TangleEnd I)} {e : Port → TangleEnd I} {s : ℕ → Bool}

/-- Three strands that cross pairwise. -/
def triangle (x y z : TangleEnd I) (o : Bool) (i j k : ℕ) : List (SimpleTangle I ℕ × ℕ) :=
  [(([], .cross x y o, [z]), i), (([y], .cross x z o, []), j), (([], .cross y z o, [x]), k)]

theorem drawable_triangle {x y z : TangleEnd I} {o : Bool} {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hi : s i = (o == (x.2 == y.2))) (hj : s j = (o == (x.2 == z.2)))
    (hk : s k = (o == (y.2 == z.2))) (h₁ : e (.inl (pieceMark o i, !x.2)) = x)
    (h₂ : e (.inl (pieceMark (!o) i, !y.2)) = y) (h₃ : e (.inl (pieceMark (!o) j, !z.2)) = z)
    (h₄ : e (.inl (pieceMark o j, x.2)) = x.flip) (h₅ : e (.inl (pieceMark o k, y.2)) = y.flip)
    (h₆ : e (.inl (pieceMark (!o) k, z.2)) = z.flip) :
    Drawable bot e s [i, j, k]
      [piece (.inl (pieceMark o i, x.2), x.2) (.inl (pieceMark o j, !x.2)),
        piece (.inl (pieceMark (!o) i, y.2), y.2) (.inl (pieceMark o k, !y.2)),
        piece (.inl (pieceMark (!o) j, z.2), z.2) (.inl (pieceMark (!o) k, !z.2))]
      (fun N => N = triangle x y z o i j k)
      [.inl (pieceMark o i, !x.2), .inl (pieceMark (!o) i, !y.2), .inl (pieceMark (!o) j, !z.2),
        .inl (pieceMark o j, x.2), .inl (pieceMark o k, y.2), .inl (pieceMark (!o) k, z.2)] := by
  intro n hn
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hn
  obtain ⟨hi', hj', hk'⟩ := hn
  refine ⟨whisk [] [x.flip, y.flip, z.flip] (triangle x y z o i j k) ++
    [(([z, y], .cap x.flip, [y.flip, z.flip]), n), (([z], .cap y.flip, [z.flip]), n + 1),
      (([], .cap z.flip, []), n + 2)], ⟨?_, fun L hL => ⟨[], ?_, .perm ?_⟩⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, Piece.cap,
      whisk, triangle, Layer.whisker, h₁, h₂, h₃, h₄, h₅, h₆]
  · simp [minima, whisk, triangle, Piece.cross, Piece.cap, Layer.whisker]
  · simp only [List.map_cons, h₁, h₂, h₃, h₄, h₅, h₆, List.map_nil] at hL
    rcases L with - | ⟨⟨f₀, _⟩, - | ⟨⟨f₁, _⟩, - | ⟨⟨f₂, _⟩, - | ⟨⟨f₃, _⟩, - | ⟨⟨f₄, _⟩,
        - | ⟨⟨f₅, _⟩, L⟩⟩⟩⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false] at hL
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, hL⟩ := hL
    obtain rfl := List.map_eq_nil_iff.1 hL
    simp [pieces, ending, next, feet, Piece.cross, Piece.cap, whisk, triangle, Layer.whisker]
    refine List.perm_iff_count.2 fun p => ?_
    simp only [List.count_cons, List.count_nil]
    omega
  · simp [whisk, triangle]
    omega
  · simp [whisk, triangle]
  · simp [minima, whisk, triangle, Piece.cross, Piece.cap, Layer.whisker]
  · simp [signs, whisk, triangle, Piece.cross, Piece.cap, Layer.whisker, hi, hj, hk]
  · exact ⟨[], _, _, [], _, rfl, rfl⟩

variable {c : List I} {d : Diagram Bool}

/-- The crossings of three strands that cross pairwise are drawn together. -/
theorem Drawn.triangle {σ : Port → Port} {C : List (List Port)} {o a b c : Bool} {i j k : ℕ}
    (h : Drawn σ (corners o a b i :: corners o a c j :: corners o b c k :: C))
    (h₁ : σ (.inl (pieceMark o i, a)) = .inl (pieceMark o j, !a))
    (h₂ : σ (.inl (pieceMark (!o) i, b)) = .inl (pieceMark o k, !b))
    (h₃ : σ (.inl (pieceMark (!o) j, c)) = .inl (pieceMark (!o) k, !c)) :
    Drawn σ ([.inl (pieceMark o i, !a), .inl (pieceMark (!o) i, !b), .inl (pieceMark (!o) j, !c),
      .inl (pieceMark o j, a), .inl (pieceMark o k, b), .inl (pieceMark (!o) k, c)] :: C) := by
  have h₄ := Drawn.contract (p := [_, _]) (q := [_]) h h₁
  have h₅ := Drawn.contract (p := [_, _, _, _, _]) (q := []) h₄ h₂
  exact Drawn.erase (p := [_, _, _, _]) (q := [_, _]) h₅ h₃

/-- A strand is moved across a crossing of two others. -/
theorem moved_of_triangle (h : IsDiagram d) (he : Labels e d)
    (hbot : ∀ v, bot v = (aroundVertex v).map e)
    (hc : List.Forall₂ (fun w i => ∀ x ∈ w, (e (.inl (x, true))).1 = i) d.loops c)
    {o a b c' : Bool} {i j k : ℕ} (hi : i < d.chords.length) (hj : j < d.chords.length)
    (hk : k < d.chords.length) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : sgn d i = (o == (a == b))) (hsj : sgn d j = (o == (a == c')))
    (hsk : sgn d k = (o == (b == c')))
    (h₁ : Joined d (pieceMark o i, a) (pieceMark o j, !a))
    (h₂ : Joined d (pieceMark (!o) i, b) (pieceMark o k, !b))
    (h₃ : Joined d (pieceMark (!o) j, c') (pieceMark (!o) k, !c'))
    (hv : (d.mapMarks (triangleMap o (!o) i j k)).Valid) :
    Moved bot ((tangleEnds d).map e) c d (d.mapMarks (triangleMap o (!o) i j k)) := by
  have hp := h.isPlain
  obtain ⟨e₁, -⟩ := h₁.across hp.valid hp.wen
  obtain ⟨e₂, -⟩ := h₂.across hp.valid hp.wen
  obtain ⟨e₃, -⟩ := h₃.across hp.valid hp.wen
  have hXi := fun b => he.inl hp hi o b
  have hXj := fun b => he.inl hp hj o b
  have hYi := fun b => he.inl hp hi (!o) b
  have hYk := fun b => he.inl hp hk o b
  have hZj := fun b => he.inl hp hj (!o) b
  have hZk := fun b => he.inl hp hk (!o) b
  rw [← he.joined hp hi hj h₁] at hXj
  rw [← he.joined hp hi hk h₂] at hYk
  rw [← he.joined hp hj hk h₃] at hZk
  set x := (e (.inl (pieceMark o i, true))).1
  set y := (e (.inl (pieceMark (!o) i, true))).1
  set z := (e (.inl (pieceMark (!o) j, true))).1
  have hdr := drawable_triangle (bot := bot) (e := e) (s := sgn d) (x := (x, a)) (y := (y, b))
    (z := (z, c')) hij hik hjk hsi hsj hsk (by simp [hXi]) (by simp [hYi]) (by simp [hZj])
    (by simp [hXj, TangleEnd.flip]) (by simp [hYk, TangleEnd.flip]) (by simp [hZk, TangleEnd.flip])
  have r₁ : aroundCrossing (sgn d i) i ~r corners o a b i := hsi ▸ isRotated_corners o a b i
  have r₂ : aroundCrossing (sgn d j) j ~r corners o a c' j := hsj ▸ isRotated_corners o a c' j
  have r₃ : aroundCrossing (sgn d k) k ~r corners o b c' k := hsk ▸ isRotated_corners o b c' k
  obtain ⟨W, D, hW, h₄, h₅, B, N, C', p, q, rfl, rfl⟩ := exists_contains h he hbot hc
    (cs := [i, j, k]) (by simp [hij, hik, hjk]) List.nodup_nil (by simp [hi, hj, hk]) (by simp)
    (.cons r₁ (.cons r₂ (.cons r₃ .nil)))
    (List.perm_iff_count.2 fun y => by
      simp only [corners, List.flatten_cons, List.flatten_nil, List.count_append,
        count_places_piece, List.count_cons, List.count_nil]
      simp [places]
      omega)
    (List.cons_subset.2 ⟨piece_mem_links h₁, List.cons_subset.2 ⟨piece_mem_links h₂,
      List.cons_subset.2 ⟨piece_mem_links h₃, List.nil_subset _⟩⟩⟩)
    (fun C h => h.triangle e₁ e₂ e₃) hdr (by
      rintro N rfl m hm y hy
      rcases eq_pieceMark_or hy o with rfl | rfl <;> simp at hm <;>
        rcases hm with rfl | rfl | rfl <;>
          simp [triangle, coloured, Piece.cross, hXi, hXj, hYi, hYk, hZj, hZk])
  have hE : WordEquivalent (IsotopyMove bot fun _ => []) bot (fun _ => []) [(x, a), (y, b), (z, c')]
      ((triangle (x, a) (y, b) (z, c') o i j k).map Prod.fst)
      [([(x, a)], .cross (y, b) (z, c') o, []), ([], .cross (x, a) (z, c') o, [(y, b)]),
        ([(z, c')], .cross (x, a) (y, b) o, [])] [(z, c'), (y, b), (x, a)] :=
    .of_rel (.inl (.triangle _ _ _ _)) (by repeat' constructor) (by repeat' constructor)
  refine moved_of_changes (fun v => by simp [hbot, aroundVertex]) hW h₄ h₅ (by simp [triangle])
    (changes_triangle (x, a) (y, b) (z, c') o hij hik hjk) hE (fun m => ?_) hp.valid hv
      (by simp [tangleEnds])
  have hcr : crossings (triangle (x, a) (y, b) (z, c') o i j k) = [i, j, k] := rfl
  rw [hcr]
  by_cases hm : ∃ l ∈ [i, j, k], m.chord = some l
  · have key : ∀ {x y z : Mark}, (∃ l ∈ [i, j, k], x.chord = some l) →
        (∃ l ∈ [i, j, k], y.chord = some l) → (∃ l ∈ [i, j, k], z.chord = some l) →
          ∃ l ∈ [i, j, k], (swapFun x y z).chord = some l := fun {x y z} hx hy hz => by
      show ∃ l ∈ [i, j, k], (if z = x then y else if z = y then x else z).chord = some l
      split_ifs <;> assumption
    have hi' : ∀ o, ∃ l ∈ [i, j, k], (pieceMark o i).chord = some l := fun o =>
      ⟨i, by simp, chord_pieceMark o i⟩
    have hj' : ∀ o, ∃ l ∈ [i, j, k], (pieceMark o j).chord = some l := fun o =>
      ⟨j, by simp, chord_pieceMark o j⟩
    have hk' : ∀ o, ∃ l ∈ [i, j, k], (pieceMark o k).chord = some l := fun o =>
      ⟨k, by simp, chord_pieceMark o k⟩
    obtain ⟨l, hl, hl'⟩ := hm
    obtain ⟨l', hl'', hm'⟩ := key (hk' !!o) (hi' !o) (key (hk' !o) (hj' !o) (key (hi' o) (hj' o)
      ⟨l, hl, hl'⟩))
    rw [triangleMap, legMark_eq, legMark_eq]
    exact .inr ⟨l, hl, l', hl'', hl', hm'⟩
  · have hm' : m.chord ≠ some i ∧ m.chord ≠ some j ∧ m.chord ≠ some k := by simpa using hm
    exact .inl ⟨by simpa using hm',
      (triangleMap_apply o (!o) hij hik hjk).2.2.2.2.2.2 m hm'.1 hm'.2.1 hm'.2.2⟩

/-- **The third move** comes from an isotopy of sliced diagrams. -/
theorem moved_of_moveR3 (h : IsDiagram d) (he : Labels e d)
    (hbot : ∀ v, bot v = (aroundVertex v).map e)
    (hc : List.Forall₂ (fun w i => ∀ x ∈ w, (e (.inl (x, true))).1 = i) d.loops c)
    {d' : Diagram Bool} (hm : MoveR3 d d') : Moved bot ((tangleEnds d).map e) c d d' := by
  have hv := (h.moveR3 hm).isPlain.valid
  obtain ⟨i, hi, j, hj, k, hk, hik, hT, hM, hB, h1, h2, rfl⟩ := hm
  have hij : i ≠ j := fun e => h.1.ne_of_adjacent Sum.inl_ne_inr hT (congrArg Mark.over e)
  have hjk : j ≠ k := fun e => h.1.ne_of_adjacent Sum.inl_ne_inr hB (congrArg Mark.under e)
  have hi := List.mem_range.1 hi
  have hj := List.mem_range.1 hj
  have hk := List.mem_range.1 hk
  have hJT := joined_of_adjacent hT
  have hJM := joined_of_adjacent hM
  have hJB := joined_of_adjacent hB
  set a := decide (Before (Mark.over i) (Mark.over j) d) with ha
  set b := decide (Before (Mark.under i) (Mark.over k) d) with hb
  set c' := decide (Before (Mark.under j) (Mark.under k) d) with hc'
  have hs : (sgn d i = (true == (a == b)) ∧ sgn d j = (true == (a == c')) ∧
      sgn d k = (true == (b == c'))) ∨ (sgn d k = (false == ((!c') == !b)) ∧
        sgn d j = (false == ((!c') == !a)) ∧ sgn d i = (false == ((!b) == !a))) := by
    have : ∀ a b c u v w : Bool, (u = v ↔ (b = true ↔ c = true)) → (v = w ↔ (a = true ↔ b = true)) →
        (u = (true == (a == b)) ∧ v = (true == (a == c)) ∧ w = (true == (b == c))) ∨
          (w = (false == ((!c) == !b)) ∧ v = (false == ((!c) == !a)) ∧
            u = (false == ((!b) == !a))) := by
      intro a b c u v w
      cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> simp
    exact this a b c' _ _ _ (by simpa [hb, hc'] using h1) (by simpa [ha, hb] using h2)
  have ho : ∀ {k l}, k ≠ l → Mark.over k ≠ Mark.over l := fun h e => h (over_inj e)
  have hu : ∀ {k l}, k ≠ l → Mark.under k ≠ Mark.under l := fun h e => h (under_inj e)
  have e₀ := swapFun_comm (hu hij) (hu hik) (over_ne k j) (over_ne k k)
  obtain ⟨e₁, -, e₂⟩ := comp_comp_of_commute
    (swapFun_comm (over_ne i i) (ho hik) (over_ne j i) (ho hjk))
    (swapFun_comm (over_ne i j) (over_ne i k) (over_ne j j) (over_ne j k)) e₀
  simp only [swapMarks_eq, mapMarks_mapMarks] at hv ⊢
  rcases hs with ⟨hi', hj', hk'⟩ | ⟨hk', hj', hi'⟩
  · have hρ : triangleMap true (!true) i j k = swapFun (Mark.under j) (Mark.under k) ∘
        swapFun (Mark.under i) (Mark.over k) ∘ swapFun (Mark.over i) (Mark.over j) := by
      rw [← Function.comp_assoc, ← e₀, swapFun_symm (Mark.under i), swapFun_symm (Mark.under j)]
      rfl
    rw [← hρ] at hv ⊢
    exact moved_of_triangle h he hbot hc hi hj hk hij hik hjk hi' hj' hk' hJT hJM hJB hv
  · have key : ∀ {x y : Mark} {b : Bool}, Joined d (x, b) (y, !b) → Joined d (y, !b) (x, !!b) :=
      fun h => (Bool.not_not _).symm ▸ h.symm
    have hρ : triangleMap false (!false) k j i = swapFun (Mark.under j) (Mark.under k) ∘
        swapFun (Mark.under i) (Mark.over k) ∘ swapFun (Mark.over i) (Mark.over j) := by
      rw [e₁, ← e₂, swapFun_symm (Mark.under j)]
      rfl
    rw [← hρ] at hv ⊢
    exact moved_of_triangle h he hbot hc hk hj hi hjk.symm hik.symm hij.symm hk' hj' hi'
      (key hJB) (key hJM) (key hJT) hv

end WFoamB.SKTG.Sliced
