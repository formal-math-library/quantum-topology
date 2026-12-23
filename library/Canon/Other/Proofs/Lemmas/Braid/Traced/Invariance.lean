import Canon.Other.Proofs.Lemmas.Braid.Traced.Moves
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Loose

/-!
# The braid of a sliced diagram is unique up to Markov moves

Slices act as operations of traced braids, and every move of plain sliced diagrams, whiskered and
in every context, gives equivalent traced braids. A closed diagram thus has a braid up to Markov
moves.
-/

namespace Canon.TracedBraid

open SlicedTangle

variable {n : ℕ}

/-- The operation of a generator among `p` pairs of ends, with `i` downward and `j` upward ends on
its left. -/
def genOp (g : Generator Unit (NoCoupon Unit)) (p i j : ℕ) :
    (Σ n, BraidGroup n) → Σ n, BraidGroup n :=
  match g with
  | .crossing a b o => crossing p i j a.2 b.2 o
  | .cup _ => cup i j
  | .cap _ => cap p i j
  | .coupon box => nomatch box

theorem evalSlice_eq (y : Slice Unit (NoCoupon Unit)) (x : Σ n, BraidGroup n) :
    evalSlice y x = genOp y.gen (downs y.src) (downs y.left) (ups y.left) x := by
  obtain ⟨l, g, r⟩ := y
  cases g with
  | coupon box => exact box.elim
  | _ => rfl

@[simp]
theorem downs_cons (a : TangleEnd Unit) (s : List (TangleEnd Unit)) :
    downs (a :: s) = downCount a.2 + downs s := by
  obtain ⟨-, _ | _⟩ := a <;> simp [downs, downCount, add_comm]

@[simp]
theorem ups_cons (a : TangleEnd Unit) (s : List (TangleEnd Unit)) :
    ups (a :: s) = upCount a.2 + ups s := by
  obtain ⟨-, _ | _⟩ := a <;> simp [ups, upCount, add_comm]

@[simp] theorem downs_nil : downs [] = 0 := rfl

@[simp] theorem ups_nil : ups [] = 0 := rfl

@[simp]
theorem downs_append (s t : List (TangleEnd Unit)) : downs (s ++ t) = downs s + downs t :=
  List.countP_append ..

@[simp]
theorem ups_append (s t : List (TangleEnd Unit)) : ups (s ++ t) = ups s + ups t :=
  List.countP_append ..

@[simp]
theorem downCount_not (a : Bool) : downCount (!a) = upCount a := by cases a <;> rfl

@[simp]
theorem upCount_not (a : Bool) : upCount (!a) = downCount a := by cases a <;> rfl

theorem downCount_add_upCount (a : Bool) : downCount a + upCount a = 1 := by cases a <;> rfl

theorem passes_gen (g : Generator Unit (NoCoupon Unit)) :
    Passes (downs g.src) (ups g.src) (downs g.tgt) (genOp g) := by
  cases g with
  | crossing a b o =>
    show Passes _ _ _ fun p i j => crossing p i j a.2 b.2 o
    simpa [Generator.src, Generator.tgt, add_comm (downCount b.2)] using passes_crossing a.2 b.2 o
  | cup a =>
    show Passes _ _ _ fun _ i j => TracedBraid.cup i j
    simpa [Generator.src, Generator.tgt, TangleEnd.flip, downCount_add_upCount] using passes_cup
  | cap a =>
    show Passes _ _ _ fun p i j => TracedBraid.cap p i j
    simpa [Generator.src, Generator.tgt, TangleEnd.flip, downCount_add_upCount, add_comm] using
      passes_cap
  | coupon box => exact box.elim

/-- What passes minima, maxima and crossings passes every generator. -/
theorem Passes.gen {a b c : ℕ} {F : ℕ → ℕ → ℕ → (Σ n, BraidGroup n) → Σ n, BraidGroup n}
    (hF : Passes a b c F) (g : Generator Unit (NoCoupon Unit)) {p i j i' j' : ℕ} (hi : i ≤ i')
    (hj : j ≤ j') (hi' : i' + downs g.src + a ≤ p) (hj' : j' + ups g.src + b ≤ p) :
    Swaps p (p + downs g.tgt - downs g.src + c - a) (genOp g p i j)
      (F (p + downs g.tgt - downs g.src) (i' + downs g.tgt) (j' + ups g.tgt))
      (F p (i' + downs g.src) (j' + ups g.src)) (genOp g (p + c - a) i j) := by
  cases g with
  | crossing x y o =>
    simp only [Generator.src, Generator.tgt, downs_cons, ups_cons, downs_nil, ups_nil, add_zero]
      at hi' hj' ⊢
    rw [add_comm (downCount y.2), add_comm (upCount y.2), Nat.add_sub_cancel]
    exact hF.crossing x.2 y.2 o (Nat.add_le_add_right hi _) (Nat.add_le_add_right hj _) hi' hj'
  | cup x =>
    simpa [Generator.src, Generator.tgt, TangleEnd.flip, downCount_add_upCount,
      add_comm (upCount x.2), genOp] using
      hF.cup hi hj (by simpa [Generator.src] using hi') (by simpa [Generator.src] using hj')
  | cap x =>
    simpa [Generator.src, Generator.tgt, TangleEnd.flip, downCount_add_upCount,
      add_comm (upCount x.2), genOp] using hF.cap hi hj
      (by simpa [Generator.src, TangleEnd.flip, downCount_add_upCount] using hi')
      (by simpa [Generator.src, TangleEnd.flip, downCount_add_upCount, add_comm (upCount x.2)]
        using hj')
  | coupon box => exact box.elim

theorem balanced_gen (g : Generator Unit (NoCoupon Unit)) :
    ups g.src + downs g.tgt = ups g.tgt + downs g.src := by
  cases g with
  | coupon box => exact box.elim
  | _ => simp [Generator.src, Generator.tgt, TangleEnd.flip]; omega

theorem isOp_slice (y : Slice Unit (NoCoupon Unit)) (hy : ups y.src = downs y.src) :
    IsOp (downs y.src) (downs y.tgt) (evalSlice y) := by
  have e : evalSlice y = genOp y.gen (downs y.src) (downs y.left) (ups y.left) :=
    funext (evalSlice_eq y)
  have h := (passes_gen y.gen).isOp (p := downs y.src) (i := downs y.left) (j := ups y.left)
    (by simp [Slice.src]) (by rw [← hy]; simp [Slice.src])
  rw [show downs y.src + downs y.gen.tgt - downs y.gen.src = downs y.tgt by
    simp [Slice.src, Slice.tgt]; omega] at h
  rwa [e]

theorem isOp_eval {s t : List (TangleEnd Unit)} {w : List (Slice Unit (NoCoupon Unit))}
    (h : IsPath s w t) (hs : ups s = downs s) :
    IsOp (downs s) (downs t) (eval w) ∧ ups t = downs t := by
  induction w generalizing s with
  | nil => cases (show s = t from h); exact ⟨isOp_id, hs⟩
  | cons y w ih =>
    obtain ⟨rfl, h⟩ := h
    have hy : ups y.tgt = downs y.tgt := by
      have := balanced_gen y.gen
      simp only [Slice.src, Slice.tgt, ups_append, downs_append] at hs ⊢
      omega
    exact ⟨(ih h hy).1.comp (isOp_slice y hs), (ih h hy).2⟩

/-- A move, whiskered, keeps the traced braid up to equivalence. -/
theorem eval_move {w w' : List (Slice Unit (NoCoupon Unit))} (m : PlainMove w w')
    (l r : List (TangleEnd Unit)) {s t : List (TangleEnd Unit)}
    (h : IsPath s (w.map (Slice.whisker · l r)) t) (hs : ups s = downs s) (β : BraidGroup n)
    (hn : downs s ≤ n) :
    Equiv (downs t) (eval (w.map (Slice.whisker · l r)) ⟨n, β⟩)
      (eval (w'.map (Slice.whisker · l r)) ⟨n, β⟩) := by
  cases m with
  | turaev m =>
    cases m with
    | interchange g k m =>
      simp only [List.map_cons, List.map_nil, IsPath] at h
      obtain ⟨rfl, -, rfl⟩ := h
      simp only [List.map_cons, List.map_nil, eval, evalSlice_eq, Slice.whisker, Slice.src,
        Slice.tgt, downs_append, ups_append, downs_nil, zero_add, List.append_nil] at hs hn ⊢
      generalize hp : downs l + (downs g.src + (downs m + downs k.src + downs r)) = p at hs hn ⊢
      have := (passes_gen k).gen g (p := p) (i := downs l) (j := ups l)
        (i' := downs l + downs m) (j' := ups l + ups m) (Nat.le_add_right _ _)
        (Nat.le_add_right _ _) (by omega) (by omega) n β hn
      rw [show downs l + downs m + downs g.tgt = downs l + (downs g.tgt + downs m) by omega,
        show ups l + ups m + ups g.tgt = ups l + (ups g.tgt + ups m) by omega,
        show downs l + downs m + downs g.src = downs l + (downs g.src + downs m) by omega,
        show ups l + ups m + ups g.src = ups l + (ups g.src + ups m) by omega,
        show p + downs g.tgt - downs g.src + downs k.tgt - downs k.src =
          downs l + (downs g.tgt + downs m) + (downs k.tgt + downs r) by omega,
        show p + downs g.tgt - downs g.src =
          downs l + (downs g.tgt + downs m) + (downs k.src + downs r) by omega,
        show p + downs k.tgt - downs k.src =
          downs l + (downs g.src + (downs m + downs k.tgt + downs r)) by omega] at this
      rw [show downs l + (downs g.src + downs m) + (downs k.src + downs r) = p by omega]
      exact this
    | curl a o =>
      simp only [List.map_cons, List.map_nil, IsPath] at h
      obtain ⟨rfl, -, -, rfl⟩ := h
      simp [eval, evalSlice_eq, genOp, Slice.whisker, Slice.src, Slice.tgt, Generator.src,
        Generator.tgt, TangleEnd.flip] at hs hn ⊢
      have e := downCount_add_upCount a.2
      have := (curl_left a.2 o (p := downs l + (downCount a.2 + downs r)) (i := downs l)
        (j := ups l) (by omega) (by omega) hn β).trans
        (curl_right a.2 o (p := downs l + (downCount a.2 + downs r)) (i := downs l) (j := ups l)
          (by omega) (by omega) hn β).symm
      simp only [downCount_not, upCount_not] at this
      simp only [← e, add_assoc, add_comm, add_left_comm] at this ⊢
      exact this
    | crossingPair a b o =>
      simp only [List.map_cons, List.map_nil, IsPath] at h
      obtain ⟨rfl, -, rfl⟩ := h
      simp [eval, evalSlice_eq, genOp, Slice.whisker, Slice.src, Slice.tgt, Generator.src,
        Generator.tgt] at hs hn ⊢
      have := crossing_pair a.2 b.2 o (p := downs l + (downCount a.2 + (downCount b.2 + downs r)))
        (i := downs l) (j := ups l) (by omega) (by omega) hn β
      simp only [add_left_comm] at this ⊢
      exact this
    | triangle a b c =>
      simp only [List.map_cons, List.map_nil, IsPath] at h
      obtain ⟨rfl, -, -, rfl⟩ := h
      simp [eval, evalSlice_eq, genOp, Slice.whisker, Slice.src, Slice.tgt, Generator.src,
        Generator.tgt] at hs hn ⊢
      have := triangle a.2 b.2 c.2
        (p := downs l + (downCount a.2 + (downCount b.2 + (downCount c.2 + downs r))))
        (i := downs l) (j := ups l) (by omega) (by omega) hn β
      simp only [add_comm, add_left_comm] at this ⊢
      exact this
    | zigzagLeft a =>
      simp only [List.map_cons, List.map_nil, IsPath] at h
      obtain ⟨rfl, -, rfl⟩ := h
      simp [eval, evalSlice_eq, genOp, Slice.whisker, Slice.src, Slice.tgt, Generator.src,
        Generator.tgt, TangleEnd.flip] at hs hn ⊢
      have e := downCount_add_upCount a.2
      have := zigzag_left a.2 (p := downs l + (downCount a.2 + downs r)) (i := downs l)
        (j := ups l) (by omega) (by omega) hn β
      simp only [← e, add_assoc, add_comm, add_left_comm] at this ⊢
      exact this
    | zigzagRight a =>
      simp only [List.map_cons, List.map_nil, IsPath] at h
      obtain ⟨rfl, -, rfl⟩ := h
      simp [eval, evalSlice_eq, genOp, Slice.whisker, Slice.src, Slice.tgt, Generator.src,
        Generator.tgt, TangleEnd.flip] at hs hn ⊢
      have e := downCount_add_upCount a.2
      have := zigzag_right a.2 (p := downs l + (downCount a.2 + downs r)) (i := downs l)
        (j := ups l) (by omega) (by omega) hn β
      simp only [← e, add_assoc, add_comm, add_left_comm] at this ⊢
      exact this
    | slideCup x a o =>
      simp only [List.map_cons, List.map_nil, IsPath] at h
      obtain ⟨rfl, -, -, rfl⟩ := h
      simp [eval, evalSlice_eq, genOp, Slice.whisker, Slice.src, Slice.tgt, Generator.src,
        Generator.tgt, TangleEnd.flip] at hs hn ⊢
      have e := downCount_add_upCount a.2
      have := slide_cup x.2 a.2 o (p := downs l + (downCount x.2 + downs r)) (i := downs l)
        (j := ups l) (by omega) (by omega) hn β
      simp only [← e, add_assoc, add_comm, add_left_comm] at this ⊢
      exact this
    | slideCap x a o =>
      simp only [List.map_cons, List.map_nil, IsPath] at h
      obtain ⟨rfl, -, -, rfl⟩ := h
      simp [eval, evalSlice_eq, genOp, Slice.whisker, Slice.src, Slice.tgt, Generator.src,
        Generator.tgt, TangleEnd.flip] at hs hn ⊢
      have e := downCount_add_upCount a.2
      have := slide_cap x.2 a.2 o
        (p := downs l + (downCount x.2 + (downCount a.2 + (upCount a.2 + downs r))))
        (i := downs l) (j := ups l) (by omega) (by omega) hn β
      rw [show downs l + (downCount x.2 + (downCount a.2 + (upCount a.2 + downs r))) - 1 =
        downs l + (downCount x.2 + downs r) by omega] at this
      simp only [add_assoc, add_comm, add_left_comm] at this ⊢
      exact this
  | uncurl a o =>
    simp only [List.map_cons, List.map_nil, IsPath] at h
    obtain ⟨rfl, -, -, rfl⟩ := h
    simp [eval, evalSlice_eq, genOp, Slice.whisker, Slice.src, Slice.tgt, Generator.src,
      Generator.tgt, TangleEnd.flip] at hs hn ⊢
    have e := downCount_add_upCount a.2
    have := curl_left a.2 o (p := downs l + (downCount a.2 + downs r)) (i := downs l)
      (j := ups l) (by omega) (by omega) hn β
    simp only [← e, add_assoc, add_comm, add_left_comm] at this ⊢
    exact this

theorem equiv_value_of_step {d d' : SlicedTangle Unit (NoCoupon Unit) [] []}
    (h : SlicedTangle.Step PlainMove d d') : Equiv 0 (value d.slices) (value d'.slices) := by
  obtain ⟨before, after, w, w', l, r, m, hd, hd'⟩ := h
  have h₁ := d.isPath
  have h₂ := d'.isPath
  rw [hd] at h₁ ⊢
  rw [hd'] at h₂ ⊢
  obtain ⟨s, hs, hr⟩ := isPath_append_iff.1 h₁
  obtain ⟨t, hw, ha⟩ := isPath_append_iff.1 hr
  obtain ⟨s', hs', hr'⟩ := isPath_append_iff.1 h₂
  obtain ⟨t', hw', ha'⟩ := isPath_append_iff.1 hr'
  obtain rfl := hs.tgt_unique hs'
  have ht : t = t' := by
    cases after with
    | nil => exact (show t = [] from ha).trans (show t' = [] from ha').symm
    | cons y v => exact ha.1.symm.trans ha'.1
  subst ht
  have hb := isOp_eval hs rfl
  have hwo := isOp_eval hw hb.2
  have hn : downs s ≤ (eval before ⟨0, 1⟩).1 := hb.1.le (Nat.zero_le _)
  simpa only [value, eval_append, downs_nil, Sigma.eta] using
    (isOp_eval ha hwo.2).1.congr (eval_move m l r hw hb.2 (eval before ⟨0, 1⟩).2 hn)

/-- Isotopic closed sliced diagrams have Markov equivalent braids. -/
theorem value_markov {w w' : List (Slice Unit (NoCoupon Unit))}
    (h : PlainIsotopic [] [] w w') :
    Relation.EqvGen BraidGroup.MarkovMove (value w) (value w') := by
  obtain ⟨p, p', e⟩ := h
  suffices ∀ d d' : SlicedTangle Unit (NoCoupon Unit) [] [],
      LocallyEquivalent PlainMove d d' → Equiv 0 (value d.slices) (value d'.slices) from
    (this _ _ e).markov
  intro d d' e
  induction e with
  | rel x y h => exact equiv_value_of_step h
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

end Canon.TracedBraid
