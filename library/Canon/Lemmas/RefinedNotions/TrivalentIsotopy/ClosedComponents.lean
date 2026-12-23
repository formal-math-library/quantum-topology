/-
The number of closed components of a picture of a trivalent tangle does not change under isotopies.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.LoopColours
import Canon.Published3.Tangle.CouponIsotopy
import Mathlib.Data.Stream.Init

/-!
# The number of closed components

The strands of a picture get one of two values, and the edges that have ends get the first one. So a
picture with `n` closed components has `2 ^ n` such valuations. They are counted row by row, and no
move changes their number.

## Main definition and results

* `RefinedNotions.TrivalentIsotopy.Transfer`: the operators that count the valuations.
* `RefinedNotions.TrivalentIsotopy.Transfer.word_eq_of_isotopyMove`: the two sides of a move have the
  same operator.
* `RefinedNotions.TrivalentIsotopy.length_read_eq`: isotopic pictures have as many closed components.
-/

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

namespace RefinedNotions.TrivalentIsotopy

/-- The operators on the functions of the values on a row of strands, with infinitely many further
strands on the right. -/
abbrev Transfer : Type := AddMonoid.End (Stream' Bool → ℕ)

namespace Transfer

/-! ### The operator of a word -/

/-- An operator on all strands but the first one. -/
def under (φ : Transfer) : Transfer where
  toFun f r := φ (fun s => f (.cons r.head s)) r.tail
  map_zero' := funext fun r => congrFun (map_zero φ) r.tail
  map_add' _ _ := funext fun r => congrFun (map_add φ _ _) r.tail

/-- The operator of an elementary tangle sums over the values on the row below it that fit those on
the row above it: the two ends of a strand have the same value, and the edges at a vertex have the
value `false`. -/
def piece : ElementaryTangle Label Vertex → Transfer
  | .inl _ =>
    { toFun f r := if r.head || r.tail.head then 0 else f (.cons false r.tail.tail)
      map_zero' := funext fun _ => ite_self _
      map_add' _ _ := funext fun r => by dsimp only [Pi.add_apply]; split_ifs <;> rfl }
  | .inr (.inl _) =>
    { toFun f r := f (.cons false (.cons false r)) + f (.cons true (.cons true r))
      map_zero' := rfl
      map_add' _ _ := funext fun _ => add_add_add_comm _ _ _ _ }
  | .inr (.inr (.inl _)) =>
    { toFun f r := if r.head = r.tail.head then f r.tail.tail else 0
      map_zero' := funext fun _ => ite_self _
      map_add' _ _ := funext fun r => by dsimp only [Pi.add_apply]; split_ifs <;> rfl }
  | .inr (.inr (.inr _)) =>
    { toFun f r := f (.cons r.tail.head (.cons r.head r.tail.tail))
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- The operator of a word of simple tangles. -/
def word : List (SimpleTangle Label Vertex) → Transfer
  | [] => 1
  | l :: w => word w * under^[l.1.length] (piece l.2.1)

theorem under_iterate_one (n : ℕ) : under^[n] 1 = 1 :=
  Function.iterate_fixed
    (AddMonoidHom.ext fun f => funext fun r => congrArg f (Stream'.eta r)) n

theorem under_iterate_mul (n : ℕ) (φ ψ : Transfer) :
    under^[n] (φ * ψ) = under^[n] φ * under^[n] ψ := by
  induction n generalizing φ ψ with
  | zero => rfl
  | succ n ih => exact ih (under φ) (under ψ)

theorem under_iterate_apply (φ : Transfer) (u : List Bool) (f : Stream' Bool → ℕ)
    (r : Stream' Bool) : (under^[u.length] φ) f (u ++ₛ r) = φ (fun r => f (u ++ₛ r)) r := by
  induction u generalizing φ f with
  | nil => rfl
  | cons a u ih =>
    rw [List.length_cons, Function.iterate_succ_apply']
    exact ih φ fun r => f (.cons a r)

theorem word_append (w w' : List (SimpleTangle Label Vertex)) :
    word (w ++ w') = word w' * word w := by
  induction w with
  | nil => exact (mul_one (word w')).symm
  | cons l w ih => rw [List.cons_append, word, ih, word, mul_assoc]

theorem word_whisker (p q : List (TangleEnd Label)) (w : List (SimpleTangle Label Vertex)) :
    word (w.map (Layer.whisker p q)) = under^[p.length] (word w) := by
  induction w with
  | nil => exact (under_iterate_one _).symm
  | cons l w ih =>
    rw [List.map_cons, word, ih, word, under_iterate_mul, ← Function.iterate_add_apply]
    simp [Layer.whisker]

/-! ### The moves -/

/-- An elementary tangle may be met before or after what happens on its right. -/
theorem piece_comm (g : ElementaryTangle Label Vertex) (φ : Transfer) :
    under^[(Piece.cod TangleEnd.flip Vertex.top g).length] φ * piece g =
      piece g * under^[(Piece.dom TangleEnd.flip Vertex.bot g).length] φ := by
  refine AddMonoidHom.ext fun f => funext fun r => ?_
  match g with
  | .inl v =>
    show φ (fun s => piece (.inl v) f (.cons r.head (.cons r.tail.head s))) r.tail.tail =
      if r.head || r.tail.head then 0 else φ (fun s => f (.cons false s)) r.tail.tail
    by_cases h : r.head || r.tail.head
    · rw [if_pos h]
      exact (congrFun (congrArg φ (funext fun s => if_pos h)) _).trans (congrFun (map_zero φ) _)
    · rw [if_neg h]
      exact congrFun (congrArg φ (funext fun s => if_neg h)) _
  | .inr (.inl _) => exact congrFun (map_add φ _ _) r
  | .inr (.inr (.inl a)) =>
    show φ (fun s => piece (.inr (.inr (.inl a))) f (.cons r.head (.cons r.tail.head s)))
      r.tail.tail = if r.head = r.tail.head then φ f r.tail.tail else 0
    by_cases h : r.head = r.tail.head
    · rw [if_pos h]
      exact congrFun (congrArg φ (funext fun s => if_pos h)) _
    · rw [if_neg h]
      exact (congrFun (congrArg φ (funext fun s => if_neg h)) _).trans (congrFun (map_zero φ) _)
  | .inr (.inr (.inr _)) => rfl

/-- **The two sides of a move have the same operator.** -/
theorem word_eq_of_isotopyMove {M M' : List (SimpleTangle Label Vertex)}
    (h : IsotopyMove Vertex.bot Vertex.top M M') : word M = word M' := by
  obtain (⟨h | h | h | h | h | h | h | h, -⟩ | h) | h | h := h
  · obtain ⟨g, h, m, rfl, rfl⟩ := h
    simp only [word, one_mul, List.length_append, Function.iterate_add_apply, List.length_nil,
      Function.iterate_zero, id_eq]
    exact piece_comm g _
  all_goals refine AddMonoidHom.ext fun f => funext fun r => ?_
  · obtain ⟨x, rfl, rfl⟩ := h
    show (if r.head = false then f (.cons false r.tail) else 0) +
      (if r.head = true then f (.cons true r.tail) else 0) = f r
    conv_rhs => rw [← Stream'.eta r]
    cases r.head <;> simp
  · obtain ⟨x, rfl, rfl⟩ := h
    show (if false = r.head then f (.cons false r.tail) else 0) +
      (if true = r.head then f (.cons true r.tail) else 0) = f r
    conv_rhs => rw [← Stream'.eta r]
    cases r.head <;> simp
  · obtain ⟨z, x, o, rfl, rfl⟩ := h
    rfl
  · obtain ⟨z, x, o, rfl, rfl⟩ := h
    rfl
  · obtain ⟨x, y, o, rfl, rfl⟩ := h
    exact congrArg f ((congrArg (Stream'.cons r.head) (Stream'.eta r.tail)).trans (Stream'.eta r))
  · obtain ⟨x, y, z, o, rfl, rfl⟩ := h
    rfl
  · obtain ⟨z, v, o, rfl, rfl⟩ := h
    rfl
  · obtain ⟨a, o, rfl, rfl⟩ := h
    show (if r.head = false then f (.cons false r.tail) else 0) +
      (if r.head = true then f (.cons true r.tail) else 0) =
      (if false = r.head then f (.cons false r.tail) else 0) +
      (if true = r.head then f (.cons true r.tail) else 0)
    simp only [eq_comm]
  · obtain ⟨z, v, o, rfl, rfl⟩ := h
    rfl
  · obtain ⟨v, rfl, rfl⟩ := h
    obtain ⟨a, s, rfl⟩ : ∃ a s, r = .cons a s := ⟨_, _, (Stream'.eta r).symm⟩
    cases a <;> rfl

theorem word_eq_of_isotopic {s t : List (TangleEnd Label)} {w w' : Picture s t}
    (h : w.Isotopic w') : word w.1 = word w'.1 := by
  induction h with
  | rel w w' h =>
    obtain ⟨B, C, M, M', p, q, h, e, e'⟩ := h
    simp only [e, e', word_append, word_whisker, word_eq_of_isotopyMove h]
  | refl _ => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-! ### The number of valuations -/

/-- The values as colours of strands: `edge` and another one. -/
def hue (b : Bool) : TangleEnd Label :=
  (if b then .loop 0 else .edge, true)

theorem exists_hue (u : List Bool) (ε : End) : ∃ b, (hue b).1 = colourAt (u.map hue) ε := by
  obtain i | ⟨n, l⟩ | m := ε
  · change ∃ b, (hue b).1 = ((u.map hue)[i]?.map Prod.fst).getD .edge
    rw [List.getElem?_map]
    cases u[i]?
    exacts [⟨false, rfl⟩, ⟨_, rfl⟩]
  · exact ⟨false, rfl⟩
  · exact ⟨false, rfl⟩

open Classical in
/-- The operator of a picture counts its valuations with the values `u` on the highest row: the
edges that are read off have the same value at both ends, and a closed component has any value. -/
theorem word_apply {t : List (TangleEnd Label)} {w : List (SimpleTangle Label Vertex)}
    (hw : IsPath TangleEnd.flip Vertex.bot Vertex.top [] w t) {u : List Bool}
    (hu : u.length = t.length) (r : Stream' Bool) :
    word w (fun _ => 1) (u ++ₛ r) =
      if Respects (colourAt (u.map hue)) (read [] w).1 then 2 ^ (read [] w).2.length else 0 := by
  induction w using List.reverseRecOn generalizing t u r with
  | nil => exact (if_pos fun s hs => absurd hs (by simp [read, readRow])).symm
  | append_singleton w l ih =>
    obtain ⟨hw', rfl⟩ := isPath_concat_iff.1 hw
    have hs := hasSides_read hw'
    obtain ⟨A, g, B⟩ := l
    obtain ⟨a, u, rfl, ha⟩ : ∃ a u', u = a ++ u' ∧ a.length = A.length :=
      ⟨_, _, (List.take_append_drop A.length u).symm, by simp [hu, Layer.cod]⟩
    have ih {d : List Bool}
        (hd : a.length + d.length = (Layer.dom TangleEnd.flip Vertex.bot (A, g, B)).length) :
        word w (fun _ => 1) (a ++ₛ (d ++ₛ r)) =
          if Respects (colourAt (a.map hue ++ d.map hue)) (read [] w).1 then
            2 ^ (read [] w).2.length else 0 := by
      rw [← Stream'.append_append_stream, ih hw' (by rw [List.length_append, hd]), List.map_append]
    have hW : word (w ++ [(A, g, B)]) (fun _ => 1) (a ++ u ++ₛ r) =
        piece g (fun r => word w (fun _ => 1) (a ++ₛ r)) (u ++ₛ r) := by
      rw [word_append, ← under_iterate_apply, ha, Stream'.append_append_stream]
      rfl
    have hlen := List.length_map (as := a) hue
    rw [hW, read_concat]
    clear hW hw hw'
    obtain v | x | x | ⟨x, y, o⟩ := g <;>
      simp only [Layer.dom, Layer.cod, Piece.dom, Piece.cod, List.append_assoc, List.cons_append,
        List.nil_append, readLayer, Nat.zero_add, Vertex.bot, Vertex.top, List.length_append,
        List.length_cons, ← ha, Nat.add_left_cancel_iff, List.map_append] at hu ih hs ⊢
    · obtain _ | ⟨i, _ | ⟨j, b⟩⟩ := u
      · cases hu
      · cases hu
      have h := respects_vertex (D := (read [] w).1) (A := a.map hue) (x := hue i) (y := hue j)
        (B := b.map hue) (v := v) true
      rw [hlen] at h
      rw [List.map_cons, List.map_cons, h]
      have ih := ih (d := false :: b) (by simpa using hu)
      cases i <;> cases j
      · exact ih.trans (by simp [hue])
      all_goals simp [hue]; rfl
    · have h₀ := ih (d := false :: false :: u) (by simpa using hu)
      have h₁ := ih (d := true :: true :: u) (by simpa using hu)
      have hcap := hs.respects_cap
      rw [← ha] at hcap
      refine (congrArg₂ (· + ·) h₀ h₁).trans ?_
      obtain ⟨⟨m, hm⟩, h⟩ | ⟨hm, ε, h⟩ := hcap
      · have h (v : Bool) := h (a.map hue) (u.map hue) (hue v).1 true true hlen
        refine (congrArg₂ (· + ·) (if_congr (h false) rfl rfl) (if_congr (h true) rfl rfl)).trans ?_
        rw [hm]
        change _ = if Respects _ (contract _ _ _) then 2 ^ (1 + _) else 0
        split_ifs
        · ring
        · rfl
      · have h (v : Bool) := h (a.map hue) (u.map hue) (hue v).1 true true hlen
        obtain ⟨b, hb⟩ := exists_hue (a ++ u) ε
        rw [List.map_append] at hb
        refine (congrArg₂ (· + ·) (if_congr (h false) rfl rfl) (if_congr (h true) rfl rfl)).trans ?_
        rw [hm, ← hb]
        change _ = if Respects _ (contract _ _ _) then 2 ^ (0 + _) else 0
        cases b <;> simp [hue]
    · obtain _ | ⟨i, _ | ⟨j, b⟩⟩ := u
      · cases hu
      · cases hu
      have h := respects_cup (D := (read [] w).1) (A := a.map hue) (x := hue i) (y := hue j)
        (B := b.map hue) (up := x.2)
      rw [hlen] at h
      rw [List.map_cons, List.map_cons, h]
      have ih := ih (d := b) (by simpa using hu)
      cases i <;> cases j
      · exact ih.trans (by simp [hue])
      · simp [hue]; rfl
      · simp [hue]; rfl
      · exact ih.trans (by simp [hue])
    · obtain _ | ⟨i, _ | ⟨j, b⟩⟩ := u
      · cases hu
      · cases hu
      have h := respects_cross (D := (read [] w).1) (A := a.map hue) (x := hue j) (y := hue i)
        (B := b.map hue) (o := o) (n := (read [] w).1.chords.length)
      rw [hlen] at h
      rw [respects_setChords, List.map_cons, List.map_cons, h]
      exact ih (d := j :: i :: b) (by simpa using hu)

/-- Other names do not change the operator. -/
theorem word_map_layer (ρ : Renaming) (w : List (SimpleTangle Label Vertex)) :
    word (w.map ρ.layer) = word w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨A, g, B⟩ := l
    have hg : piece (ρ.piece g) = piece g := by
      obtain _ | _ | _ | _ := g <;> rfl
    rw [List.map_cons, word, word, ih]
    simp only [Renaming.layer, List.length_map, hg]

/-- The operator of a picture determines the number of its closed components. -/
theorem length_read_eq {s t : List (TangleEnd Label)} {w w' : List (SimpleTangle Label Vertex)}
    (hw : IsPath TangleEnd.flip Vertex.bot Vertex.top [] w s)
    (hw' : IsPath TangleEnd.flip Vertex.bot Vertex.top [] w' t) (h : word w = word w') :
    (read [] w).2.length = (read [] w').2.length := by
  have key {t : List (TangleEnd Label)} {w : List (SimpleTangle Label Vertex)}
      (hw : IsPath TangleEnd.flip Vertex.bot Vertex.top [] w t) :
      word w (fun _ => 1) (.const false) = 2 ^ (read [] w).2.length := by
    have h (ε : End) : colourAt ((List.replicate t.length false).map hue) ε = .edge := by
      obtain i | ⟨n, l⟩ | m := ε
      · simp only [colourAt, List.map_replicate, List.getElem?_replicate]
        split_ifs <;> rfl
      · rfl
      · rfl
    have hr (n : ℕ) : List.replicate n false ++ₛ .const false = .const false := by
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg (Stream'.cons false) ih).trans (Stream'.const_eq false).symm
    rw [← hr t.length, word_apply hw List.length_replicate]
    exact if_pos fun s _ => (h _).trans (h _).symm
  exact Nat.pow_right_injective le_rfl ((key hw).symm.trans (h ▸ key hw'))

end Transfer

/-- **Isotopic pictures have as many closed components.** -/
theorem length_read_eq {t : List (TangleEnd Label)} {w w' : Picture [] t} (h : w.Isotopic w') :
    (read [] w.1).2.length = (read [] w'.1).2.length :=
  Transfer.length_read_eq w.2 w'.2 (Transfer.word_eq_of_isotopic h)

end RefinedNotions.TrivalentIsotopy
