import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Loose
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turnable
import Mathlib.Data.List.Rotate

/-!
# Vertices filled with sliced diagrams

A vertex is a cyclically ordered list of slots, filled with a sliced diagram from the empty line to
their ends. Its first slot can be turned round to the end, a vertex can be put into a gap of
another one, and two neighbouring slots with opposite ends can be closed by a maximum. These
operations commute up to isotopy, and turning once all round changes nothing.
-/

namespace Canon.CodeValue

open SlicedTangle

/-- An end of a tangle diagram coloured by `κ`, by default uncoloured. -/
abbrev End (κ : Type := Unit) : Type := TangleEnd κ

/-- A word of slices coloured by `κ`, by default uncoloured. -/
abbrev Word (κ : Type := Unit) : Type := List (Slice κ (NoCoupon κ))

/-- A list of slots with a diagram from the empty line to their ends. -/
structure Vertex {κ X : Type} (e : X → End κ) where
  /-- The slots, from left to right. -/
  slots : List X
  /-- The slices of the diagram. -/
  word : Word κ
  isPath : IsPath [] word (slots.map e)

variable {κ X : Type} {e : X → End κ}

/-- Vertices with the same slots and isotopic diagrams. -/
def Vertex.Iso (u v : Vertex e) : Prop :=
  u.slots = v.slots ∧ PlainIsotopic [] (u.slots.map e) u.word v.word

theorem Vertex.Iso.refl (v : Vertex e) : v.Iso v := ⟨rfl, .refl v.isPath⟩

@[symm]
theorem Vertex.Iso.symm {u v : Vertex e} (h : u.Iso v) : v.Iso u :=
  ⟨h.1.symm, h.2.symm.cast rfl (congrArg (List.map e) h.1)⟩

@[trans]
theorem Vertex.Iso.trans {u v w : Vertex e} (h : u.Iso v) (h' : v.Iso w) : u.Iso w :=
  ⟨h.1.trans h'.1, h.2.trans (h'.2.cast rfl (congrArg (List.map e) h.1.symm))⟩

theorem Vertex.Iso.of_eq {u v : Vertex e} (hs : u.slots = v.slots) (hw : u.word = v.word) :
    u.Iso v :=
  ⟨hs, hw ▸ .refl u.isPath⟩

theorem isPath_turnWord {A B : List (End κ)} {w : Word κ} (h : IsPath [] w (A ++ B)) :
    IsPath [] (cupsWord (dualEnds A) ++ (w.map (Slice.whisker · (dualEnds A) A) ++
      (capsWord (dualEnds A)).map (Slice.whisker · [] (B ++ A)))) (B ++ A) :=
  IsPath.append (t := dualEnds A ++ A) (by simpa using isPath_cupsWord (dualEnds A))
    (IsPath.append (t := dualEnds A ++ (A ++ (B ++ A)))
      (by simpa using h.whisker (dualEnds A) A)
      (by simpa using (isPath_capsWord_dual (Coupon := NoCoupon κ) A).whisker [] (B ++ A)))

namespace Vertex

/-- The vertex with the slots `A` brought round to the end. -/
def turn (v : Vertex e) (A B : List X) (h : v.slots = A ++ B) : Vertex e where
  slots := B ++ A
  word := cupsWord (dualEnds (A.map e)) ++
    (v.word.map (Slice.whisker · (dualEnds (A.map e)) (A.map e)) ++
      (capsWord (dualEnds (A.map e))).map (Slice.whisker · [] (B.map e ++ A.map e)))
  isPath := by
    simpa using isPath_turnWord (A := A.map e) (B := B.map e) (by simpa [h] using v.isPath)

/-- The vertex `v` put into the gap of `u` between `A` and `B`. -/
def insert (u v : Vertex e) (A B : List X) (h : u.slots = A ++ B) : Vertex e where
  slots := A ++ (v.slots ++ B)
  word := u.word ++ v.word.map (Slice.whisker · (A.map e) (B.map e))
  isPath := IsPath.append (t := A.map e ++ B.map e) (by simpa [h] using u.isPath)
    (by simpa using v.isPath.whisker (A.map e) (B.map e))

/-- The neighbouring slots `x` and `y`, with opposite ends, closed by a maximum. -/
def close (v : Vertex e) (A : List X) (x y : X) (B : List X) (h : v.slots = A ++ x :: y :: B)
    (hxy : e y = (e x).flip) : Vertex e where
  slots := A ++ B
  word := v.word ++ [⟨A.map e, .cap (e x), B.map e⟩]
  isPath := IsPath.append (t := (A ++ x :: y :: B).map e) (h ▸ v.isPath)
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hxy])

theorem Iso.turn {u v : Vertex e} (i : u.Iso v) {A B : List X} (h : u.slots = A ++ B)
    (h' : v.slots = A ++ B) : (u.turn A B h).Iso (v.turn A B h') := by
  refine ⟨rfl, ?_⟩
  have p₁ : IsPath (Coupon := NoCoupon κ) [] (cupsWord (dualEnds (A.map e)))
      (dualEnds (A.map e) ++ A.map e) := by simpa using isPath_cupsWord (dualEnds (A.map e))
  have p₂ : IsPath (Coupon := NoCoupon κ) (dualEnds (A.map e) ++ (A.map e ++ (B.map e ++ A.map e)))
      ((capsWord (dualEnds (A.map e))).map (Slice.whisker · [] (B.map e ++ A.map e)))
      (B.map e ++ A.map e) := by
    simpa using (isPath_capsWord_dual (Coupon := NoCoupon κ) (A.map e)).whisker []
      (B.map e ++ A.map e)
  have := (PlainIsotopic.refl p₁).append
    (((i.2.whisker (dualEnds (A.map e)) (A.map e)).cast (by simp)
      (t' := dualEnds (A.map e) ++ (A.map e ++ (B.map e ++ A.map e))) (by simp [h])).append
      (PlainIsotopic.refl p₂))
  simpa [Vertex.turn] using this

theorem Iso.insert {u u' v v' : Vertex e} (i : u.Iso u') (j : v.Iso v') {A B : List X}
    (h : u.slots = A ++ B) (h' : u'.slots = A ++ B) :
    (u.insert v A B h).Iso (u'.insert v' A B h') := by
  refine ⟨by simp [Vertex.insert, j.1], ?_⟩
  have := (i.2.cast rfl (t' := A.map e ++ B.map e) (by simp [h])).append
    ((j.2.whisker (A.map e) (B.map e)).cast (s' := A.map e ++ B.map e) (by simp) rfl)
  simpa [Vertex.insert] using this

theorem Iso.close {u v : Vertex e} (i : u.Iso v) {A B : List X} {x y : X}
    (h : u.slots = A ++ x :: y :: B) (h' : v.slots = A ++ x :: y :: B) (hxy : e y = (e x).flip) :
    (u.close A x y B h hxy).Iso (v.close A x y B h' hxy) := by
  refine ⟨rfl, ?_⟩
  have p : IsPath (Coupon := NoCoupon κ) (u.slots.map e)
      [⟨A.map e, .cap (e x), B.map e⟩] ((A ++ B).map e) := by
    simp [h, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hxy]
  simpa [Vertex.close] using i.2.append (PlainIsotopic.refl p)

theorem turn_all (v : Vertex e) (h : v.slots = v.slots ++ []) :
    (v.turn v.slots [] h).Iso v := by
  refine ⟨rfl, ?_⟩
  have := (wordIsotopic_rightTurn_rightTurn v.isPath).plain
  simpa [Vertex.turn, rightTurn, cupsWord, capsWord, Function.comp_def, Slice.whisker] using this

theorem turn_nil (v : Vertex e) (h : v.slots = [] ++ v.slots) :
    (v.turn [] v.slots h).Iso v :=
  Iso.of_eq (by simp [turn]) (by simp [turn, cupsWord, capsWord])

theorem turn_turn (v : Vertex e) (A₁ A₂ B : List X) (h : v.slots = A₁ ++ (A₂ ++ B))
    (h' : (v.turn A₁ (A₂ ++ B) h).slots = A₂ ++ (B ++ A₁)) :
    ((v.turn A₁ (A₂ ++ B) h).turn A₂ (B ++ A₁) h').Iso
      (v.turn (A₁ ++ A₂) B (by simp [h])) :=
  Iso.of_eq (by simp [turn])
    (by simp [turn, cupsWord_append, capsWord_append, Function.comp_def, Slice.whisker])

/-- Turning the first slot round passes by a vertex put in after it. -/
theorem turn_insert (u v : Vertex e) (a : X) (A B : List X) (h : u.slots = a :: A ++ B)
    (h₁ : (u.insert v (a :: A) B h).slots = [a] ++ (A ++ (v.slots ++ B)))
    (h₂ : (u.turn [a] (A ++ B) (by simpa using h)).slots = A ++ (B ++ [a])) :
    ((u.insert v (a :: A) B h).turn [a] (A ++ (v.slots ++ B)) h₁).Iso
      ((u.turn [a] (A ++ B) (by simpa using h)).insert v A (B ++ [a]) h₂) := by
  refine ⟨by simp [turn, insert], ?_⟩
  have hcap : IsPath (Coupon := NoCoupon κ) [(e a).flip, e a]
      [⟨[], .cap (e a).flip, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have c := ((wordIsotopic_comm hcap v.isPath (A.map e)).whisker [] (B.map e ++ [e a])).plain
  have p₁ : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup (e a).flip, []⟩]
      [(e a).flip, e a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have p₂ : IsPath [(e a).flip, e a] (u.word.map (Slice.whisker · [(e a).flip] [e a]))
      ((e a).flip :: e a :: (A.map e ++ (B.map e ++ [e a]))) := by
    simpa [h] using u.isPath.whisker [(e a).flip] [e a]
  have := (PlainIsotopic.refl (p₁.append p₂)).append
    (c.symm.cast (s' := (e a).flip :: e a :: (A.map e ++ (B.map e ++ [e a])))
      (t' := (A ++ (v.slots ++ B) ++ [a]).map e) (by simp) (by simp))
  simpa [turn, insert, dualEnds, cupsWord, capsWord, Function.comp_def, Slice.whisker] using this

/-- A vertex put into the gap before all slots may as well hold the other one after all of its
own. -/
theorem insert_front (u v : Vertex e) (h : u.slots = [] ++ u.slots)
    (h' : v.slots = v.slots ++ []) :
    (u.insert v [] u.slots h).Iso (v.insert u v.slots [] h') := by
  refine ⟨by simp [insert], ?_⟩
  simpa [insert] using (wordIsotopic_comm v.isPath u.isPath []).plain.symm

/-- Turning the first slot round commutes with closing a later pair. -/
theorem turn_close (v : Vertex e) (a : X) (A : List X) (x y : X) (B : List X)
    (h : v.slots = a :: A ++ x :: y :: B) (hxy : e y = (e x).flip)
    (h₁ : (v.close (a :: A) x y B h hxy).slots = [a] ++ (A ++ B))
    (h₂ : (v.turn [a] (A ++ x :: y :: B) (by simpa using h)).slots = A ++ x :: y :: (B ++ [a])) :
    ((v.close (a :: A) x y B h hxy).turn [a] (A ++ B) h₁).Iso
      ((v.turn [a] (A ++ x :: y :: B) (by simpa using h)).close A x y (B ++ [a]) h₂ hxy) := by
  refine ⟨by simp [turn, close], ?_⟩
  have hcap : ∀ b : End κ, IsPath (Coupon := NoCoupon κ) [b, b.flip] [⟨[], .cap b, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have c := ((wordIsotopic_comm (hcap (e a).flip) (hcap (e x)) (A.map e)).whisker []
    (B.map e ++ [e a])).plain
  have p₁ : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup (e a).flip, []⟩]
      [(e a).flip, e a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have p₂ : IsPath [(e a).flip, e a] (v.word.map (Slice.whisker · [(e a).flip] [e a]))
      ((e a).flip :: e a :: (A.map e ++ e x :: e y :: (B.map e ++ [e a]))) := by
    simpa [h] using v.isPath.whisker [(e a).flip] [e a]
  have := (PlainIsotopic.refl (p₁.append p₂)).append
    (c.symm.cast (s' := (e a).flip :: e a :: (A.map e ++ e x :: e y :: (B.map e ++ [e a])))
      (t' := (A ++ B ++ [a]).map e) (by simp [hxy]) (by simp))
  simpa [turn, close, hxy, dualEnds, cupsWord, capsWord, Function.comp_def, Slice.whisker] using this

/-- A vertex next to a slot that is closed may be passed to the other side, turned once. -/
theorem close_insert_turn (u v : Vertex e) (A B : List X) (x y : X) (C : List X)
    (hu : u.slots = A ++ x :: B) (hv : v.slots = y :: C) (hxy : e y = (e x).flip)
    (hu₁ : u.slots = (A ++ [x]) ++ B)
    (h₁ : (u.insert v (A ++ [x]) B hu₁).slots = A ++ x :: y :: (C ++ B))
    (h₂ : (u.insert (v.turn [y] C hv) A (x :: B) hu).slots = (A ++ C) ++ y :: x :: B)
    (hyx : e x = (e y).flip) :
    ((u.insert v (A ++ [x]) B hu₁).close A x y (C ++ B) h₁ hxy).Iso
      ((u.insert (v.turn [y] C hv) A (x :: B) hu).close (A ++ C) y x B h₂ hyx) := by
  refine ⟨by simp [insert, close], ?_⟩
  have hzig : PlainIsotopic (κ := κ) (A.map e ++ e x :: B.map e) (A.map e ++ e x :: B.map e)
      [⟨A.map e, .cup (e x), e x :: B.map e⟩, ⟨A.map e ++ [e x], .cap (e y), B.map e⟩] [] := by
    simpa [hxy] using (wordIsotopic_cup_cap_right (Coupon := NoCoupon κ) (e x) (A.map e)
      (B.map e)).plain
  have hcap : ∀ b : End κ, IsPath (Coupon := NoCoupon κ) [b, b.flip] [⟨[], .cap b, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  -- the two maxima change places, and the right one passes the inserted diagram
  have c₁ := ((wordIsotopic_comm (hcap (e x)) (hcap (e y)) (C.map e)).whisker (A.map e)
    (B.map e)).plain
  have c₂ := (((wordIsotopic_comm v.isPath (hcap (e y)) []).whisker (A.map e ++ [e x])
    (B.map e))).plain
  have p₀ : IsPath [] u.word (A.map e ++ e x :: B.map e) := by simpa [hu] using u.isPath
  have q₁ : IsPath (Coupon := NoCoupon κ) (A.map e ++ e x :: B.map e)
      [⟨A.map e, .cup (e x), e x :: B.map e⟩] (A.map e ++ e x :: e y :: e x :: B.map e) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hxy]
  have q₂ : IsPath (A.map e ++ e x :: e y :: e x :: B.map e)
      (v.word.map (Slice.whisker · (A.map e ++ [e x]) (e y :: e x :: B.map e)))
      (A.map e ++ e x :: e y :: (C.map e ++ e y :: e x :: B.map e)) := by
    simpa [hv] using v.isPath.whisker (A.map e ++ [e x]) (e y :: e x :: B.map e)
  have q₃ : IsPath (Coupon := NoCoupon κ) (A.map e ++ e x :: e y :: (C.map e ++ B.map e))
      [⟨A.map e, .cap (e x), C.map e ++ B.map e⟩] (A.map e ++ (C.map e ++ B.map e)) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hxy]
  have q₄ : IsPath (A.map e ++ e x :: B.map e)
      (v.word.map (Slice.whisker · (A.map e ++ [e x]) (B.map e)))
      (A.map e ++ e x :: e y :: (C.map e ++ B.map e)) := by
    simpa [hv] using v.isPath.whisker (A.map e ++ [e x]) (B.map e)
  have h₃ := (PlainIsotopic.refl ((p₀.append q₁).append q₂)).append
    (c₁.cast (s' := A.map e ++ e x :: e y :: (C.map e ++ e y :: e x :: B.map e))
      (t' := A.map e ++ (C.map e ++ B.map e)) (by simp [hxy]) (by simp))
  have h₄ := (PlainIsotopic.refl (p₀.append q₁)).append
    ((c₂.cast (s' := A.map e ++ e x :: e y :: e x :: B.map e)
      (t' := A.map e ++ e x :: e y :: (C.map e ++ B.map e)) (by simp [hxy])
      (by simp [hv, hxy])).append (PlainIsotopic.refl q₃))
  have h₅ := (PlainIsotopic.refl p₀).append (hzig.append (PlainIsotopic.refl (q₄.append q₃)))
  simp only [hxy, hv, TangleEnd.flip_flip, List.map_cons, List.map_nil, List.map_map, List.map_append, Function.comp_def,
    Slice.whisker, List.append_nil, List.nil_append, List.append_assoc, List.cons_append] at h₃ h₄ h₅
  simp only [turn, insert, close, dualEnds, cupsWord, capsWord, hv, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.map_map, List.map_append, Function.comp_def,
    Slice.whisker, List.append_nil, List.nil_append, List.append_assoc, List.cons_append,
    hxy, TangleEnd.flip_flip]
  exact (h₃.trans (h₄.trans h₅)).symm

/-- Two disjoint pairs may be closed in either order. -/
theorem close_close (v : Vertex e) (A : List X) (x y : X) (B : List X) (z t : X) (C : List X)
    (hxy : e y = (e x).flip) (hzt : e t = (e z).flip)
    (h : v.slots = A ++ x :: y :: (B ++ z :: t :: C))
    (h₁ : (v.close A x y (B ++ z :: t :: C) h hxy).slots = (A ++ B) ++ z :: t :: C)
    (h' : v.slots = (A ++ x :: y :: B) ++ z :: t :: C)
    (h₂ : (v.close (A ++ x :: y :: B) z t C h' hzt).slots = A ++ x :: y :: (B ++ C)) :
    ((v.close A x y (B ++ z :: t :: C) h hxy).close (A ++ B) z t C h₁ hzt).Iso
      ((v.close (A ++ x :: y :: B) z t C h' hzt).close A x y (B ++ C) h₂ hxy) := by
  refine ⟨by simp [close], ?_⟩
  have hcap : ∀ b : End κ, IsPath (Coupon := NoCoupon κ) [b, b.flip] [⟨[], .cap b, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have c := ((wordIsotopic_comm (hcap (e x)) (hcap (e z)) (B.map e)).whisker (A.map e)
    (C.map e)).plain
  have := (PlainIsotopic.refl v.isPath).append (c.cast (s' := v.slots.map e)
    (t' := (A ++ B ++ C).map e) (by simp [h, hxy, hzt]) (by simp))
  simpa [close, hxy, hzt, Function.comp_def, Slice.whisker] using this

/-- A pair inside an inserted vertex may be closed before or after the insertion. -/
theorem insert_close (u v : Vertex e) (A B : List X) (C : List X) (x y : X) (D : List X)
    (h : u.slots = A ++ B) (hv : v.slots = C ++ x :: y :: D) (hxy : e y = (e x).flip)
    (h₁ : (u.insert v A B h).slots = (A ++ C) ++ x :: y :: (D ++ B)) :
    ((u.insert v A B h).close (A ++ C) x y (D ++ B) h₁ hxy).Iso
      (u.insert (v.close C x y D hv hxy) A B h) :=
  Iso.of_eq (by simp [insert, close]) (by simp [insert, close, Slice.whisker])

/-- A pair to the left of a gap may be closed before or after the insertion. -/
theorem close_insert_right (u v : Vertex e) (A : List X) (x y : X) (B C : List X)
    (hxy : e y = (e x).flip) (h : u.slots = A ++ x :: y :: (B ++ C))
    (h₁ : (u.close A x y (B ++ C) h hxy).slots = (A ++ B) ++ C)
    (h' : u.slots = (A ++ x :: y :: B) ++ C)
    (h₂ : (u.insert v (A ++ x :: y :: B) C h').slots = A ++ x :: y :: (B ++ (v.slots ++ C))) :
    ((u.close A x y (B ++ C) h hxy).insert v (A ++ B) C h₁).Iso
      ((u.insert v (A ++ x :: y :: B) C h').close A x y (B ++ (v.slots ++ C)) h₂ hxy) := by
  refine ⟨by simp [insert, close], ?_⟩
  have hcap : IsPath (Coupon := NoCoupon κ) [e x, e y] [⟨[], .cap (e x), []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hxy]
  have c := ((wordIsotopic_comm hcap v.isPath (B.map e)).whisker (A.map e) (C.map e)).plain
  have := (PlainIsotopic.refl u.isPath).append (c.cast (s' := u.slots.map e)
    (t' := (A ++ B ++ (v.slots ++ C)).map e) (by simp [h]) (by simp))
  simpa [close, insert, hxy, Function.comp_def, Slice.whisker] using this

/-- Insertions are associative. -/
theorem insert_insert (u v w : Vertex e) (A B C D : List X) (h : u.slots = A ++ B)
    (hv : v.slots = C ++ D) (h₁ : (u.insert v A B h).slots = (A ++ C) ++ (D ++ B)) :
    ((u.insert v A B h).insert w (A ++ C) (D ++ B) h₁).Iso
      (u.insert (v.insert w C D hv) A B h) :=
  Iso.of_eq (by simp [insert]) (by simp [insert, Function.comp_def, Slice.whisker])

end Vertex

end Canon.CodeValue
