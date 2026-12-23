import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Glue
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.CodePlanar
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Rename
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Triangle

/-!
# The third move keeps the value

Contracting the three sides of a triangle leaves one vertex with six slots, and so does the slid
triangle; the slide carries the one list of slots to the other, and their diagrams are the two
sides of the third move of sliced diagrams.
-/

namespace Canon

namespace SlicedTangle

variable {κ : Type}

/-- Three crossings with the strand `p` over both others, on the line made by nested minima. -/
def triangleWord (p q r : TangleEnd κ) (o : Bool) : List (Slice κ (NoCoupon κ)) :=
  cupsWord [p, q, r] ++
    [⟨[], .crossing p q true, [r, r.flip, q.flip, p.flip]⟩,
      ⟨[q], .crossing p r true, [r.flip, q.flip, p.flip]⟩,
      ⟨[], .crossing q r o, [p, r.flip, q.flip, p.flip]⟩]

/-- A minimum made after the first crossing may be made before it. -/
theorem wordIsotopic_triangleWord_left (p q r : TangleEnd κ) (o : Bool) :
    WordIsotopic (Coupon := NoCoupon κ) [] [r, q, p, r.flip, q.flip, p.flip]
      (crossingWord p q true ++ [⟨[q, p], .cup r, [q.flip, p.flip]⟩,
        ⟨[q], .crossing p r true, [r.flip, q.flip, p.flip]⟩,
        ⟨[], .crossing q r o, [p, r.flip, q.flip, p.flip]⟩])
      (triangleWord p q r o) := by
  have h := ((wordIsotopic_comm (Coupon := NoCoupon κ) (s := [p, q]) (t := [q, p])
    (w := [⟨[], .crossing p q true, []⟩]) (s' := []) (t' := [r, r.flip]) (v := [⟨[], .cup r, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).whisker []
    [q.flip, p.flip]).cast (s' := [p, q, q.flip, p.flip])
    (t' := [q, p, r, r.flip, q.flip, p.flip]) (by simp) (by simp) |>.appendLeft (u := [])
    (v := cupsWord [p, q]) (by simpa using isPath_cupsWord (Coupon := NoCoupon κ) [p, q])
    |>.appendRight (u := [r, q, p, r.flip, q.flip, p.flip])
    (v := [⟨[q], .crossing p r true, [r.flip, q.flip, p.flip]⟩,
      ⟨[], .crossing q r o, [p, r.flip, q.flip, p.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [cupsWord, List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
    List.nil_append, List.cons_append] at h
  simpa only [triangleWord, crossingWord, cupsWord, List.map_cons, List.map_nil, Slice.whisker,
    List.nil_append, List.cons_append] using h

/-- The slid triangle, turned once round. -/
theorem wordIsotopic_triangleWord_right (p q r : TangleEnd κ) (o : Bool) :
    WordIsotopic (Coupon := NoCoupon κ) [] [r, q, p, r.flip, q.flip, p.flip]
      (⟨[], .cup p, []⟩ ::
        (((crossingWord q r o ++ [⟨[r], .cup p.flip, [q, r.flip, q.flip]⟩,
          ⟨[], .crossing r p.flip false, [p, q, r.flip, q.flip]⟩,
          ⟨[p.flip, r], .crossing p q true, [r.flip, q.flip]⟩] : List (Slice κ (NoCoupon κ)))).map
            (Slice.whisker · [p] [p.flip]) ++
          [⟨[], .cap p, [r, q, p, r.flip, q.flip, p.flip]⟩]))
      (triangleWord p q r o) := by
  have h₁ := ((wordIsotopic_cup_crossing (Coupon := NoCoupon κ) r p.flip false).whisker [p]
    [q, r.flip, q.flip, p.flip]).cast (s' := [p, r, q, r.flip, q.flip, p.flip])
    (t' := [p, p.flip, r, p, q, r.flip, q.flip, p.flip]) (by simp) (by simp)
    |>.appendLeft (u := []) (v := [⟨[], .cup p, []⟩, ⟨[p], .cup q, [p.flip]⟩,
      ⟨[p, q], .cup r, [q.flip, p.flip]⟩, ⟨[p], .crossing q r o, [r.flip, q.flip, p.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    |>.appendRight (u := [r, q, p, r.flip, q.flip, p.flip])
    (v := [⟨[p, p.flip, r], .crossing p q true, [r.flip, q.flip, p.flip]⟩,
      ⟨[], .cap p, [r, q, p, r.flip, q.flip, p.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₂ := ((wordIsotopic_comm (Coupon := NoCoupon κ) (s := [p, p.flip]) (t := [])
    (w := [⟨[], .cap p, []⟩]) (s' := [p, r, q, r.flip, q.flip, p.flip])
    (t' := [r, q, p, r.flip, q.flip, p.flip])
    (v := [⟨[], .crossing p r true, [q, r.flip, q.flip, p.flip]⟩,
      ⟨[r], .crossing p q true, [r.flip, q.flip, p.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).symm).cast
    (s' := [p, p.flip, p, r, q, r.flip, q.flip, p.flip])
    (t' := [r, q, p, r.flip, q.flip, p.flip]) (by simp) (by simp)
    |>.appendLeft (u := []) (v := [⟨[], .cup p, []⟩, ⟨[p], .cup q, [p.flip]⟩,
      ⟨[p, q], .cup r, [q.flip, p.flip]⟩, ⟨[p], .crossing q r o, [r.flip, q.flip, p.flip]⟩,
      ⟨[p], .cup p.flip, [r, q, r.flip, q.flip, p.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₃ := ((wordIsotopic_cup_cap_left (Coupon := NoCoupon κ) p []
    [r, q, r.flip, q.flip, p.flip]).cast (s' := [p, r, q, r.flip, q.flip, p.flip])
    (t' := [p, r, q, r.flip, q.flip, p.flip]) (by simp) (by simp))
    |>.appendLeft (u := []) (v := [⟨[], .cup p, []⟩, ⟨[p], .cup q, [p.flip]⟩,
      ⟨[p, q], .cup r, [q.flip, p.flip]⟩, ⟨[p], .crossing q r o, [r.flip, q.flip, p.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    |>.appendRight (u := [r, q, p, r.flip, q.flip, p.flip])
    (v := [⟨[], .crossing p r true, [q, r.flip, q.flip, p.flip]⟩,
      ⟨[r], .crossing p q true, [r.flip, q.flip, p.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₄ := ((wordIsotopic_triangle (κ := κ) p q r o).whisker []
    [r.flip, q.flip, p.flip]).cast (s' := [p, q, r, r.flip, q.flip, p.flip])
    (t' := [r, q, p, r.flip, q.flip, p.flip]) (by simp) (by simp)
    |>.appendLeft (u := []) (v := cupsWord [p, q, r])
    (by simpa using isPath_cupsWord (Coupon := NoCoupon κ) [p, q, r])
  simp only [cupsWord, List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
    List.nil_append, List.cons_append, TangleEnd.flip_flip,
    Bool.not_false] at h₁ h₂ h₃ h₄
  simp only [triangleWord, crossingWord, cupsWord, List.map_cons, List.map_nil, Slice.whisker,
    List.nil_append, List.cons_append]
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))

end SlicedTangle

namespace UnorientedDiagram

variable {D : UnorientedDiagram} {a b c : Fin D.numCrossings} (s t u : Fin 4)

/-- Sliding twice changes nothing. -/
theorem triangleSlide_involutive (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Function.Involutive (D.triangleSlide a b c s t u) := by
  obtain ⟨σ₁, σ₂, σ₃, σ₄, σ₅, σ₆, σ₇, σ₈, σ₉, σ₁₀, σ₁₁, σ₁₂⟩ :=
    triangleSlide_apply (D := D) s t u hab hbc hca
  rintro ⟨d, l⟩
  have hl : ∀ y : Fin 4, l = y ∨ l = y + 1 ∨ l = y + 2 ∨ l = y + 3 := by revert l; decide
  by_cases ha : d = a
  · subst ha
    rcases hl s with rfl | rfl | rfl | rfl <;> simp only [σ₁, σ₂, σ₁₂, σ₁₁, σ₄, σ₃, σ₉, σ₁₀]
  by_cases hb : d = b
  · subst hb
    rcases hl t with rfl | rfl | rfl | rfl <;> simp only [σ₁, σ₂, σ₃, σ₄, σ₅, σ₆, σ₇, σ₈]
  by_cases hc : d = c
  · subst hc
    rcases hl u with rfl | rfl | rfl | rfl <;> simp only [σ₅, σ₆, σ₇, σ₈, σ₉, σ₁₀, σ₁₁, σ₁₂]
  rw [triangleSlide_apply_of_ne s t u (x := (d, l)) ha hb hc,
    triangleSlide_apply_of_ne s t u (x := (d, l)) ha hb hc]

end UnorientedDiagram

namespace LinkDiagram

open SlicedTangle CodeValue

variable {D D' : LinkDiagram} {κ : Type} [D.Colouring κ] [D'.Colouring κ]

/-- The slide keeps the directions of the slots. -/
theorem slotEnd_triangleSlide (D : LinkDiagram) [D.Colouring κ] {a b c : Fin D.numCrossings}
    {s t u : Fin 4}
    (h₁ : D.edge (a, s) = (b, t)) (h₂ : D.edge (b, t + 1) = (c, u))
    (h₃ : D.edge (c, u + 1) = (a, s + 3)) (x : Fin D.numCrossings × Fin 4) :
    D.slotEnd (D.triangleSlide a b c s t u x) = D.slotEnd x := by
  have sw : ∀ (p q x : Fin D.numCrossings × Fin 4), D.slotEnd p = D.slotEnd q →
      D.slotEnd (Equiv.swap p q x) = D.slotEnd x := by
    intro p q x h
    rw [Equiv.swap_apply_def]
    split_ifs with e₁ e₂ <;> simp [*]
  have q₁ : D.slotEnd (a, s + 2) = D.slotEnd (b, t) := by
    rw [← h₁, slotEnd_edge, slotEnd_opposite]
  have q₂ : D.slotEnd (a, s) = D.slotEnd (b, t + 2) := by
    rw [slotEnd_opposite, ← h₁, slotEnd_edge, TangleEnd.flip_flip]
  have q₃ : D.slotEnd (b, t + 3) = D.slotEnd (c, u) := by
    rw [← h₂, slotEnd_edge, D.slotEnd_add_one, TangleEnd.flip_flip]
  have q₄ : D.slotEnd (b, t + 1) = D.slotEnd (c, u + 2) := by
    rw [slotEnd_opposite, ← h₂, slotEnd_edge, TangleEnd.flip_flip]
  have q₅ : D.slotEnd (c, u + 3) = D.slotEnd (a, s + 3) := by
    rw [← h₃, slotEnd_edge, D.slotEnd_add_one, TangleEnd.flip_flip]
  have q₆ : D.slotEnd (c, u + 1) = D.slotEnd (a, s + 1) := by
    rw [D.slotEnd_add_one a s, ← h₃, slotEnd_edge, TangleEnd.flip_flip]
  simp only [UnorientedDiagram.triangleSlide, Equiv.Perm.mul_apply, sw _ _ _ q₁, sw _ _ _ q₂,
    sw _ _ _ q₃, sw _ _ _ q₄, sw _ _ _ q₅, sw _ _ _ q₆]

/-- The state of a code from any list of its crossings. -/
theorem codeState_eq_of_forall_mem (D : LinkDiagram) [D.Colouring κ] {l : List (Fin D.numCrossings)}
    (hn : l.Nodup) (hall : ∀ x, x ∈ l) :
    D.codeState = ↑(l.map fun x => (D.crossingVertex x).cls) +
      D.circleColours.map fun k => (D.circleVertex k).cls := by
  have hp := (List.perm_ext_iff_of_nodup (List.nodup_finRange _) hn).2 fun x => by simp [hall]
  exact congrArg (· + _) (Multiset.coe_eq_coe.2 (hp.map _))

/-- A triangle seen with one strand on top at its first two corners, contracted to one vertex. -/
theorem exists_triangleVertex {a b c : Fin D.numCrossings} {i j k : Fin 4}
    (hab : D.edge (a, i + 1) = (b, j + 3)) (hbc : D.edge (c, k + 1) = (b, j))
    (hca : D.edge (c, k + 2) = (a, i)) (hi : (i : ℕ) % 2 = 0) (hj : (j : ℕ) % 2 = 0)
    (R : State D.slotEnd) :
    ∃ W : Vertex D.slotEnd,
      W.slots = [(c, k), (c, k + 3), (a, i + 3), (a, i + 2), (b, j + 2), (b, j + 1)] ∧
      PlainIsotopic [] (W.slots.map D.slotEnd) W.word
        (triangleWord (D.slotEnd (b, j + 3)) (D.slotEnd (b, j)) (D.slotEnd (a, i))
          ((k : ℕ) % 2 == 0)) ∧
      (IsGood D.codeEdges
          ((D.crossingVertex a).cls ::ₘ (D.crossingVertex b).cls ::ₘ (D.crossingVertex c).cls ::ₘ R) →
        IsGood D.codeEdges (W.cls ::ₘ R)) ∧
      ∀ w, Value D.codeEdges (W.cls ::ₘ R) w → Value D.codeEdges
        ((D.crossingVertex a).cls ::ₘ (D.crossingVertex b).cls ::ₘ (D.crossingVertex c).cls ::ₘ R)
        w := by
  obtain ⟨U, hU, hUw, hc₁⟩ := exists_contract_glueOne (c := a) (k := i) (D.slotVertex b j)
    (A := [(b, j)]) (B := [(b, j + 2), (b, j + 1)]) rfl hab ((D.crossingVertex c).cls ::ₘ R)
  obtain ⟨W, S, hW, hWw, hc₂, hc₃⟩ := exists_contract_glueTwo (c := c) (k := k) U
    (A := []) (a := (b, j)) (b := (a, i))
    (B := [(a, i + 3), (a, i + 2), (b, j + 2), (b, j + 1)]) (by simpa using hU) hbc hca R
  refine ⟨W, by simpa using hW, hWw.trans ?_, fun hg => ?_, fun w hw => ?_⟩
  · set p := D.slotEnd (b, j + 3) with hp
    set q := D.slotEnd (b, j) with hq
    set r := D.slotEnd (a, i) with hr
    have h₁ : D.slotEnd (a, i + 3) = p := by
      rw [hp, ← hab, slotEnd_edge, D.slotEnd_add_one, TangleEnd.flip_flip]
    have h₂ : D.slotEnd (c, k + 3) = q := by
      rw [hq, ← hbc, slotEnd_edge, D.slotEnd_add_one, TangleEnd.flip_flip]
    have h₃ : D.slotEnd (c, k) = r := by
      rw [hr, ← hca, slotEnd_edge, D.slotEnd_opposite, TangleEnd.flip_flip]
    have hi' : ((i : ℕ) % 2 == 0) = true := by simp [hi]
    have hj' : ((j : ℕ) % 2 == 0) = true := by simp [hj]
    have h := (wordIsotopic_triangleWord_left p q r ((k : ℕ) % 2 == 0)).plain.cast
      (t' := W.slots.map D.slotEnd) rfl
      (by simp [hW, h₁, h₂, h₃, D.slotEnd_opposite, D.slotEnd_add_one, ← hp, ← hq, ← hr])
    simpa [hUw, slotVertex, slotWord, slotSlice, h₁, h₂, h₃, D.slotEnd_opposite,
      D.slotEnd_add_one, hi', hj', ← hp, ← hq, ← hr] using h
  · rw [Multiset.cons_swap, D.cls_crossingVertex b j] at hg
    exact ((hg.of_contract hc₁).of_contract hc₂).of_contract hc₃
  · rw [Multiset.cons_swap, D.cls_crossingVertex b j]
    exact .step _ hc₁ (.step _ hc₂ (.step _ hc₃ hw))

/-- The slid triangle contracted to one vertex. -/
theorem exists_slidVertex {a b c : Fin D.numCrossings} {i j k : Fin 4}
    (hab : D.edge (b, j + 1) = (a, i + 3)) (hbc : D.edge (b, j + 2) = (c, k + 3))
    (hca : D.edge (a, i + 2) = (c, k)) (hi : (i : ℕ) % 2 = 0) (hj : (j : ℕ) % 2 = 0)
    (R : State D.slotEnd) :
    ∃ W : Vertex D.slotEnd,
      W.slots = [(a, i), (b, j), (b, j + 3), (c, k + 2), (c, k + 1), (a, i + 1)] ∧
      PlainIsotopic [] (W.slots.map D.slotEnd) W.word
        (triangleWord (D.slotEnd (b, j + 3)) (D.slotEnd (b, j)) (D.slotEnd (a, i))
          ((k : ℕ) % 2 == 0)) ∧
      (IsGood D.codeEdges
          ((D.crossingVertex a).cls ::ₘ (D.crossingVertex b).cls ::ₘ (D.crossingVertex c).cls ::ₘ R) →
        IsGood D.codeEdges (W.cls ::ₘ R)) ∧
      ∀ w, Value D.codeEdges (W.cls ::ₘ R) w → Value D.codeEdges
        ((D.crossingVertex a).cls ::ₘ (D.crossingVertex b).cls ::ₘ (D.crossingVertex c).cls ::ₘ R)
        w := by
  have hF : ∀ x : Fin 4, x + 1 + 3 = x ∧ x + 1 + 2 = x + 3 ∧ x + 1 + 1 = x + 2 ∧
      ((x : ℕ) % 2 = 0 → (((x + 1 : Fin 4) : ℕ) % 2 == 0) = false) := by decide
  obtain ⟨U, hU, hUw, hc₁⟩ := exists_contract_glueOne (c := a) (k := i + 1) (D.slotVertex c k)
    (A := []) (B := [(c, k + 3), (c, k + 2), (c, k + 1)]) rfl
    (by rw [(hF i).2.2.1]; exact hca) ((D.crossingVertex b).cls ::ₘ R)
  obtain ⟨V, S, hV, hVw, hc₂, hc₃⟩ := exists_contract_glueTwo (c := b) (k := j) U
    (A := [(a, i + 1), (a, i)]) (a := (a, i + 3)) (b := (c, k + 3))
    (B := [(c, k + 2), (c, k + 1)]) (by simp [hU, (hF i).1, (hF i).2.1]) hab hbc R
  have hV' : V.slots = [(a, i + 1)] ++
      [(a, i), (b, j), (b, j + 3), (c, k + 2), (c, k + 1)] := by simpa using hV
  have hcls : (V.turn _ _ hV').cls = V.cls := (Quotient.sound (Vertex.rot_turn V _ _ hV')).symm
  refine ⟨V.turn _ _ hV', rfl, ?_, fun hg => ?_, fun w hw => ?_⟩
  · set p := D.slotEnd (b, j + 3) with hp
    set q := D.slotEnd (b, j) with hq
    set r := D.slotEnd (a, i) with hr
    have h₁ : D.slotEnd (a, i + 3) = p := by
      rw [← hab, slotEnd_edge, D.slotEnd_add_one, TangleEnd.flip_flip, hp]
    have h₂ : D.slotEnd (c, k + 3) = q := by
      rw [← hbc, slotEnd_edge, D.slotEnd_opposite, TangleEnd.flip_flip, hq]
    have h₃ : D.slotEnd (c, k) = r := by
      rw [← hca, slotEnd_edge, D.slotEnd_opposite, TangleEnd.flip_flip, hr]
    have hj' : ((j : ℕ) % 2 == 0) = true := by simp [hj]
    let u : Vertex D.slotEnd :=
      { slots := V.slots
        word := crossingWord q r ((k : ℕ) % 2 == 0) ++ [⟨[r], .cup p.flip, [q, r.flip, q.flip]⟩,
          ⟨[], .crossing r p.flip false, [p, q, r.flip, q.flip]⟩,
          ⟨[p.flip, r], .crossing p q true, [r.flip, q.flip]⟩]
        isPath := by
          simp [hV, h₁, h₂, h₃, crossingWord, cupsWord, D.slotEnd_opposite, D.slotEnd_add_one,
            ← hp, ← hq, ← hr, IsPath, Slice.whisker, Slice.src, Slice.tgt, Generator.src,
            Generator.tgt] }
    have i₁ : V.Iso u := by
      refine ⟨rfl, hVw.trans ?_⟩
      have hu := PlainIsotopic.refl (s := []) (t := V.slots.map D.slotEnd) u.isPath
      simpa [u, hUw, slotVertex, slotWord, slotSlice, (hF i).1, (hF i).2.1, (hF i).2.2.2 hi,
        h₁, h₂, h₃, hj', D.slotEnd_opposite, D.slotEnd_add_one, ← hp, ← hq, ← hr] using hu
    refine (i₁.turn hV' hV').2.trans ?_
    have h := (wordIsotopic_triangleWord_right p q r ((k : ℕ) % 2 == 0)).plain.cast
      (t' := (V.turn _ _ hV').slots.map D.slotEnd) rfl
      (by simp [Vertex.turn, h₁, h₂, h₃, D.slotEnd_opposite, D.slotEnd_add_one, ← hp, ← hq, ← hr])
    simpa [Vertex.turn, u, h₁, h₂, h₃, D.slotEnd_add_one, D.slotEnd_opposite, dualEnds, cupsWord,
      capsWord, Slice.whisker, Function.comp_def, ← hp, ← hq, ← hr] using h
  · rw [Multiset.cons_swap (D.crossingVertex b).cls, Multiset.cons_swap (D.crossingVertex a).cls,
      D.cls_crossingVertex c k] at hg
    rw [hcls]
    exact ((hg.of_contract hc₁).of_contract hc₂).of_contract hc₃
  · rw [hcls] at hw
    rw [Multiset.cons_swap (D.crossingVertex b).cls, Multiset.cons_swap (D.crossingVertex a).cls,
      D.cls_crossingVertex c k]
    exact .step _ hc₁ (.step _ hc₂ (.step _ hc₃ hw))

/-- A third move that keeps the colours keeps the value. -/
theorem HasValue.triangle (hP : D.IsPlanar) (hP' : D'.IsPlanar) {a b c : Fin D.numCrossings}
    {s t u : Fin 4} (ht₃ : D.IsTriangle a b c s t u)
    (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hpos : ∀ x, D'.isPositive (e x) = D.isPositive x)
    (hedge : ∀ x, Prod.map e id (D.triangleSlide a b c s t u (D.edge x)) =
      D'.edge (Prod.map e id (D.triangleSlide a b c s t u x)))
    (hcol : ∀ x, D'.colour (Prod.map e id x) = D.colour x)
    (hfree : D'.circleColours = D.circleColours)
    {w w' : Word κ} (hw : D.HasValue w) (hw' : D'.HasValue w') :
    PlainIsotopic [] [] w w' := by
  obtain ⟨hab, hbc, hca, h₁, h₂, h₃, hs, ht⟩ := ht₃
  have hF : ∀ x : Fin 4, x + 3 + 1 = x ∧ x + 3 + 2 = x + 1 ∧ x + 3 + 3 = x + 2 ∧ x + 1 + 3 = x ∧
      x + 1 + 1 = x + 2 ∧ x + 1 + 2 = x + 3 ∧ ((x : ℕ) % 2 = 1 →
        ((x + 3 : Fin 4) : ℕ) % 2 = 0 ∧ ((x + 1 : Fin 4) : ℕ) % 2 = 0) := by decide
  obtain ⟨σ₃, -, σ₂, -, σ₇, -, σ₆, -, σ₁₁, -, σ₁₀, -⟩ :=
    UnorientedDiagram.triangleSlide_apply (D := D.toUnorientedDiagram) s t u hab hbc hca
  have hend := D.slotEnd_triangleSlide h₁ h₂ h₃
  have hinv := UnorientedDiagram.triangleSlide_involutive (D := D.toUnorientedDiagram) s t u hab hbc hca
  set σ := D.triangleSlide a b c s t u with hσ
  have hinv' : ∀ x, σ (σ x) = x := fun x => hinv x
  have hee : ∀ x : Fin D.numCrossings × Fin 4, Prod.map e.symm id (Prod.map e id x) = x :=
    fun x => Prod.ext (e.symm_apply_apply _) rfl
  have hee' : ∀ y : Fin D'.numCrossings × Fin 4, Prod.map e id (Prod.map e.symm id y) = y :=
    fun y => Prod.ext (e.apply_symm_apply _) rfl
  -- away from the triangle the slide fixes everything
  have hfix : ∀ x : Fin D.numCrossings × Fin 4, x.1 ∉ [a, b, c] → σ x = x := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    exact UnorientedDiagram.triangleSlide_apply_of_ne s t u hx.1 hx.2.1 hx.2.2
  have h₂' : D.edge (c, u) = (b, t + 1) := by rw [← h₂, D.edge_edge]
  let φ : Fin D'.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 :=
    fun y => σ (Prod.map e.symm id y)
  have he : ∀ x, D'.slotEnd (Prod.map e id x) = D.slotEnd x := fun x => by
    simp [slotEnd, isOutgoing, hpos, hcol]
  have hφ : ∀ y, D.slotEnd (φ y) = D'.slotEnd y := fun y => by
    show D.slotEnd (σ _) = _
    rw [hend, ← he, hee']
  have hG : ∀ y, D.codeEdges.partner (φ y) = φ (D'.codeEdges.partner y) := fun y => by
    show D.edge (φ y) = φ (D'.edge y)
    have hy : y = Prod.map e id (σ (φ y)) := by rw [hinv', hee']
    conv_rhs => rw [hy, ← hedge]
    show _ = σ (Prod.map e.symm id _)
    rw [hee, hinv']
  have hD' : ∀ x y, D.edge x = y → D'.edge (Prod.map e id (σ x)) = Prod.map e id (σ y) :=
    fun x y hxy => by rw [← hedge, hxy]
  -- the crossings outside the triangle
  let l := (List.finRange D.numCrossings).filter fun x => x ∉ [a, b, c]
  have hl : ∀ x ∈ l, x ∉ [a, b, c] := fun x hx => of_decide_eq_true (List.mem_filter.1 hx).2
  have hnd : (a :: b :: c :: l).Nodup := by
    simp [l, hab, hbc, hca.symm, (List.nodup_finRange _).filter]
  let R : State D.slotEnd := ↑(l.map fun x => (D.crossingVertex x).cls) +
    D.circleColours.map fun k => (D.circleVertex k).cls
  let R' : State D'.slotEnd := ↑(l.map fun x => (D'.crossingVertex (e x)).cls) +
    D'.circleColours.map fun k => (D'.circleVertex k).cls
  have hall : ∀ x, x ∈ a :: b :: c :: l := fun x => by
    show x ∈ [a, b, c] ++ l
    rw [List.mem_append]
    by_cases hx : x ∈ [a, b, c]
    exacts [.inl hx, .inr (List.mem_filter.2 ⟨List.mem_finRange x, decide_eq_true hx⟩)]
  have hS := D.codeState_eq_of_forall_mem hnd hall
  have hS' := D'.codeState_eq_of_forall_mem (hnd.map e.injective)
    (fun x => List.mem_map.2 ⟨e.symm x, hall _, e.apply_symm_apply x⟩)
  replace hS : D.codeState = (D.crossingVertex a).cls ::ₘ (D.crossingVertex b).cls ::ₘ
      (D.crossingVertex c).cls ::ₘ R := by
    rw [hS]
    simp only [R, List.map_cons, ← Multiset.cons_coe, Multiset.cons_add]
  replace hS' : D'.codeState = (D'.crossingVertex (e a)).cls ::ₘ (D'.crossingVertex (e b)).cls ::ₘ
      (D'.crossingVertex (e c)).cls ::ₘ R' := by
    rw [hS']
    simp only [R', List.map_cons, List.map_map, Function.comp_def, ← Multiset.cons_coe,
      Multiset.cons_add]
  have i₀ := ((hF s).2.2.2.2.2.2 hs).1
  have j₀ := ((hF t).2.2.2.2.2.2 ht).2
  obtain ⟨W, hW, hWw, hgood, hWv⟩ := exists_triangleVertex (D := D) (a := a) (b := b) (c := c)
    (i := s + 3) (j := t + 1) (k := u + 3) (by rw [(hF s).1, (hF t).2.2.2.1]; exact h₁)
    (by rw [(hF u).1]; exact h₂') (by rw [(hF u).2.1]; exact h₃) i₀ j₀ R
  obtain ⟨W', hW', hWw', -, hWv'⟩ := exists_slidVertex (D := D') (a := e a) (b := e b) (c := e c)
    (i := s + 3) (j := t + 1) (k := u + 3)
    (by
      rw [(hF t).2.2.2.2.1, (hF s).2.2.1]
      simpa [σ₃, σ₂] using hD' _ _ h₁)
    (by
      rw [(hF t).2.2.2.2.2.1, (hF u).2.2.1]
      simpa [σ₆, σ₇] using hD' _ _ h₂')
    (by
      rw [(hF s).2.1]
      simpa [σ₁₀, σ₁₁] using hD' _ _ h₃) i₀ j₀ R'
  have hPg := D.codeState_isGood hP
  obtain ⟨w₀, hw₀⟩ := (hgood (hS ▸ hPg)).exists_value
  have hD₀ : D.HasValue w₀ := show Value _ _ _ from hS ▸ hWv w₀ hw₀
  refine (HasValue.unique hP hw hD₀).trans (HasValue.unique hP' ?_ hw')
  show Value _ _ _
  rw [hS']
  refine hWv' w₀ (Value.of_rename φ hφ ?_ hG hw₀ _ ?_)
  · exact σ.injective.comp (e.symm.injective.prodMap Function.injective_id)
  have hmap : renameState φ hφ (W'.cls ::ₘ R') =
      (renameClass φ hφ W'.cls) ::ₘ renameState φ hφ R' := Multiset.map_cons _ _ _
  rw [hmap]
  refine congrArg₂ _ (Quotient.sound (.of_iso ?_)) ?_
  · have hs' : W'.slots.map φ = W.slots := by
      simp [hW, hW', φ, σ₂, σ₃, σ₆, σ₇, σ₁₀, σ₁₁, (hF s).1, (hF s).2.1,
        (hF s).2.2.1, (hF t).2.2.2.1, (hF t).2.2.2.2.1, (hF t).2.2.2.2.2.1, (hF u).1, (hF u).2.1,
        (hF u).2.2.1]
    refine ⟨hs', ?_⟩
    have hends : ((W'.rename φ hφ).slots.map D.slotEnd) = W.slots.map D.slotEnd := congrArg _ hs'
    have hp : ∀ d m, D'.slotEnd (e d, m) = D.slotEnd (d, m) := fun d m => he (d, m)
    refine (PlainIsotopic.trans (hWw'.cast rfl ?_) ?_)
    · simp only [Vertex.rename, List.map_map]
      exact List.map_congr_left fun y _ => (hφ y).symm
    · simp only [hp]
      exact (hWw.symm).cast rfl hends.symm
  · simp only [renameState, R', R, Multiset.map_add, Multiset.map_coe, List.map_map,
      Multiset.map_map, hfree]
    refine congrArg₂ (· + ·) (congrArg _ (List.map_congr_left fun x hx => ?_))
      (Multiset.map_congr rfl fun k _ => ?_)
    · have hcol' : ∀ m, D'.colour (e x, m) = D.colour (x, m) := fun m => hcol (x, m)
      refine Quotient.sound (.of_iso (.of_eq ?_ (by
        simp [Vertex.rename, crossingVertex, leftColour, rightColour, hpos, hcol'])))
      simp only [Vertex.rename, crossingVertex, crossingSlots, hpos]
      cases D.isPositive x <;> simp [φ, hfix, hl x hx]
    · exact Quotient.sound (.of_iso (.of_eq rfl rfl))

end LinkDiagram

end Canon
