import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SlotVertex

/-!
# A crossing joined to a vertex

A crossing joined to one slot of a vertex by the edge at its lower left puts a minimum and a
crossing on top of the diagram of the vertex; joined to two neighbouring slots by both lower
edges it puts a crossing on top of them.
-/

namespace Canon.LinkDiagram

open SlicedTangle CodeValue

variable {D : LinkDiagram} {κ : Type} [D.Colouring κ] {c : Fin D.numCrossings} {k : Fin 4}

/-- The crossing of a slot, the strand from its lower left on top when the slot is even. -/
def slotSlice (D : LinkDiagram) {κ : Type} [D.Colouring κ] (c : Fin D.numCrossings) (k : Fin 4)
    (l r : List (CodeValue.End κ)) : Slice κ (NoCoupon κ) :=
  ⟨l, .crossing (D.slotEnd (c, k + 3)) (D.slotEnd (c, k)) ((k : ℕ) % 2 == 0), r⟩

/-- A crossing joined to one slot by the edge at its lower left. -/
theorem exists_contract_glueOne (V : Vertex D.slotEnd) {A B : List (Fin D.numCrossings × Fin 4)}
    {a : Fin D.numCrossings × Fin 4} (hV : V.slots = A ++ a :: B) (ha : D.edge (c, k + 1) = a)
    (R : State D.slotEnd) :
    ∃ W : Vertex D.slotEnd, W.slots = A ++ (c, k) :: (c, k + 3) :: (c, k + 2) :: B ∧
      W.word = V.word ++
        [⟨A.map D.slotEnd ++ [D.slotEnd (c, k + 3)], .cup (D.slotEnd (c, k)), B.map D.slotEnd⟩,
          D.slotSlice c k (A.map D.slotEnd) ((D.slotEnd (c, k)).flip :: B.map D.slotEnd)] ∧
      Contract D.codeEdges a (V.cls ::ₘ (D.crossingVertex c).cls ::ₘ R) (W.cls ::ₘ R) := by
  set x := D.slotEnd (c, k + 3) with hx
  set z := D.slotEnd (c, k) with hz
  have h₁ : D.slotEnd (c, k + 1) = x.flip := D.slotEnd_add_one c k
  have h₂ : D.slotEnd (c, k + 2) = z.flip := D.slotEnd_opposite c k
  have hea : D.slotEnd a = x := by rw [← ha, slotEnd_edge, h₁, TangleEnd.flip_flip]
  have hp : D.codeEdges.partner a = (c, k + 1) := by
    show D.edge a = (c, k + 1)
    rw [← ha, D.edge_edge]
  have hS := D.isPath_slotWord c k
  let W : Vertex D.slotEnd :=
    { slots := A ++ (c, k) :: (c, k + 3) :: (c, k + 2) :: B
      word := V.word ++ [⟨A.map D.slotEnd ++ [x], .cup z, B.map D.slotEnd⟩,
        D.slotSlice c k (A.map D.slotEnd) (z.flip :: B.map D.slotEnd)]
      isPath := V.isPath.append (by
        simp [hV, hea, slotSlice, ← hx, ← hz, h₂, IsPath, Slice.src, Slice.tgt, Generator.src,
          Generator.tgt]) }
  refine ⟨W, rfl, rfl, ?_⟩
  let u := (D.slotVertex c k)
  have hu : u.slots = [(c, k), (c, k + 3), (c, k + 2)] ++ [(c, k + 1)] := rfl
  let v := u.turn _ _ hu
  have hv : v.slots = D.codeEdges.partner a :: [(c, k), (c, k + 3), (c, k + 2)] := by
    rw [hp]; rfl
  have hcls : v.cls = (D.crossingVertex c).cls :=
    ((Quotient.sound (Vertex.rot_turn u _ _ hu)).symm).trans (D.cls_crossingVertex c k).symm
  have hV₁ : V.slots = (A ++ [a]) ++ B := by simpa using hV
  have key : (V.graft v A a (D.codeEdges.partner a) B [(c, k), (c, k + 3), (c, k + 2)] hV₁ hv
      (D.codeEdges.flip a)).cls = W.cls := by
    refine Vertex.Iso.cls_eq ?_
    have hyx : D.slotEnd a = (D.slotEnd (D.codeEdges.partner a)).flip := by
      rw [D.codeEdges.flip, TangleEnd.flip_flip]
    have i₁ := Vertex.close_insert_turn V v A B a (D.codeEdges.partner a)
      [(c, k), (c, k + 3), (c, k + 2)] hV hv (D.codeEdges.flip a) hV₁
      (by simp [Vertex.insert, hv]) (by simp [Vertex.insert, Vertex.turn]) hyx
    have i₂ : (v.turn [D.codeEdges.partner a] [(c, k), (c, k + 3), (c, k + 2)] hv).Iso u :=
      (Vertex.Iso.of_eq (by simp [Vertex.turn, hp]) (by simp [Vertex.turn, v, hp])).trans
        (Vertex.turn_turn_back u _ _ hu rfl)
    have i₃ := ((Vertex.Iso.refl V).insert i₂ (A := A) (B := a :: B) hV hV).close
      (A := A ++ [(c, k), (c, k + 3), (c, k + 2)]) (x := D.codeEdges.partner a) (y := a) (B := B)
      (by simp [Vertex.insert, Vertex.turn]) (by simp [Vertex.insert, u, slotVertex, hp]) hyx
    refine (Vertex.Iso.of_eq (by simp [Vertex.graft])
      (by simp [Vertex.graft])).trans (i₁.trans (i₃.trans ?_))
    refine ⟨by simp [Vertex.close, W], ?_⟩
    have hw := (((wordIsotopic_crossingWord_glue_one x z ((k : ℕ) % 2 == 0)).whisker
      (A.map D.slotEnd) (B.map D.slotEnd)).plain.cast (s' := V.slots.map D.slotEnd)
      (t' := W.slots.map D.slotEnd) (by simp [hV, hea])
      (by simp [W, ← hx, ← hz, h₂]))
    simpa [Vertex.close, Vertex.insert, u, slotVertex, slotWord, slotSlice, W, hp, hea, ← hx, ← hz,
      h₁, h₂, Slice.whisker, Function.comp_def] using (PlainIsotopic.refl V.isPath).append hw
  rw [← hcls]
  show Contract D.codeEdges a _ (W.cls ::ₘ R)
  rw [← key]
  exact Contract.join V v A B _ hV₁ hv R

/-- A crossing joined to two neighbouring slots by both its lower edges. -/
theorem exists_contract_glueTwo (V : Vertex D.slotEnd) {A B : List (Fin D.numCrossings × Fin 4)}
    {a b : Fin D.numCrossings × Fin 4} (hV : V.slots = A ++ a :: b :: B)
    (ha : D.edge (c, k + 1) = a) (hb : D.edge (c, k + 2) = b) (R : State D.slotEnd) :
    ∃ (W : Vertex D.slotEnd) (S : State D.slotEnd),
      W.slots = A ++ (c, k) :: (c, k + 3) :: B ∧
      PlainIsotopic [] (W.slots.map D.slotEnd) W.word
        (V.word ++ [D.slotSlice c k (A.map D.slotEnd) (B.map D.slotEnd)]) ∧
      Contract D.codeEdges a (V.cls ::ₘ (D.crossingVertex c).cls ::ₘ R) S ∧
      Contract D.codeEdges (c, k + 2) S (W.cls ::ₘ R) := by
  obtain ⟨U, hU, hUw, hc⟩ := exists_contract_glueOne V hV ha R
  have hU' : U.slots =
      (A ++ [(c, k), (c, k + 3)]) ++ (c, k + 2) :: D.codeEdges.partner (c, k + 2) :: B := by
    rw [hU, show D.codeEdges.partner (c, k + 2) = b from hb]
    simp
  refine ⟨U.close _ _ _ B hU' (D.codeEdges.flip _), _, by simp [Vertex.close], ?_, hc,
    Contract.close U _ B hU' R⟩
  set x := D.slotEnd (c, k + 3) with hx
  set z := D.slotEnd (c, k) with hz
  have h₂ : D.slotEnd (c, k + 2) = z.flip := D.slotEnd_opposite c k
  have hea : D.slotEnd a = x := by
    rw [← ha, slotEnd_edge, D.slotEnd_add_one c k, TangleEnd.flip_flip]
  have heb : D.slotEnd b = z := by rw [← hb, slotEnd_edge, h₂, TangleEnd.flip_flip]
  have hV' : IsPath [] V.word (A.map D.slotEnd ++ (x :: z :: B.map D.slotEnd)) := by
    simpa [hV, hea, heb] using V.isPath
  have c₁ := ((wordIsotopic_comm (Coupon := NoCoupon κ) (s := [x, z]) (t := [z, x])
    (w := [⟨[], .crossing x z ((k : ℕ) % 2 == 0), []⟩]) (s' := [z.flip, z]) (t' := [])
    (v := [⟨[], .cap z.flip, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).cast
    (s' := [x, z, z.flip, z]) (t' := [z, x]) (by simp) (by simp)).appendLeft (u := [x, z])
    (v := [⟨[x], .cup z, [z]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have c₂ := (wordIsotopic_cup_cap_right (Coupon := NoCoupon κ) z [x] []).appendRight
    (u := [z, x]) (v := [⟨[], .crossing x z ((k : ℕ) % 2 == 0), []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
    List.cons_append] at c₁ c₂
  have c₃ := ((c₁.trans c₂).whisker (A.map D.slotEnd) (B.map D.slotEnd)).plain.cast
    (s' := A.map D.slotEnd ++ (x :: z :: B.map D.slotEnd))
    (t' := (A ++ (c, k) :: (c, k + 3) :: B).map D.slotEnd) (by simp) (by simp [← hx, ← hz])
  simpa [Vertex.close, hUw, slotSlice, ← hx, ← hz, h₂, heb, Slice.whisker, Function.comp_def] using
    (PlainIsotopic.refl hV').append c₃

end Canon.LinkDiagram
