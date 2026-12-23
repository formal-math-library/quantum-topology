import Canon.Other.Proofs.Lemmas.Knot.CodeValue.BigonCircles
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SlotVertex
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Split

/-!
# The value under the second move

Joining the two corners of a bigon along both of its sides leaves two parallel strands, which
may be split and deleted.
-/

namespace Canon

open SlicedTangle CodeValue

namespace SlicedTangle

/-- Two opposite crossings glued along both sides of a bigon are two strands. -/
theorem wordIsotopic_glue_bigon {κ : Type} (x y : TangleEnd κ) (o : Bool) :
    WordIsotopic (Coupon := NoCoupon κ) [] [y, x, x.flip, y.flip]
      (crossingWord x y o ++
          (crossingWord y x !o).map (Slice.whisker · [y, x, y.flip, x.flip] []) ++
        [⟨[y, x, y.flip], .cap x.flip, [y, x.flip, y.flip]⟩,
          ⟨[y, x], .cap y.flip, [x.flip, y.flip]⟩])
      (cupsWord [y, x]) := by
  have hcaps : IsPath (Coupon := NoCoupon κ) [y, x, y.flip, x.flip, x, y, x.flip, y.flip]
      [⟨[y, x, y.flip], .cap x.flip, [y, x.flip, y.flip]⟩,
        ⟨[y, x], .cap y.flip, [x.flip, y.flip]⟩] [y, x, x.flip, y.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₁ := ((wordIsotopic_comm (Coupon := NoCoupon κ) (isPath_crossingWord x y o)
    (isPath_crossingWord y x !o) []).cast (s' := [])
    (t' := [y, x, y.flip, x.flip, x, y, x.flip, y.flip]) (by simp) (by simp)).appendRight hcaps
  have h₂ := (((wordIsotopic_crossingWord_glue (κ := κ) x y o).whisker []
    [x.flip, y.flip]).cast (s' := [x, y, x.flip, y.flip]) (t' := [y, x, x.flip, y.flip]) (by simp)
    (by simp)).appendLeft (isPath_crossingWord y x !o)
  have h₃ := wordIsotopic_bigonWord (κ := κ) y x !o
  simp only [List.map_nil, List.map_cons, List.map_append, List.map_map, Function.comp_def,
    Slice.whisker, capsWord, dualEnds_cons, dualEnds_nil, List.nil_append, List.append_nil,
    List.cons_append, List.append_assoc, Bool.not_not, TangleEnd.flip_flip] at h₁ h₂ h₃
  simp only [Slice.whisker, List.nil_append, List.append_nil, List.cons_append, List.append_assoc]
  rw [show (fun z : Slice κ (NoCoupon κ) => (⟨z.left, z.gen, z.right⟩ : Slice κ
    (NoCoupon κ))) = _root_.id from rfl, List.map_id] at h₁
  exact h₁.trans (h₂.trans h₃)

end SlicedTangle

namespace LinkDiagram

variable {D D' : LinkDiagram} {κ : Type} [D.Colouring κ] [D'.Colouring κ] {w w' : Word κ}
  {c d : Fin D.numCrossings} {s t : Fin 4} {e : Fin D'.numCrossings → Fin D.numCrossings}

/-- Planar codes on the two sides of a second move that keeps the colours have isotopic values. -/
theorem HasValue.bigon (hP : D.IsPlanar) (hP' : D'.IsPlanar) (hb : D.IsBigon c d s t)
    (hD : D.IsColouredErasure {c, d} D' e) (hw : D.HasValue w) (hw' : D'.HasValue w') :
    PlainIsotopic [] [] w w' := by
  have he := hD.isErasure
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hb.edge_corner
  have hcd : c ≠ d := hb.1
  have j : ∀ j : Fin 4, j + 2 + 3 = j + 1 ∧ j + 2 + 2 = j ∧ j + 2 + 1 = j + 3 ∧ j + 1 + 2 = j + 3 ∧
      j + 1 + 3 = j ∧ j + 1 + 1 = j + 2 ∧ j + 3 + 2 = j + 1 := by decide
  obtain ⟨p₁, p₂, p₃, p₄, -, -, p₇⟩ := j s
  obtain ⟨-, r₂, -, r₄, r₅, r₆, -⟩ := j t
  have ne4 : ∀ i : Fin 4, i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 3 ≠ i ∧ i + 2 ≠ i + 1 ∧ i + 3 ≠ i + 1 ∧
      i + 3 ≠ i + 2 := by decide
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := ne4 s
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := ne4 t
  have cases4 : ∀ i j : Fin 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by decide
  have par : ∀ s t : Fin 4, (s : ℕ) % 2 = (t : ℕ) % 2 →
      (((t + 1 : Fin 4) : ℕ) % 2 == 0) = !(((s + 2 : Fin 4) : ℕ) % 2 == 0) := by decide
  -- the ends at the eight slots
  have c₀ : D.slotEnd (c, s) = (D.slotEnd (c, s + 2)).flip := by
    rw [D.slotEnd_opposite, TangleEnd.flip_flip]
  have c₃ : D.slotEnd (c, s + 3) = (D.slotEnd (c, s + 1)).flip := by
    rw [← p₄, D.slotEnd_opposite]
  have d₁ : D.slotEnd (d, t + 1) = D.slotEnd (c, s + 1) := by
    rw [← h₂, D.slotEnd_edge, c₃, TangleEnd.flip_flip]
  have d₀ : D.slotEnd (d, t) = D.slotEnd (c, s + 2) := by
    rw [← h₁, D.slotEnd_edge, c₀, TangleEnd.flip_flip]
  have d₃ : D.slotEnd (d, t + 3) = (D.slotEnd (c, s + 1)).flip := by
    rw [← r₄, D.slotEnd_opposite, d₁]
  have d₂ : D.slotEnd (d, t + 2) = (D.slotEnd (c, s + 2)).flip := by
    rw [D.slotEnd_opposite, d₀]
  have d₂' : D.slotEnd (c, s + 2) = (D.slotEnd (d, t + 2)).flip := by
    rw [d₂, TangleEnd.flip_flip]
  -- the two corners joined along both sides are two strands
  have hu : (D.slotVertex c (s + 2)).slots =
      ([(c, s + 2), (c, s + 1), (c, s)] ++ [(c, s + 3)]) ++ [] := by
    simp [slotVertex, p₁, p₂, p₃]
  have hv : (D.slotVertex d (t + 1)).slots =
      D.codeEdges.partner (c, s + 3) :: [(d, t), (d, t + 3), (d, t + 2)] := by
    simp [slotVertex, codeEdges, h₂, r₅, r₄, r₆]
  let g := (D.slotVertex c (s + 2)).graft (D.slotVertex d (t + 1)) [(c, s + 2), (c, s + 1), (c, s)]
    (c, s + 3) (D.codeEdges.partner (c, s + 3)) [] [(d, t), (d, t + 3), (d, t + 2)] hu hv
    (D.codeEdges.flip _)
  have hg : g.slots =
      [(c, s + 2), (c, s + 1)] ++
        (c, s) :: D.codeEdges.partner (c, s) :: [(d, t + 3), (d, t + 2)] := by
    simp [g, Vertex.graft, Vertex.close, codeEdges, h₁]
  let V := Vertex.strand (c, s + 1) (d, t + 3) d₃
  let U := Vertex.strand (c, s + 2) (d, t + 2) d₂
  let U' := Vertex.strand (d, t + 2) (c, s + 2) d₂'
  have i : (g.close [(c, s + 2), (c, s + 1)] (c, s) (D.codeEdges.partner (c, s))
      [(d, t + 3), (d, t + 2)] hg (D.codeEdges.flip _)).cls =
      (V.beside U').cls := by
    have hW : (g.close [(c, s + 2), (c, s + 1)] (c, s) (D.codeEdges.partner (c, s))
        [(d, t + 3), (d, t + 2)] hg (D.codeEdges.flip _)).Iso
        (U.insert V [(c, s + 2)] [(d, t + 2)] rfl) := by
      refine ⟨rfl, ?_⟩
      have := (wordIsotopic_glue_bigon (D.slotEnd (c, s + 1)) (D.slotEnd (c, s + 2))
        (((s + 2 : Fin 4) : ℕ) % 2 == 0)).plain
      simpa [Vertex.close, Vertex.graft, Vertex.insert, g, U, V, Vertex.strand, slotVertex,
        slotWord, codeEdges, p₁, r₅, par s t hb.2.2.2, c₀, c₃, d₀, d₁, d₂, d₃, cupsWord, Slice.whisker]
        using this
    refine hW.cls_eq.trans ((Quotient.sound (Vertex.rot_turn (U.insert V [(c, s + 2)] [(d, t + 2)]
      rfl) [(c, s + 2)] [(c, s + 1), (d, t + 3), (d, t + 2)] rfl)).trans (Vertex.Iso.cls_eq ?_))
    exact (Vertex.Iso.of_eq rfl (by simp [Vertex.turn, Vertex.insert, V, Vertex.strand])).trans
      ((Vertex.turn_insert U V (c, s + 2) [] [(d, t + 2)] rfl rfl rfl).trans
      (((Vertex.turn_strand (c, s + 2) (d, t + 2) d₂ d₂').insert (Vertex.Iso.refl V) (A := [])
        (B := [(d, t + 2), (c, s + 2)]) rfl rfl).trans (Vertex.insert_front U' V rfl rfl)))
  have hG := codeState_isGood hP
  have hcs : D.codeState =
      (D.slotVertex c (s + 2)).cls ::ₘ (D.slotVertex d (t + 1)).cls ::ₘ D.restState {c, d} := by
    rw [D.codeState_eq {c, d}, ← D.cls_crossingVertex, ← D.cls_crossingVertex]
    simp [hcd]
  have hc₁ : Contract D.codeEdges (c, s + 3) D.codeState (g.cls ::ₘ D.restState {c, d}) := by
    rw [hcs]
    exact .join _ _ _ _ _ hu hv _
  have hc₂ : Contract D.codeEdges (c, s) (g.cls ::ₘ D.restState {c, d})
      ((V.beside U').cls ::ₘ D.restState {c, d}) := by
    rw [← i]
    exact .close _ _ _ hg _
  have hT := (hG.of_contract hc₁).of_contract hc₂
  obtain ⟨w₁, hw₁⟩ := hT.exists_value
  obtain ⟨w₂, hw₂, h₁₂⟩ := Value.split hT.nodup hw₁
  -- deleting the two strands
  have hS : ∀ z ∈ stateSlots (D.restState {c, d}), z.1 ≠ c ∧ z.1 ≠ d := fun z hz => by
    simpa using D.fst_notMem_of_mem_restState _ hz
  have hmem : ∀ x ∈ [(c, s + 1), (c, s + 2), (d, t + 2), (d, t + 3)],
      x ∉ stateSlots (D.restState {c, d}) := fun x hx hx' => by
    have := hS x hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp at this
  have hn : (stateSlots (D.restState {c, d})).Nodup := by
    have := hT.nodup
    rw [stateSlots_cons, Multiset.nodup_add] at this
    exact this.2.1
  have hn' : (stateSlots (U'.cls ::ₘ D.restState {c, d})).Nodup :=
    nodup_cons_strand d₂' (by simp [hcd.symm]) hn (hmem _ (by simp)) (hmem _ (by simp))
  have hv₁ := Value.delete_strand d₃ hn'
    (by simp [U', Vertex.strand, Ne.symm a₄, hcd, hmem (c, s + 1)])
    (by simp [U', Vertex.strand, b₆, hcd.symm, hmem (d, t + 3)]) hw₂
  have addLoop : ∀ {p q} (hh : D.slotEnd q = (D.slotEnd p).flip) (P : Prop) [Decidable P]
      (R : State D.slotEnd), (if P then (Vertex.loop p q hh).cls ::ₘ R else R) =
        R + (if P then {D.colour p} else 0 : Multiset κ).map
          fun k => (D.circleVertex k).cls := fun hh P _ R => by
    split_ifs
    · rw [D.cls_loop hh, Multiset.map_singleton, add_comm, Multiset.singleton_add]
    · rw [Multiset.map_zero, add_zero]
  rw [addLoop, Multiset.cons_add] at hv₁
  have hcirc : ∀ (R : State D.slotEnd) (M : Multiset κ),
      stateSlots (R + M.map fun k => (D.circleVertex k).cls) = stateSlots R := fun R M => by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons k M ih =>
      rw [Multiset.map_cons, Multiset.add_cons, stateSlots_cons, ih]
      simp [circleVertex]
  have hv₂ := Value.delete_strand d₂' (by rw [hcirc]; exact hn)
    (by rw [hcirc]; exact hmem _ (by simp)) (by rw [hcirc]; exact hmem _ (by simp)) hv₁
  rw [addLoop, add_assoc, ← Multiset.map_add] at hv₂
  have n₁ : ((d, t + 2) : Fin D.numCrossings × Fin 4) ≠ (c, s + 1) := by simp [hcd.symm]
  have n₂ : ((d, t + 2) : Fin D.numCrossings × Fin 4) ≠ (d, t + 3) := by simp [Ne.symm b₆]
  rw [Edges.bypass_apply _ d₃ n₁ n₂] at hv₂
  refine (hw.unique hP (.step _ hc₁ (.step _ hc₂ hw₁))).trans
    (h₁₂.trans (HasValue.unique hP' ?_ hw'))
  set S : Finset (Fin D.numCrossings) := {c, d} with hSdef
  have hedge : ∀ z, D.throughSetoid S z (D.edge z) := fun z => .rel _ _ (Or.inl rfl)
  have hpass : ∀ z : Fin D.numCrossings × Fin 4, z.1 ∈ S → D.throughSetoid S z (D.opposite z) :=
    fun z hz => .rel _ _ (Or.inr (by simp [UnorientedDiagram.passThrough, hz]))
  have hQ : D.throughSetoid S (c, s + 1) (d, t + 3) :=
    Setoid.trans' _ (Setoid.trans' _ (p₄ ▸ hpass (c, s + 1) (by simp [hSdef]))
      (h₂ ▸ hedge (c, s + 3))) (r₄ ▸ hpass (d, t + 1) (by simp [hSdef]))
  have hR : D.throughSetoid S (d, t + 2) (c, s + 2) :=
    Setoid.trans' _ (Setoid.symm' _ (Setoid.trans' _ (h₁ ▸ hedge (c, s))
      (hpass (d, t) (by simp [hSdef])))) (hpass (c, s) (by simp [hSdef]))
  refine HasValue.of_erasure hD
    (Edges.bypass_rel _ d₂' _ (Edges.bypass_rel _ d₃ _ hedge hQ) hR) ?_
    ((lostColours_bigon (κ := κ) he hb).symm ▸ hv₂)
  -- the edges at the bigon stay inside it
  have fix' : ∀ (G : Edges D.slotEnd) {p q : Fin D.numCrossings × Fin 4}
      (hh : D.slotEnd q = (D.slotEnd p).flip) {z}, z ≠ p → z ≠ q → G.partner z ≠ p →
      G.partner z ≠ q → (G.bypass p q hh).partner z = G.partner z :=
    fun G _ _ hh _ m₁ m₂ m₃ m₄ => by
    rw [G.bypass_apply hh m₁ m₂, if_neg m₃, if_neg m₄]
  rintro ⟨f, j⟩ hf
  rw [hSdef, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl
  · rcases cases4 s j with hj | hj | hj | hj <;> subst j
    · rw [fix' _ d₂', fix' _ d₃] <;> simp [fix' _ d₃, codeEdges, h₁, hSdef, hcd, hcd.symm,
        Ne.symm a₁, Ne.symm a₂, Ne.symm b₂, Ne.symm b₃]
    · rw [fix' _ d₂'] <;> simp [Edges.bypass_left, hSdef, hcd, hcd.symm, Ne.symm a₄, b₆]
    · rw [(congrArg _ (Edges.bypass_left _ d₂').symm).trans (Edges.partner_partner _ _)]
      simp [hSdef]
    · rw [fix' _ d₂', fix' _ d₃] <;> simp [fix' _ d₃, codeEdges, h₂, hSdef, hcd, hcd.symm,
        a₅, a₆, Ne.symm b₄, Ne.symm b₅]
  · rcases cases4 t j with hj | hj | hj | hj <;> subst j
    · rw [fix' _ d₂', fix' _ d₃] <;> simp [fix' _ d₃, codeEdges, h₃, hSdef, hcd, hcd.symm,
        Ne.symm a₁, Ne.symm a₂, Ne.symm b₂, Ne.symm b₃]
    · rw [fix' _ d₂', fix' _ d₃] <;> simp [fix' _ d₃, codeEdges, h₄, hSdef, hcd, hcd.symm,
        a₅, a₆, Ne.symm b₄, Ne.symm b₅]
    · simp [Edges.bypass_left, hSdef]
    · have hl : (D.codeEdges.bypass (c, s + 1) (f, t + 3) d₃).partner (f, t + 3) = (c, s + 1) :=
        ((congrArg _ (Edges.bypass_left _ d₃).symm).trans (Edges.partner_partner _ _))
      rw [fix' _ d₂'] <;> simp [hl, hSdef, hcd, hcd.symm, b₆, Ne.symm a₄]

end LinkDiagram

end Canon
