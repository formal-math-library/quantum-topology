import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.BoxSliding
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.KnotColours
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Cut
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Iso
import Canon.Other.Proofs.Lemmas.Knot.PlaneSum.Diagram

/-!
# The word of a connected sum

A diagram of a connected sum is spliced from diagrams of the summands. Contracting each summand
to one vertex with the cut edge shows that the closed word of the product of two long words is a
word of the sum, for some long words of the summands, hence for any of them.

## Main result

* `Canon.Knot.hasWord_connectedSum`
-/

namespace Canon

open SlicedTangle CodeValue

namespace SlicedTangle

variable {W W' Z Z' : CodeValue.Word}

/-- The long word of a word with two ends and a closed word beside it: the first end bent down. -/
def cutWord (W Z : CodeValue.Word) : CodeValue.Word :=
  Z.map (Slice.whisker · [downEnd] []) ++
    (W.map (Slice.whisker · [downEnd] []) ++ [⟨[], .cap downEnd, [downEnd]⟩])

theorem isPath_cutWord (hW : IsPath [] W [upEnd, downEnd]) (hZ : IsPath [] Z []) :
    IsPath [downEnd] (cutWord W Z) [downEnd] := by
  refine IsPath.append (t := [downEnd]) (by simpa using hZ.whisker [downEnd] []) ?_
  exact IsPath.append (t := [downEnd, upEnd, downEnd]) (by simpa using hW.whisker [downEnd] [])
    ⟨rfl, rfl⟩

/-- Bending the first end up again gives the word back. -/
theorem plainIsotopic_cup_cutWord (hW : IsPath [] W [upEnd, downEnd]) (hZ : IsPath [] Z []) :
    PlainIsotopic [] [upEnd, downEnd]
      (⟨[], .cup upEnd, []⟩ :: (cutWord W Z).map (Slice.whisker · [upEnd] [])) (Z ++ W) := by
  have pc : IsPath (Coupon := NoCoupon Unit) [] [⟨[], .cup upEnd, []⟩] [upEnd, downEnd] :=
    ⟨rfl, rfl⟩
  have pP : IsPath [] (Z ++ W) [upEnd, downEnd] := hZ.append hW
  have pz : IsPath (Coupon := NoCoupon Unit) [upEnd, downEnd, upEnd, downEnd]
      [⟨[upEnd], .cap downEnd, [downEnd]⟩] [upEnd, downEnd] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  have h₂ := ((wordIsotopic_comm pc pP []).cast (t' := [upEnd, downEnd, upEnd, downEnd]) rfl
    (by simp)).appendRight pz
  have h₃ := (wordIsotopic_cup_cap_right (Coupon := NoCoupon Unit) upEnd [] [downEnd]).appendLeft pP
  simp only [cutWord, List.map_cons, List.map_nil, List.map_append, List.map_map,
    Function.comp_def, Slice.whisker, List.append_nil, List.nil_append, List.cons_append,
    List.append_assoc, TangleEnd.flip, Bool.not_true] at h₂ h₃ ⊢
  rw [show (fun x : Slice Unit (NoCoupon Unit) => (⟨x.left, x.gen, x.right⟩ : Slice Unit
    (NoCoupon Unit))) = _root_.id from rfl, List.map_id, List.map_id] at h₂
  exact (h₂.trans h₃).plain

/-- Closed words may be exchanged. -/
theorem plainIsotopic_closed_comm (hW : IsPath [] W []) (hZ : IsPath [] Z []) :
    PlainIsotopic [] [] (W ++ Z) (Z ++ W) := by
  simpa using (wordIsotopic_comm hW hZ []).plain

theorem plainIsotopic_closeLong_cutWord (hW : IsPath [] W [upEnd, downEnd]) (hZ : IsPath [] Z []) :
    PlainIsotopic [] [] (W ++ ⟨[], .cap upEnd, []⟩ :: Z) (closeLong (cutWord W Z)) := by
  have pcap : IsPath (Coupon := NoCoupon Unit) [upEnd, downEnd] [⟨[], .cap upEnd, []⟩] [] :=
    ⟨rfl, rfl⟩
  have h₁ := (plainIsotopic_cup_cutWord hW hZ).append (.refl pcap)
  have h₂ := plainIsotopic_closed_comm hZ (hW.append pcap)
  simp only [closeLong, List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ ⊢
  exact (h₁.trans h₂).symm

theorem plainIsotopic_closeLong_cutWord_append (hW : IsPath [] W [upEnd, downEnd])
    (hW' : IsPath [] W' [upEnd, downEnd]) (hZ : IsPath [] Z []) (hZ' : IsPath [] Z' []) :
    PlainIsotopic [] []
      (W ++ (W'.map (Slice.whisker · [upEnd, downEnd] []) ++
        ⟨[upEnd], .cap downEnd, [downEnd]⟩ :: ⟨[], .cap upEnd, []⟩ :: (Z ++ Z')))
      (closeLong (cutWord W Z ++ cutWord W' Z')) := by
  have pZ' : IsPath [upEnd, downEnd] (Z'.map (Slice.whisker · [upEnd, downEnd] []))
      [upEnd, downEnd] := by simpa using hZ'.whisker [upEnd, downEnd] []
  have pQ : IsPath [upEnd, downEnd] (W'.map (Slice.whisker · [upEnd, downEnd] []) ++
      [⟨[upEnd], .cap downEnd, [downEnd]⟩, ⟨[], .cap upEnd, []⟩]) [] :=
    IsPath.append (t := [upEnd, downEnd, upEnd, downEnd])
      (by simpa using hW'.whisker [upEnd, downEnd] []) ⟨rfl, rfl, rfl⟩
  have h₁ := (plainIsotopic_cup_cutWord hW hZ).append (.refl (pZ'.append pQ))
  have h₂ := (PlainIsotopic.refl hZ).append
    (((wordIsotopic_comm hW hZ' []).plain.cast (t' := [upEnd, downEnd]) rfl (by simp)).append
      (.refl pQ))
  have h₃ := plainIsotopic_closed_comm (hZ.append hZ') (hW.append pQ)
  simp only [closeLong, cutWord, List.map_cons, List.map_nil, List.map_append, List.map_map,
    Function.comp_def, Slice.whisker, List.append_nil, List.nil_append, List.cons_append,
    List.append_assoc] at h₁ h₂ h₃ ⊢
  rw [show (fun x : Slice Unit (NoCoupon Unit) => (⟨x.left, x.gen, x.right⟩ : Slice Unit
    (NoCoupon Unit))) = _root_.id from rfl, List.map_id, List.map_id] at h₂
  exact (h₁.trans (h₂.trans h₃)).symm

end SlicedTangle

namespace LinkDiagram

variable {D D₁ D₂ : LinkDiagram}
  {e : Fin D₁.numCrossings ⊕ Fin D₂.numCrossings ≃ Fin D.numCrossings}
  {x₁ : Fin D₁.numCrossings × Fin 4} {x₂ : Fin D₂.numCrossings × Fin 4}

/-- A knot diagram with a slot has no free circle. -/
theorem numFreeCircles_eq_zero_of_knot (hK : D.numComponents = 1) (x : Fin D.numCrossings × Fin 4) :
    D.numFreeCircles = 0 := by
  have : 0 < numClassesUnder D.edge D.opposite :=
    Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  unfold UnorientedDiagram.numComponents at hK
  omega

/-- At one end of an edge the edge leaves its crossing. -/
theorem exists_upEnd (D : LinkDiagram) (x : Fin D.numCrossings × Fin 4) :
    ∃ a, (a = x ∨ a = D.edge x) ∧ D.slotEnd a = upEnd ∧ D.slotEnd (D.edge a) = downEnd := by
  have key : ∀ a, D.slotEnd a = upEnd → D.slotEnd (D.edge a) = downEnd := fun a h =>
    (D.codeEdges.flip a).trans (by rw [h]; rfl)
  cases h : D.isOutgoing x
  · have hy : D.slotEnd (D.edge x) = upEnd :=
      (D.codeEdges.flip x).trans (Prod.ext rfl (by simp [slotEnd, TangleEnd.flip, h]))
    exact ⟨_, Or.inr rfl, hy, key _ hy⟩
  · exact ⟨x, Or.inl rfl, Prod.ext rfl h, key _ (Prod.ext rfl h)⟩

/-- A knot diagram with a slot contracts to one vertex with the edge at the slot. -/
theorem exists_cut (hP : D.IsPlanar) (hK : D.numComponents = 1)
    (x : Fin D.numCrossings × Fin 4) :
    ∃ (a : Fin D.numCrossings × Fin 4) (v : Vertex D.slotEnd) (L : List (Vertex D.slotEnd)),
      (a = x ∨ a = D.edge x) ∧ D.slotEnd a = upEnd ∧ D.slotEnd (D.edge a) = downEnd ∧
      v.slots = [a, D.edge a] ∧ IsPath [] v.word [upEnd, downEnd] ∧ (∀ u ∈ L, u.slots = []) ∧
      ContractsAway D.codeEdges a
        (↑((List.finRange D.numCrossings).map fun c => (D.crossingVertex c).cls))
        (v.cls ::ₘ ↑(L.map Vertex.cls)) := by
  obtain ⟨a, ha, hup, hdown⟩ := D.exists_upEnd x
  have hmem : a ∈ stateSlots D.codeState := by
    rw [stateSlots_codeState]
    exact List.mem_flatMap.2 ⟨a.1, List.mem_finRange _,
      (D.perm_crossingSlots _).mem_iff.2 (List.mem_map.2 ⟨a.2, List.mem_finRange _, rfl⟩)⟩
  obtain ⟨v, R, hR, hv, hc⟩ := (codeState_isGood hP).exists_cut hmem
  obtain ⟨L, hL, rfl⟩ := exists_list_of_slots_eq_zero hR
  have hpath := v.isPath
  rw [hv] at hpath
  simp only [List.map_cons, List.map_nil, hup, show D.slotEnd (D.codeEdges.partner a) = downEnd
    from hdown] at hpath
  have hS : D.codeState =
      ↑((List.finRange D.numCrossings).map fun c => (D.crossingVertex c).cls) := by
    rw [codeState, circleColours_uncoloured, numFreeCircles_eq_zero_of_knot hK x]
    simp
  exact ⟨a, v, L, ha, hup, hdown, hv, hpath, hL, hS ▸ hc⟩

namespace IsSpliceVia

variable (h : IsSpliceVia D D₁ D₂ e x₁ x₂)
include h

theorem slotEnd₁ (x : Fin D₁.numCrossings × Fin 4) :
    D.slotEnd (spliceSlot₁ e x) = D₁.slotEnd x :=
  Prod.ext rfl (by simp [slotEnd, spliceSlot₁, isOutgoing, h.isPositive₁])

theorem slotEnd₂ (x : Fin D₂.numCrossings × Fin 4) :
    D.slotEnd (spliceSlot₂ e x) = D₂.slotEnd x :=
  Prod.ext rfl (by simp [slotEnd, spliceSlot₂, isOutgoing, h.isPositive₂])

/-- The crossings of a splice are those of its two parts. -/
theorem crossings_eq :
    (↑((List.finRange D.numCrossings).map fun c => (D.crossingVertex c).cls) :
        State D.slotEnd) =
      renameState (spliceSlot₁ e) h.slotEnd₁
          ↑((List.finRange D₁.numCrossings).map fun c => (D₁.crossingVertex c).cls) +
        renameState (spliceSlot₂ e) h.slotEnd₂
          ↑((List.finRange D₂.numCrossings).map fun c => (D₂.crossingVertex c).cls) := by
  have h₁ : ∀ c, renameClass (spliceSlot₁ e) h.slotEnd₁ (D₁.crossingVertex c).cls =
      (D.crossingVertex (e (.inl c))).cls := fun c => Quotient.sound (.of_iso (.of_eq
    (by cases hp : D₁.isPositive c <;>
      simp [Vertex.rename, crossingVertex, crossingSlots, spliceSlot₁, h.isPositive₁, hp])
    (by cases hp : D₁.isPositive c <;>
      simp [Vertex.rename, crossingVertex, leftColour, rightColour, h.isPositive₁, hp])))
  have h₂ : ∀ c, renameClass (spliceSlot₂ e) h.slotEnd₂ (D₂.crossingVertex c).cls =
      (D.crossingVertex (e (.inr c))).cls := fun c => Quotient.sound (.of_iso (.of_eq
    (by cases hp : D₂.isPositive c <;>
      simp [Vertex.rename, crossingVertex, crossingSlots, spliceSlot₂, h.isPositive₂, hp])
    (by cases hp : D₂.isPositive c <;>
      simp [Vertex.rename, crossingVertex, leftColour, rightColour, h.isPositive₂, hp])))
  simp only [renameState, Multiset.map_coe, List.map_map, Function.comp_def, h₁, h₂,
    Multiset.coe_add]
  refine Multiset.coe_eq_coe.2 ?_
  have hnd : (((List.finRange D₁.numCrossings).map fun c => e (.inl c)) ++
      (List.finRange D₂.numCrossings).map fun c => e (.inr c)).Nodup := by
    refine List.nodup_append.2 ⟨(List.nodup_finRange _).map (e.injective.comp Sum.inl_injective),
      (List.nodup_finRange _).map (e.injective.comp Sum.inr_injective), ?_⟩
    simp
  have hp : (List.finRange D.numCrossings).Perm
      (((List.finRange D₁.numCrossings).map fun c => e (.inl c)) ++
        (List.finRange D₂.numCrossings).map fun c => e (.inr c)) :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange _) hnd).2 fun c => by
      obtain ⟨s, rfl⟩ := e.surjective c
      cases s <;> simp
  simpa [Function.comp_def] using hp.map fun c => (D.crossingVertex c).cls

/-- At the upward ends of the cut edges the splice joins the one summand to the other. -/
theorem edge_upEnd {a₁ : Fin D₁.numCrossings × Fin 4} {a₂ : Fin D₂.numCrossings × Fin 4}
    (ha₁ : a₁ = x₁ ∨ a₁ = D₁.edge x₁) (ha₂ : a₂ = x₂ ∨ a₂ = D₂.edge x₂)
    (h₁ : D₁.slotEnd a₁ = upEnd) (h₁' : D₁.slotEnd (D₁.edge a₁) = downEnd)
    (h₂ : D₂.slotEnd a₂ = upEnd) (h₂' : D₂.slotEnd (D₂.edge a₂) = downEnd) :
    D.edge (spliceSlot₁ e a₁) = spliceSlot₂ e (D₂.edge a₂) ∧
      D.edge (spliceSlot₂ e a₂) = spliceSlot₁ e (D₁.edge a₁) := by
  have e₁ := h.edge₁
  have e₂ := h.edge₂
  have f₁ : D.slotEnd (D.edge (spliceSlot₁ e x₁)) = (D.slotEnd (spliceSlot₁ e x₁)).flip :=
    D.codeEdges.flip _
  rw [e₁, h.slotEnd₁, h.slotEnd₂] at f₁
  rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl
  · exact ⟨e₁, e₂⟩
  · rw [D₂.edge_edge] at h₂'
    rw [h₂, h₁] at f₁
    exact absurd f₁ (by decide)
  · rw [D₁.edge_edge] at h₁'
    rw [h₂', h₁'] at f₁
    exact absurd f₁ (by decide)
  · constructor
    · rw [D₂.edge_edge, ← e₂, D.edge_edge]
    · rw [D₁.edge_edge, ← e₁, D.edge_edge]

/-- A spliced knot diagram has the closed word of a product of long words, the closed words of
which are values of the two parts. -/
theorem exists_longWords (hP₁ : D₁.IsPlanar) (hP₂ : D₂.IsPlanar)
    (hK : D.numComponents = 1) (hK₁ : D₁.numComponents = 1) (hK₂ : D₂.numComponents = 1) :
    ∃ l₁ l₂ v₁ v₂ v : CodeValue.Word, IsPath [downEnd] l₁ [downEnd] ∧
      IsPath [downEnd] l₂ [downEnd] ∧ D₁.HasValue v₁ ∧ D₂.HasValue v₂ ∧ D.HasValue v ∧
      PlainIsotopic [] [] v₁ (closeLong l₁) ∧ PlainIsotopic [] [] v₂ (closeLong l₂) ∧
      PlainIsotopic [] [] v (closeLong (l₁ ++ l₂)) := by
  obtain ⟨a₁, u₁, L₁, ha₁, hup₁, hdown₁, hs₁, hW₁, hL₁, hc₁⟩ := exists_cut hP₁ hK₁ x₁
  obtain ⟨a₂, u₂, L₂, ha₂, hup₂, hdown₂, hs₂, hW₂, hL₂, hc₂⟩ := exists_cut hP₂ hK₂ x₂
  have hZ₁ : IsPath [] (L₁.flatMap Vertex.word) [] := isPath_flatMap_word hL₁
  have hZ₂ : IsPath [] (L₂.flatMap Vertex.word) [] := isPath_flatMap_word hL₂
  obtain ⟨he₁, he₂⟩ := h.edge_upEnd ha₁ ha₂ hup₁ hdown₁ hup₂ hdown₂
  have value : ∀ {E : LinkDiagram} {a : Fin E.numCrossings × Fin 4} {u : Vertex E.slotEnd}
      {L : List (Vertex E.slotEnd)}, E.numComponents = 1 → u.slots = [a, E.edge a] →
      E.slotEnd a = upEnd → (∀ v ∈ L, v.slots = []) →
      ContractsAway E.codeEdges a
        (↑((List.finRange E.numCrossings).map fun c => (E.crossingVertex c).cls))
        (u.cls ::ₘ ↑(L.map Vertex.cls)) →
      E.HasValue (u.word ++ ⟨[], .cap upEnd, []⟩ :: L.flatMap Vertex.word) := by
    intro E a u L hE hs hup hL hc
    rw [HasValue, codeState, circleColours_uncoloured, numFreeCircles_eq_zero_of_knot hE a]
    simp only [Multiset.replicate_zero, Multiset.map_zero, add_zero]
    refine hc.value (.step a (.close (G := E.codeEdges) u [] [] hs _) ?_)
    have := Value.done (G := E.codeEdges) (u.close [] a (E.codeEdges.partner a) [] hs
      (E.codeEdges.flip a) :: L) (List.forall_mem_cons.2 ⟨rfl, hL⟩)
    simpa [Vertex.close, hup] using this
  refine ⟨_, _, _, _, _, isPath_cutWord hW₁ hZ₁, isPath_cutWord hW₂ hZ₂,
    value hK₁ hs₁ hup₁ hL₁ hc₁, value hK₂ hs₂ hup₂ hL₂ hc₂, ?_,
    plainIsotopic_closeLong_cutWord hW₁ hZ₁, plainIsotopic_closeLong_cutWord hW₂ hZ₂,
    plainIsotopic_closeLong_cutWord_append hW₁ hW₂ hZ₁ hZ₂⟩
  -- the state of the splice, contracted part by part
  rw [HasValue, codeState, circleColours_uncoloured,
    numFreeCircles_eq_zero_of_knot hK (spliceSlot₁ e x₁)]
  simp only [Multiset.replicate_zero, Multiset.map_zero, add_zero]
  change Value _ (↑((List.finRange D.numCrossings).map fun c => (D.crossingVertex c).cls) :
    State D.slotEnd) _
  rw [h.crossings_eq]
  refine hc₁.rename (fun y hy hy' => ?_) _ ?_
  · have hx : ∀ z, z = x₁ ∨ z = D₁.edge x₁ → y ≠ z := by
      rintro z hz rfl
      rcases ha₁ with rfl | rfl <;> rcases hz with rfl | rfl
      exacts [hy rfl, hy' rfl, hy' (D₁.edge_edge _).symm, hy rfl]
    exact h.edge_of_ne₁ y (hx _ (Or.inl rfl)) (hx _ (Or.inr rfl))
  rw [add_comm]
  refine hc₂.rename (fun y hy hy' => ?_) _ ?_
  · have hx : ∀ z, z = x₂ ∨ z = D₂.edge x₂ → y ≠ z := by
      rintro z hz rfl
      rcases ha₂ with rfl | rfl <;> rcases hz with rfl | rfl
      exacts [hy rfl, hy' rfl, hy' (D₂.edge_edge _).symm, hy rfl]
    exact h.edge_of_ne₂ y (hx _ (Or.inl rfl)) (hx _ (Or.inr rfl))
  -- the two vertices with the cut edges are joined and closed
  set w₁ := u₁.rename (spliceSlot₁ e) h.slotEnd₁ with hw₁
  set w₂ := u₂.rename (spliceSlot₂ e) h.slotEnd₂ with hw₂
  set M₁ := L₁.map (Vertex.rename (spliceSlot₁ e) h.slotEnd₁) with hM₁
  set M₂ := L₂.map (Vertex.rename (spliceSlot₂ e) h.slotEnd₂) with hM₂
  have hb₁ : D.codeEdges.partner (spliceSlot₁ e (D₁.edge a₁)) = spliceSlot₂ e a₂ :=
    (congrArg D.edge he₂).symm.trans (D.edge_edge _)
  have hw₁s : w₁.slots =
      ([spliceSlot₁ e a₁] ++ [spliceSlot₁ e (D₁.edge a₁)]) ++ [] := by
    simp [hw₁, Vertex.rename, hs₁]
  have hw₂s : w₂.slots =
      D.codeEdges.partner (spliceSlot₁ e (D₁.edge a₁)) :: [spliceSlot₂ e (D₂.edge a₂)] := by
    simp [hw₂, Vertex.rename, hs₂, hb₁]
  set J := w₁.graft w₂ _ _ _ _ _ hw₁s hw₂s (D.codeEdges.flip _) with hJ
  have hJs : J.slots =
      [] ++ spliceSlot₁ e a₁ :: D.codeEdges.partner (spliceSlot₁ e a₁) :: [] := by
    simp [hJ, Vertex.graft, Vertex.close, show D.codeEdges.partner (spliceSlot₁ e a₁) =
      spliceSlot₂ e (D₂.edge a₂) from he₁]
  have hstate : renameState (spliceSlot₂ e) h.slotEnd₂ (u₂.cls ::ₘ ↑(L₂.map Vertex.cls)) +
      renameState (spliceSlot₁ e) h.slotEnd₁ (u₁.cls ::ₘ ↑(L₁.map Vertex.cls)) =
      w₁.cls ::ₘ w₂.cls ::ₘ ↑((M₁ ++ M₂).map Vertex.cls) := by
    have r : ∀ {Y : Type} {f : Y → End Unit} (φ : Y → Fin D.numCrossings × Fin 4)
        (hφ : ∀ y, D.slotEnd (φ y) = f y) (u : Vertex f) (L : List (Vertex f)),
        renameState φ hφ (u.cls ::ₘ ↑(L.map Vertex.cls)) =
          (u.rename φ hφ).cls ::ₘ ↑((L.map (Vertex.rename φ hφ)).map Vertex.cls) :=
      fun φ hφ u L => by
        simp only [renameState, Multiset.map_cons, Multiset.map_coe, List.map_map]
        rfl
    rw [r, r, ← hw₁, ← hw₂, ← hM₁, ← hM₂, List.map_append, ← Multiset.coe_add,
      Multiset.cons_add, Multiset.add_cons, add_comm (↑(M₂.map Vertex.cls) : State D.slotEnd),
      Multiset.cons_swap]
  rw [hstate]
  refine .step _ (.join w₁ w₂ _ _ _ hw₁s hw₂s _) (.step _ (.close J [] [] hJs _) ?_)
  have hM : ∀ v ∈ M₁ ++ M₂, v.slots = [] := fun v hv => by
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hv
      simp [Vertex.rename, hL₁ v' hv']
    · obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hv
      simp [Vertex.rename, hL₂ v' hv']
  have := Value.done (G := D.codeEdges) (J.close [] (spliceSlot₁ e a₁)
    (D.codeEdges.partner (spliceSlot₁ e a₁)) [] hJs (D.codeEdges.flip _) :: (M₁ ++ M₂))
    (List.forall_mem_cons.2 ⟨rfl, hM⟩)
  simpa [hJ, Vertex.graft, Vertex.close, Vertex.insert, hw₁, hw₂, hM₁, hM₂, Vertex.rename,
    List.flatMap_map, hs₂, h.slotEnd₁, h.slotEnd₂, hup₁, hdown₁, hdown₂] using this

end IsSpliceVia

end LinkDiagram

namespace Knot

variable {K₁ K₂ K : Knot} {l₁ l₂ : CodeValue.Word}

/-- A crossingless diagram of a knot gives it the closed word of the empty long word. -/
theorem hasWord_closeLong_nil {D : LinkDiagram} (hD : D.Represents K.1)
    (h0 : D.numCrossings = 0) : K.HasWord (closeLong []) := by
  have : IsEmpty (Fin D.numCrossings × Fin 4) := by rw [h0]; infer_instance
  have hf : D.numFreeCircles = 1 := by
    have h : D.numComponents = 1 := hD.numComponents_eq.trans K.2
    unfold UnorientedDiagram.numComponents numClassesUnder at h
    simpa using h
  refine hasWord_of_hasValue hD ?_ (.refl (isPath_closeLong rfl))
  have : D.codeState = ↑([D.circleVertex ()].map Vertex.cls) := by
    rw [LinkDiagram.codeState_uncoloured, hf]
    rw [List.eq_nil_of_length_eq_zero (l := List.finRange D.numCrossings) (by simp [h0])]
    rfl
  rw [LinkDiagram.HasValue, this]
  exact Value.done [D.circleVertex ()] (by simp [LinkDiagram.circleVertex])

/-- The closed word of the product of long words of two knots is a word of their connected sum. -/
theorem hasWord_connectedSum (h₁ : K₁.HasWord (closeLong l₁)) (h₂ : K₂.HasWord (closeLong l₂))
    (hl₁ : IsPath [downEnd] l₁ [downEnd]) (hl₂ : IsPath [downEnd] l₂ [downEnd])
    (h : Knot.IsConnectedSum K₁ K₂ K) : K.HasWord (closeLong (l₁ ++ l₂)) := by
  have c₁ := h₁.colourConnected
  have c₂ := h₂.colourConnected
  obtain ⟨D, D₁, D₂, hD₁, hD₂, hD, hs | ⟨h0, hi⟩ | ⟨h0, hi⟩⟩ :=
    exists_diagrams_of_isConnectedSum h
  · obtain ⟨e, x₁, x₂, hv⟩ := hs
    obtain ⟨m₁, m₂, v₁, v₂, v, hm₁, hm₂, hv₁, hv₂, hvv, i₁, i₂, i⟩ :=
      hv.exists_longWords hD₁.isPlanar hD₂.isPlanar (hD.numComponents_eq.trans K.2)
        (hD₁.numComponents_eq.trans K₁.2) (hD₂.numComponents_eq.trans K₂.2)
    have hw₁ := hasWord_of_hasValue hD₁ hv₁ i₁
    have hw₂ := hasWord_of_hasValue hD₂ hv₂ i₂
    refine hasWord_of_hasValue hD hvv (i.trans ?_)
    exact (((plainIsotopic_closeLong_append_right hl₁ hm₁ hl₂ c₁
        (h₁.plainIsotopic hw₁ (Link.isIsotopic_refl _))).trans
      ((plainIsotopic_closeLong_append_comm hm₁ hl₂ hw₁.colourConnected).trans
        ((plainIsotopic_closeLong_append_right hl₂ hm₂ hm₁ c₂
            (h₂.plainIsotopic hw₂ (Link.isIsotopic_refl _))).trans
          (plainIsotopic_closeLong_append_comm hm₂ hm₁ hw₂.colourConnected))))).symm
  · obtain ⟨v, hv⟩ := LinkDiagram.exists_hasValue (κ := Unit) hD₂.isPlanar
    have hK₂ := hasWord_of_hasValue hD₂ hv (.refl (Value.isPath hv))
    refine hasWord_of_hasValue hD (hv.of_isIso hi)
      ((hK₂.plainIsotopic h₂ (Link.isIsotopic_refl _)).trans ?_)
    simpa using (plainIsotopic_closeLong_append_right hl₁ (show IsPath [downEnd] [] [downEnd]
      from rfl) hl₂ c₁ (h₁.plainIsotopic (hasWord_closeLong_nil hD₁ h0)
        (Link.isIsotopic_refl _))).symm
  · obtain ⟨v, hv⟩ := LinkDiagram.exists_hasValue (κ := Unit) hD₁.isPlanar
    have hK₁ := hasWord_of_hasValue hD₁ hv (.refl (Value.isPath hv))
    refine hasWord_of_hasValue hD (hv.of_isIso hi)
      ((hK₁.plainIsotopic h₁ (Link.isIsotopic_refl _)).trans ?_)
    simpa using ((plainIsotopic_closeLong_append_comm hl₁ hl₂ c₁).trans
      (plainIsotopic_closeLong_append_right hl₂ (show IsPath [downEnd] [] [downEnd]
        from rfl) hl₁ c₂ (h₂.plainIsotopic (hasWord_closeLong_nil hD₂ h0)
          (Link.isIsotopic_refl _)))).symm

end Knot

end Canon
