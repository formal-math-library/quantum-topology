import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureState
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.CodePlanar
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Split
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Strand

/-!
# From the cut word to the closure diagram

The nested minima at the cut are strands side by side. Deleting them one position after the other
joins the edges over the cut and leaves one circle at each position that no letter touches, so
every value of the cut diagram is, up to isotopy, a value of the closure diagram.
-/

namespace Canon

open SlicedTangle CodeValue

namespace CodeValue

variable {κ X : Type} {e : X → End κ} {G : Edges e}

/-- A vertex with no slots and no slices may be left out of a state. -/
theorem Value.drop_nil {E : Vertex e} (hs : E.slots = []) (he : E.word = []) {R : State e}
    {w : Word κ} (hw : Value G (E.cls ::ₘ R) w) :
    ∃ w', Value G R w' ∧ PlainIsotopic [] [] w w' := by
  generalize hS : E.cls ::ₘ R = S at hw
  induction hw generalizing R with
  | done l hl =>
    have h₀ := stateSlots_done hl
    rw [← hS, stateSlots_cons, hs] at h₀
    obtain ⟨L, hL, rfl⟩ := exists_list_of_slots_eq_zero (R := R) (by simpa using h₀)
    refine ⟨_, .done L hL, ?_⟩
    have hv : Value G (E.cls ::ₘ ↑(L.map Vertex.cls)) ((E :: L).flatMap Vertex.word) :=
      .done (E :: L) (List.forall_mem_cons.2 ⟨hs, hL⟩)
    rw [hS] at hv
    simpa [he] using agree_of_slots_eq_zero (G := G) (stateSlots_done hl) _ _ (.done l hl) hv
  | @step x S T w hc hT ih =>
    subst hS
    rcases hc.of_cons with ⟨R', hR', rfl⟩ | ⟨y, v, S', -, hy, -⟩ | ⟨A, B, hAB⟩
    · obtain ⟨w', h₁, h₂⟩ := ih rfl
      exact ⟨w', .step x hR' h₁, h₂⟩
    · simp [hs] at hy
    · simpa [hs] using hAB.perm.length_eq

end CodeValue

namespace BraidWord

variable {n : ℕ} (w : BraidWord n)

/-- The nested minima on the cut ends of the positions in a list. -/
def nest (ps : List (Fin n)) : Vertex w.cutEnd where
  slots := ps.map (fun p => .inr (p, false)) ++ ps.reverse.map fun p => .inr (p, true)
  word := cupsWord (List.replicate ps.length ((), false))
  isPath := by
    have h := isPath_cupsWord (Coupon := NoCoupon Unit)
      (List.replicate ps.length ((((), false)) : CodeValue.End))
    simpa [cutEnd, Function.comp_def, List.map_const', dualEnds, TangleEnd.flip,
      List.reverse_replicate] using h

theorem nest_finRange : w.nest (List.finRange n) = w.cutVertex := by
  simp [nest, cutVertex]

theorem cutEnd_false (p : Fin n) :
    w.cutEnd (.inr (p, false)) = (w.cutEnd (.inr (p, true))).flip :=
  rfl

theorem cutEnd_true (p : Fin n) :
    w.cutEnd (.inr (p, true)) = (w.cutEnd (.inr (p, false))).flip :=
  rfl

/-- The strand at the cut in one position. -/
def cutStrand (p : Fin n) : Vertex w.cutEnd :=
  .strand (.inr (p, true)) (.inr (p, false)) (w.cutEnd_false p)

/-- The outermost minimum of a nest stands beside the others, once turned. -/
theorem cls_nest_cons (p : Fin n) (ps : List (Fin n)) :
    (w.nest (p :: ps)).cls = ((w.cutStrand p).beside (w.nest ps)).cls := by
  let pf : w.CutSlot := .inr (p, false)
  let pt : w.CutSlot := .inr (p, true)
  let u : Vertex w.cutEnd := .strand pf pt (w.cutEnd_true p)
  have hu : u.slots = [pf] ++ [pt] := rfl
  have h₁ : (w.nest (p :: ps)).Iso (u.insert (w.nest ps) [pf] [pt] hu) :=
    .of_eq (by simp [nest, Vertex.insert, u, Vertex.strand, pf, pt])
      (by simp [nest, Vertex.insert, u, Vertex.strand, pf, cutEnd, List.replicate_succ, cupsWord,
        Slice.whisker, TangleEnd.flip, pt])
  have h₂ := Vertex.turn_insert u (w.nest ps) pf [] [pt] (by simp [hu])
    (by simp [Vertex.insert]) (by simp [Vertex.turn])
  have h₃ := (Vertex.turn_strand pf pt (w.cutEnd_true p) (w.cutEnd_false p)).insert
    (Vertex.Iso.refl (w.nest ps)) (A := []) (B := [pt, pf]) rfl rfl
  have h₄ := Vertex.insert_front (w.cutStrand p) (w.nest ps) rfl (List.append_nil _).symm
  refine h₁.cls_eq.trans ((Quotient.sound (Vertex.rot_turn _ [pf] ((w.nest ps).slots ++ [pt])
    (by simp [Vertex.insert]))).trans ((h₂.trans ?_).cls_eq.trans (Vertex.cls_beside_comm _ _)))
  exact h₃.trans h₄

theorem slots_cutStrand (p : Fin n) :
    (w.cutStrand p).slots = [.inr (p, true), .inr (p, false)] :=
  rfl

/-- The strands at the cut in the positions of a list. -/
def strands (ps : List (Fin n)) : State w.cutEnd := ↑(ps.map fun p => (w.cutStrand p).cls)

theorem strands_cons (p : Fin n) (ps : List (Fin n)) :
    w.strands (p :: ps) = (w.cutStrand p).cls ::ₘ w.strands ps :=
  rfl

theorem mem_stateSlots_strands {x : w.CutSlot} {ps : List (Fin n)} :
    x ∈ stateSlots (w.strands ps) → ∃ p ∈ ps, ∃ b, x = .inr (p, b) := by
  intro hx
  obtain ⟨v, hv, hxv⟩ := mem_stateSlots.1 hx
  obtain ⟨p, hp, hpv⟩ := List.mem_map.1 (Multiset.mem_coe.1 hv)
  have := mem_classSlots.2 hxv
  rw [← hpv, mem_classSlots, slots_cutStrand] at this
  rcases List.mem_pair.1 this with rfl | rfl <;> exact ⟨p, hp, _, rfl⟩

/-- No slot of the state is at the cut. -/
def AvoidsCut (R : State w.cutEnd) : Prop :=
  (stateSlots R).Nodup ∧ ∀ x ∈ stateSlots R, ∃ y, x = Sum.inl y

variable {w}

theorem AvoidsCut.nodup_strands {R : State w.cutEnd} (hR : w.AvoidsCut R) :
    ∀ {ps : List (Fin n)}, ps.Nodup → (stateSlots (w.strands ps + R)).Nodup
  | [], _ => by simpa [strands] using hR.1
  | p :: ps, hps => by
    rw [strands_cons, Multiset.cons_add]
    have hout : ∀ b, Sum.inr (p, b) ∉ stateSlots (w.strands ps + R) := fun b hb => by
      rw [stateSlots, Multiset.add_bind, Multiset.mem_add] at hb
      rcases hb with hb | hb
      · obtain ⟨q, hq, c, hc⟩ := w.mem_stateSlots_strands hb
        exact (List.nodup_cons.1 hps).1 (by cases hc; exact hq)
      · obtain ⟨y, hy⟩ := hR.2 _ hb
        exact Sum.inr_ne_inl hy
    exact nodup_cons_strand _ (by simp) (hR.nodup_strands (List.nodup_cons.1 hps).2) (hout _)
      (hout _)

theorem stateSlots_nest_cons (p : Fin n) (ps : List (Fin n)) (R : State w.cutEnd) :
    stateSlots (((w.cutStrand p).beside (w.nest ps)).cls ::ₘ R) =
      stateSlots ((w.nest ps).cls ::ₘ (w.cutStrand p).cls ::ₘ R) := by
  simp [Vertex.slots_beside, ← Multiset.coe_add, add_left_comm, add_assoc]

theorem stateSlots_nest (ps : List (Fin n)) (R : State w.cutEnd) :
    stateSlots ((w.nest ps).cls ::ₘ R) = stateSlots (w.strands ps + R) := by
  induction ps generalizing R with
  | nil => simp [nest, strands]
  | cons p ps ih =>
    rw [cls_nest_cons, stateSlots_nest_cons, ih, strands_cons, Multiset.cons_add,
      Multiset.add_cons]

/-- A value of a nest is a value of its strands side by side. -/
theorem exists_value_strands {G : Edges w.cutEnd} : ∀ (ps : List (Fin n)) (R : State w.cutEnd)
    (v : Word), (stateSlots (w.strands ps + R)).Nodup → Value G ((w.nest ps).cls ::ₘ R) v →
    ∃ v', Value G (w.strands ps + R) v' ∧ PlainIsotopic [] [] v v'
  | [], R, v, _, h => by simpa [strands] using h.drop_nil (E := w.nest []) rfl rfl
  | p :: ps, R, v, hn, h => by
    rw [cls_nest_cons] at h
    rw [← stateSlots_nest, cls_nest_cons] at hn
    obtain ⟨v₁, h₁, i₁⟩ := h.split hn
    rw [Multiset.cons_swap] at h₁
    rw [stateSlots_nest_cons, stateSlots_nest] at hn
    obtain ⟨v₂, h₂, i₂⟩ := exists_value_strands ps _ v₁ hn h₁
    refine ⟨v₂, ?_, i₁.trans i₂⟩
    rwa [strands_cons, Multiset.cons_add, ← Multiset.add_cons]

/-- An end at the cut leads to a crossing or to the other end at its position. -/
theorem cutEdge_inr (p : Fin n) (b : Bool) :
    (∃ y, w.cutEdge (.inr (p, b)) = .inl y) ∨ w.cutEdge (.inr (p, b)) = .inr (p, !b) := by
  cases b
  · cases h : (w.touching p).getLast? <;> simp [cutEdge, h]
  · cases h : (w.touching p).head? <;> simp [cutEdge, h]

theorem cutEdge_inl_eq {x y : Fin w.length × Fin 4} (h : w.cutEdge (.inl x) = .inl y) :
    y = w.closureEdge x := by
  simp only [cutEdge] at h
  split_ifs at h
  all_goals exact (Sum.inl.inj h).symm

/-- An edge over the cut joins the crossings that the closure joins. -/
theorem cutEdge_inr_not {x : Fin w.length × Fin 4} {p : Fin n} {b : Bool}
    (h : w.cutEdge (.inl x) = .inr (p, b)) :
    w.cutEdge (.inr (p, !b)) = .inl (w.closureEdge x) := by
  simp only [cutEdge] at h
  split_ifs at h with ho hl hh <;> simp only [Sum.inr.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  · have h' := w.nextCrossing_eq_head_iff.2 hl
    simp [cutEdge, h', closureEdge_eq, ho]
  · have h' := (w.nextCrossing_eq_head_iff (p := w.slotPos x)
      (c := (w.nextCrossing (w.slotPos x)).symm x.1)).1 (by simpa using hh)
    simp [cutEdge, h', closureEdge_eq, ho]

/-- The edge at a slot of a crossing when the cut ends of the positions in `s` are deleted. -/
def edgeAfter (s : Finset (Fin n)) (x : Fin w.length × Fin 4) : w.CutSlot :=
  match w.cutEdge (.inl x) with
  | .inr (p, b) => if p ∈ s then .inl (w.closureEdge x) else .inr (p, b)
  | .inl y => .inl y

/-- The edges are those of the cut diagram with the positions in `s` deleted. -/
def IsCutAfter (G : Edges w.cutEnd) (s : Finset (Fin n)) : Prop :=
  (∀ x, G.partner (.inl x) = edgeAfter s x) ∧
    ∀ p ∉ s, ∀ b, G.partner (.inr (p, b)) = w.cutEdge (.inr (p, b))

theorem isCutAfter_cutEdges : IsCutAfter w.cutEdges ∅ := by
  refine ⟨fun x => ?_, fun _ _ _ => rfl⟩
  show w.cutEdge (.inl x) = edgeAfter ∅ x
  unfold edgeAfter
  split <;> simp_all

theorem IsCutAfter.bypass {G : Edges w.cutEnd} {s : Finset (Fin n)} (hG : IsCutAfter G s)
    {p : Fin n} (hp : p ∉ s) :
    IsCutAfter (G.bypass (.inr (p, true)) (.inr (p, false)) (w.cutEnd_false p))
      (insert p s) := by
  have hpt := hG.2 p hp true
  have hpf := hG.2 p hp false
  refine ⟨fun x => ?_, fun q hq b => ?_⟩
  · rw [G.bypass_apply _ Sum.inl_ne_inr Sum.inl_ne_inr, hG.1, hpt, hpf]
    rcases hx : w.cutEdge (.inl x) with y | ⟨q, b⟩
    · simp [edgeAfter, hx]
    rcases eq_or_ne q p with rfl | hqp
    · have := cutEdge_inr_not hx
      cases b <;> simp_all [edgeAfter]
    · by_cases hq : q ∈ s <;> simp [edgeAfter, hx, hq, hqp]
  · simp only [Finset.mem_insert, not_or] at hq
    rw [G.bypass_apply _ (by simp [hq.1]) (by simp [hq.1]), hG.2 q hq.2 b]
    rcases cutEdge_inr (w := w) q b with ⟨y, hy⟩ | hy <;> simp [hy, hq.1]

variable (w) in
/-- The vertex of a circle without crossings. -/
def cutCircle : Vertex w.cutEnd :=
  (w.closureDiagram.circleVertex ()).rename (e := w.cutEnd) Sum.inl fun _ => rfl

theorem AvoidsCut.cons_cutCircle {R : State w.cutEnd} (hR : w.AvoidsCut R) :
    w.AvoidsCut (w.cutCircle.cls ::ₘ R) := by
  have h : stateSlots (w.cutCircle.cls ::ₘ R) = stateSlots R :=
    (stateSlots_cons _ _).trans (zero_add _)
  rwa [AvoidsCut, h]

theorem cls_loop_cutStrand (p : Fin n) :
    (Vertex.loop (e := w.cutEnd) (.inr (p, true)) (.inr (p, false))
      (w.cutEnd_false p)).cls = w.cutCircle.cls :=
  (Vertex.Iso.of_eq rfl rfl).cls_eq

theorem partner_eq_iff_untouched {G : Edges w.cutEnd} {s : Finset (Fin n)} (hG : IsCutAfter G s)
    {p : Fin n} (hp : p ∉ s) :
    G.partner (.inr (p, true)) = .inr (p, false) ↔ ∀ c, ¬ w.Touches c p := by
  rw [hG.2 p hp true]
  cases h : (w.touching p).head? with
  | none =>
    simp only [cutEdge, h, Option.elim_none, true_iff]
    intro c hc
    rw [List.head?_eq_none_iff] at h
    exact absurd (w.mem_touching.2 hc) (by simp [h])
  | some c =>
    simp only [cutEdge, h, Option.elim_some, Function.comp_apply, reduceCtorEq, false_iff,
      not_forall, not_not]
    exact ⟨c, w.mem_touching.1 (List.mem_of_head? h)⟩

/-- Deleting the strands joins the edges over the cut and leaves the free circles. -/
theorem exists_value_delete : ∀ (ps : List (Fin n)) (G : Edges w.cutEnd) (s : Finset (Fin n))
    (R : State w.cutEnd) (v : Word), ps.Nodup → (∀ p ∈ ps, p ∉ s) → IsCutAfter G s →
    w.AvoidsCut R → Value G (w.strands ps + R) v →
    ∃ G', IsCutAfter G' (s ∪ ps.toFinset) ∧ Value G'
      (R + Multiset.replicate (ps.countP fun p => ∀ c, ¬ w.Touches c p)
        w.cutCircle.cls) v
  | [], G, s, R, v, _, _, hG, _, h => ⟨G, by simpa using hG, by simpa [strands] using h⟩
  | p :: ps, G, s, R, v, hps, hs, hG, hR, h => by
    have hp := hs p List.mem_cons_self
    have hn := hR.nodup_strands hps
    rw [strands_cons, Multiset.cons_add] at h hn
    simp only [stateSlots_cons, slots_cutStrand, ← Multiset.cons_coe, Multiset.cons_add,
      Multiset.coe_nil, zero_add, Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn
    have h' := Value.delete_strand (w.cutEnd_false p) hn.2.2 hn.1.2 hn.2.1 h
    obtain ⟨hp', hps'⟩ := List.nodup_cons.1 hps
    have hs' : ∀ q ∈ ps, q ∉ insert p s := fun q hq => by
      simpa [ne_of_mem_of_not_mem hq hp'] using hs q (List.mem_cons_of_mem _ hq)
    rw [cls_loop_cutStrand] at h'
    have hset : s ∪ (p :: ps).toFinset = insert p s ∪ ps.toFinset := by
      ext; simp
    rw [hset, List.countP_cons]
    by_cases hu : ∀ c, ¬ w.Touches c p
    · rw [if_pos ((partner_eq_iff_untouched hG hp).2 hu), ← Multiset.add_cons] at h'
      obtain ⟨G', hG', hv⟩ := exists_value_delete ps _ _ _ v hps' hs' (hG.bypass hp)
        hR.cons_cutCircle h'
      refine ⟨G', hG', ?_⟩
      rw [if_pos (by simpa using hu), Multiset.replicate_succ, Multiset.add_cons,
        ← Multiset.cons_add]
      exact hv
    · rw [if_neg (mt (partner_eq_iff_untouched hG hp).1 hu)] at h'
      obtain ⟨G', hG', hv⟩ := exists_value_delete ps _ _ R v hps' hs' (hG.bypass hp) hR h'
      refine ⟨G', hG', ?_⟩
      rw [if_neg (by simpa using hu), Nat.add_zero]
      exact hv

theorem avoidsCut_cutCrossings : w.AvoidsCut w.cutCrossings := by
  have h : stateSlots w.cutCrossings ≤
      stateSlots (renameState (e := w.cutEnd) (f := w.closureDiagram.slotEnd) Sum.inl (fun _ => rfl)
        w.closureDiagram.codeState) := by
    rw [w.renameState_codeState, stateSlots, stateSlots, Multiset.add_bind]
    exact Multiset.le_add_right _ _
  replace h := h.trans_eq (stateSlots_renameState _ _ _)
  refine ⟨Multiset.nodup_of_le h
    ((LinkDiagram.nodup_stateSlots_codeState _).map Sum.inl_injective), fun x hx => ?_⟩
  obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le h hx)
  exact ⟨y, rfl⟩

variable (w)

/-- A value of the cut diagram is, up to isotopy, a value of the closure diagram. -/
theorem hasValue_of_cutState {v : Word} (h : CodeValue.Value w.cutEdges w.cutState v) :
    ∃ v', w.closureDiagram.HasValue v' ∧ SlicedTangle.PlainIsotopic [] [] v v' := by
  rw [cutState, ← nest_finRange] at h
  obtain ⟨v', h', i⟩ := exists_value_strands _ _ v
    (avoidsCut_cutCrossings.nodup_strands (List.nodup_finRange n)) h
  obtain ⟨G, hG, hv⟩ := exists_value_delete (List.finRange n) w.cutEdges ∅ w.cutCrossings v'
    (List.nodup_finRange n) (by simp) isCutAfter_cutEdges avoidsCut_cutCrossings h'
  refine ⟨v', Value.of_rename (e := w.cutEnd) (f := w.closureDiagram.slotEnd) Sum.inl
    (fun _ => rfl) (G' := w.closureDiagram.codeEdges) Sum.inl_injective (fun x => ?_) hv _ ?_, i⟩
  · refine (hG.1 x).trans ?_
    show edgeAfter _ x = Sum.inl (w.closureEdge x)
    rcases hx : w.cutEdge (.inl x) with y | ⟨p, b⟩
    · simp [edgeAfter, hx, cutEdge_inl_eq hx]
    · simp [edgeAfter, hx]
  · rw [w.renameState_codeState]
    refine congrArg (w.cutCrossings + ·) (congrArg (Multiset.replicate · _) ?_)
    show (Finset.univ.filter fun p => ∀ c, ¬ w.Touches c p).card = _
    rw [List.countP_eq_length_filter, Finset.card_def]
    rfl

end BraidWord

end Canon
