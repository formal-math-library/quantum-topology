import Canon.Other.Proofs.Lemmas.Knot.CodeValue.CodePlanar
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Rename
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Strand
import Canon.Other.Proofs.Lemmas.Knot.Erasure

/-!
# Values of erased codes

When crossings are erased, a state with the surviving crossings, edges that run straight through
the erased ones and one circle for each circle that is lost has the values of the smaller code.
-/

namespace Canon

namespace UnorientedDiagram.IsErasure

variable {D D' : UnorientedDiagram} {S : Finset (Fin D.numCrossings)}
  {e : Fin D'.numCrossings → Fin D.numCrossings} {x₀ x₁ : Fin D.numCrossings × Fin 4}

theorem iff_of_closed (P : Fin D.numCrossings × Fin 4 → Prop)
    (hf : ∀ x, P x → P (D.edge x)) (ho : ∀ x, P x → P (D.opposite x))
    {a b : Fin D.numCrossings × Fin 4} (hab : D.throughSetoid S a b) : P a ↔ P b := by
  induction hab with
  | rel a b r =>
    rcases r with rfl | rfl
    · exact ⟨hf a, fun hb => D.edge_edge a ▸ hf _ hb⟩
    · unfold passThrough
      split_ifs
      · exact ⟨ho a, fun hb => D.opposite_involutive a ▸ ho _ hb⟩
      · exact .rfl
  | refl => exact .rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem notMem_class_of_closed (h : D.IsErasure S D' e)
    (P : Fin D.numCrossings × Fin 4 → Prop) (hS : ∀ x, P x → x.1 ∈ S)
    (hf : ∀ x, P x → P (D.edge x)) (ho : ∀ x, P x → P (D.opposite x)) (h₀ : P x₀)
    (y : Fin D'.numCrossings × Fin 4) : ¬ D.throughSetoid S x₀ (Prod.map e id y) :=
  fun hy => h.apply_not_mem y.1 (hS _ ((iff_of_closed P hf ho hy).1 h₀))

theorem related_or_kept (h : D.IsErasure S D' e) (T : Fin D.numCrossings × Fin 4 → Prop)
    (H : ∀ x, x.1 ∈ S → T x ∨ ∃ y, D.throughSetoid S x (Prod.map e id y))
    {q : Quotient (D.throughSetoid S)} (hq : ∀ y, q ≠ Quotient.mk _ (Prod.map e id y)) :
    ∃ x, T x ∧ Quotient.mk _ x = q := by
  induction q using Quotient.inductionOn with | _ x => ?_
  by_cases hx : x.1 ∈ S
  · exact ⟨x, (H x hx).resolve_right fun ⟨y, hy⟩ => hq y (Quotient.sound hy), rfl⟩
  · obtain ⟨y, hy⟩ := (h.mem_range_map x).2 hx
    exact absurd (by rw [hy]) (hq y)

end UnorientedDiagram.IsErasure

namespace CodeValue

variable {κ X : Type} [DecidableEq X] {e : X → End κ}

/-- Joining up edges stays inside the classes of a relation that holds along the edges and from
one end of the strand to the other. -/
theorem Edges.bypass_rel (G : Edges e) {p q : X} (h : e q = (e p).flip) (r : Setoid X)
    (hG : ∀ z, r z (G.partner z)) (hpq : r p q) (z : X) : r z ((G.bypass p q h).partner z) := by
  have hs : ∀ z, r z (Equiv.swap q (G.partner p) z) := fun z => by
    rw [Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · exact h₁ ▸ r.trans' (r.symm' hpq) (hG p)
    · exact h₂ ▸ r.trans' (r.symm' (hG p)) hpq
    · exact r.refl' z
  exact r.trans' (hs z) (r.trans' (hG _) (hs _))

end CodeValue

namespace LinkDiagram

open CodeValue SlicedTangle

variable (D : LinkDiagram) {κ : Type} [D.Colouring κ] (S : Finset (Fin D.numCrossings))

/-- The colour is constant along runs through erased crossings. -/
theorem colour_eq_of_through {a b : Fin D.numCrossings × Fin 4} (h : D.throughSetoid S a b) :
    D.colour a = D.colour b := by
  induction h with
  | rel a b r =>
    rcases r with rfl | rfl
    · exact (D.colour_edge a).symm
    · unfold UnorientedDiagram.passThrough
      split_ifs
      exacts [(D.colour_opposite a.1 a.2).symm, rfl]
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- The classes of erased slots that never reach a surviving crossing. -/
abbrev LostClass {n : ℕ} (e : Fin n → Fin D.numCrossings) : Type :=
  {q : Quotient (D.throughSetoid S) // ∀ y, q ≠ Quotient.mk _ (Prod.map e id y)}

/-- The colours of the circles that lose all their crossings when `S` is erased. -/
noncomputable def lostColours {n : ℕ} (e : Fin n → Fin D.numCrossings) : Multiset κ :=
  letI := Fintype.ofFinite (D.LostClass S e)
  Finset.univ.val.map fun q : D.LostClass S e =>
    q.1.lift D.colour fun _ _ h => D.colour_eq_of_through S h

section Lost

open UnorientedDiagram.IsErasure (related_or_kept)

variable {D S} {D' : UnorientedDiagram} {e : Fin D'.numCrossings → Fin D.numCrossings}
  {x₀ x₁ : Fin D.numCrossings × Fin 4}

theorem card_lostColours (h : D.IsErasure S D' e) :
    D'.numFreeCircles = D.numFreeCircles + Multiset.card (D.lostColours S e) := by
  let := Fintype.ofFinite (D.LostClass S e)
  rw [h.numFreeCircles_eq, lostColours, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  rfl

/-- No circle is lost when every erased slot runs on to a surviving one. -/
theorem lostColours_eq_zero (h : D.IsErasure S D' e)
    (H : ∀ x, x.1 ∈ S → ∃ y, D.throughSetoid S x (Prod.map e id y)) :
    D.lostColours S e = 0 := by
  have : IsEmpty (D.LostClass S e) := ⟨fun ⟨q, hq⟩ => (related_or_kept h (fun _ => False)
    (fun x hx => Or.inr (H x hx)) hq).elim fun _ hx => hx.1⟩
  simp [lostColours]

/-- One circle is lost when the erased slots that never reach a surviving one form one class. -/
theorem lostColours_eq_singleton (h : D.IsErasure S D' e)
    (hx₀ : ∀ y, ¬ D.throughSetoid S x₀ (Prod.map e id y))
    (H : ∀ x, x.1 ∈ S → D.throughSetoid S x x₀ ∨ ∃ y, D.throughSetoid S x (Prod.map e id y)) :
    D.lostColours S e = {D.colour x₀} := by
  classical
  let := Fintype.ofFinite (D.LostClass S e)
  let q₀ : D.LostClass S e := ⟨Quotient.mk _ x₀, fun y hy => hx₀ y (Quotient.exact hy)⟩
  have hu : (Finset.univ : Finset (D.LostClass S e)) = {q₀} := by
    refine (Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun ⟨q, hq⟩ _ => ?_⟩)
    obtain ⟨x, hx, rfl⟩ := related_or_kept h _ H hq
    exact Subtype.ext (Quotient.sound hx)
  rw [lostColours, hu]
  rfl

/-- Two circles are lost when the erased slots that never reach a surviving one form two
classes. -/
theorem lostColours_eq_pair (h : D.IsErasure S D' e) (hne : ¬ D.throughSetoid S x₀ x₁)
    (hx₀ : ∀ y, ¬ D.throughSetoid S x₀ (Prod.map e id y))
    (hx₁ : ∀ y, ¬ D.throughSetoid S x₁ (Prod.map e id y))
    (H : ∀ x, x.1 ∈ S → D.throughSetoid S x x₀ ∨ D.throughSetoid S x x₁) :
    D.lostColours S e = {D.colour x₀} + {D.colour x₁} := by
  classical
  let := Fintype.ofFinite (D.LostClass S e)
  let q₀ : D.LostClass S e := ⟨Quotient.mk _ x₀, fun y hy => hx₀ y (Quotient.exact hy)⟩
  let q₁ : D.LostClass S e := ⟨Quotient.mk _ x₁, fun y hy => hx₁ y (Quotient.exact hy)⟩
  have hq : q₀ ≠ q₁ := fun he => hne (Quotient.exact (congrArg Subtype.val he))
  have hu : (Finset.univ : Finset (D.LostClass S e)).val = {q₀} + {q₁} := by
    refine (Multiset.Nodup.ext Finset.univ.nodup (by simp [hq])).2 fun q => ?_
    obtain ⟨x, hx, hxq⟩ := related_or_kept h _ (fun x hx => Or.inl (H x hx)) q.2
    simp only [Finset.mem_val, Finset.mem_univ, true_iff, Multiset.singleton_add, Multiset.mem_cons,
      Multiset.mem_singleton]
    exact hx.imp (fun hx => Subtype.ext (hxq ▸ Quotient.sound hx))
      fun hx => Subtype.ext (hxq ▸ Quotient.sound hx)
  rw [lostColours, hu, Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton]
  rfl

end Lost

/-- `D'` is `D` with the crossings in `S` erased, keeping the signs and the colours, and with the
lost circles as free circles of their colours. -/
structure IsColouredErasure (D' : LinkDiagram) [D'.Colouring κ]
    (e : Fin D'.numCrossings → Fin D.numCrossings) : Prop where
  isErasure : D.IsErasure S D'.toUnorientedDiagram e
  isPositive : ∀ x, D'.isPositive x = D.isPositive (e x)
  colour : ∀ x, D'.colour x = D.colour (Prod.map e id x)
  circleColours : D'.circleColours = D.circleColours + D.lostColours S e

/-- An erasure of an uncoloured code keeps the colours. -/
theorem IsColouredErasure.uncoloured {D D' : LinkDiagram} {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings}
    (h : D.IsErasure S D'.toUnorientedDiagram e)
    (hp : ∀ x, D'.isPositive x = D.isPositive (e x)) : D.IsColouredErasure S D' e :=
  ⟨h, hp, fun _ => rfl, by
    rw [circleColours_uncoloured, circleColours_uncoloured,
      (Multiset.eq_replicate_card (a := ())).2 fun (b : Unit) (_ : b ∈ D.lostColours S e) => rfl,
      ← Multiset.replicate_add, card_lostColours (κ := Unit) h]⟩

/-- The state of the crossings outside `S` and the free circles. -/
def restState : State D.slotEnd :=
  Sᶜ.val.map (fun c => (D.crossingVertex c).cls) +
    D.circleColours.map fun k => (D.circleVertex k).cls

theorem codeState_eq :
    D.codeState = S.val.map (fun c => (D.crossingVertex c).cls) + D.restState S := by
  have hu : S.val + Sᶜ.val = (Finset.univ : Finset (Fin D.numCrossings)).val := by
    rw [← Finset.disjUnion_val _ _ disjoint_compl_right, Finset.disjUnion_eq_union,
      Finset.union_compl]
  rw [restState, ← add_assoc, ← Multiset.map_add, hu, codeState]
  rfl

theorem slots_crossingVertex_mem {c : Fin D.numCrossings} {x : Fin D.numCrossings × Fin 4}
    (hx : x ∈ (D.crossingVertex c).slots) : x.1 = c := by
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 ((D.perm_crossingSlots c).mem_iff.1 hx)
  rfl

theorem fst_notMem_of_mem_restState {x : Fin D.numCrossings × Fin 4}
    (hx : x ∈ stateSlots (D.restState S)) : x.1 ∉ S := by
  obtain ⟨v, hv, hxv⟩ := mem_stateSlots.1 hx
  rcases Multiset.mem_add.1 hv with hv | hv
  · obtain ⟨c, hc, hcv⟩ := Multiset.mem_map.1 hv
    have := D.slots_crossingVertex_mem
      ((Vertex.Rot.isRotated (Quotient.exact hcv)).perm.mem_iff.2 hxv)
    exact this ▸ Finset.mem_compl.1 hc
  · obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 hv
    have := (Vertex.Rot.isRotated (Quotient.exact hk.symm)).perm.mem_iff.1 hxv
    simp [circleVertex] at this

theorem cls_loop {p q : Fin D.numCrossings × Fin 4} (h : D.slotEnd q = (D.slotEnd p).flip) :
    (Vertex.loop p q h).cls = (D.circleVertex (D.colour p)).cls :=
  Vertex.cls_loop_eq h _ rfl rfl

variable {D S} {D' : LinkDiagram} [D'.Colouring κ] {e : Fin D'.numCrossings → Fin D.numCrossings}
  {G : Edges D.slotEnd} {w : Word κ}

/-- A value of the surviving crossings, with joined-up edges and the lost circles, is a value of
the erased code. -/
theorem HasValue.of_erasure (he : D.IsColouredErasure S D' e)
    (hG : ∀ z, D.throughSetoid S z (G.partner z)) (hS : ∀ z, z.1 ∈ S → (G.partner z).1 ∈ S)
    (hw : Value G (D.restState S + (D.lostColours S e).map fun k => (D.circleVertex k).cls) w) :
    D'.HasValue w := by
  have h := he.isErasure
  have hpos := he.isPositive
  have hφ : ∀ x, D.slotEnd (Prod.map e id x) = D'.slotEnd x := fun x => by
    simp [slotEnd, isOutgoing, hpos, he.colour]
  refine Value.of_rename (Prod.map e id) hφ h.map_injective (fun y => ?_) hw D'.codeState ?_
  · obtain ⟨y', hy'⟩ := (h.mem_range_map (G.partner (Prod.map e id y))).2 fun hm => by
      have := hS _ hm
      rw [G.partner_partner] at this
      exact h.apply_not_mem y.1 this
    rw [← hy']
    refine congrArg _ (h.edge_eq (fun he => G.partner_ne (Prod.map e id y) ?_) ?_).symm
    · rw [← hy', he]
    · exact hy' ▸ hG _
  have hv : ∀ c, renameClass (Prod.map e id) hφ ⟦D'.crossingVertex c⟧ =
      ⟦D.crossingVertex (e c)⟧ := fun c => Quotient.sound (.of_iso (.of_eq
    (by cases hp : D.isPositive (e c) <;>
      simp [Vertex.rename, crossingVertex, crossingSlots, hpos, hp])
    (by cases hp : D.isPositive (e c) <;>
      simp [Vertex.rename, crossingVertex, leftColour, rightColour, hpos, hp, he.colour])))
  have hc : ∀ k, renameClass (Prod.map e id) hφ ⟦D'.circleVertex k⟧ = ⟦D.circleVertex k⟧ :=
    fun k => Quotient.sound (.of_iso (.of_eq rfl rfl))
  have hr : (Finset.univ : Finset (Fin D'.numCrossings)).val.map e = Sᶜ.val := by
    refine (Multiset.Nodup.ext (Multiset.Nodup.map h.injective Finset.univ.nodup) Sᶜ.nodup).2
      fun c => ?_
    simp [← h.mem_range c, Set.mem_range]
  rw [restState, ← hr, Multiset.map_map, add_assoc, ← Multiset.map_add, ← he.circleColours,
    renameState, codeState, Multiset.map_add, Multiset.map_coe, List.map_map, Multiset.map_map]
  exact congrArg₂ (· + ·) (congrArg _ (List.map_congr_left fun c _ => hv c))
    (Multiset.map_congr rfl fun k _ => hc k)

end LinkDiagram

end Canon
