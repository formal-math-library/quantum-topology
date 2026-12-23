import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StateLinks

/-!
# Points carried along a bijection of the crossings

Two diagrams with the same edges on their slots, along a bijection of crossings that keeps signs,
share their strands. So the classes of carried slots are the strands of one diagram, cut at the
crossings that both states resolve in the disoriented way.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open LinkHomology Function Sum Relation

variable {D D' : LinkDiagram} {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {E : Type} {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
  {q : E → Option (MarkedPoint D'.toUnorientedDiagram)}
  {slot : Fin D.numCrossings × Fin 4 → E}

/-- The points are the slots of both diagrams along a bijection of crossings that keeps signs and
edges, and further points for the free circles, at most one for each circle. -/
structure IsCarried (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (p : E → Option (MarkedPoint D.toUnorientedDiagram))
    (q : E → Option (MarkedPoint D'.toUnorientedDiagram))
    (slot : Fin D.numCrossings × Fin 4 → E) : Prop where
  /-- Signs are kept. -/
  isPositive_eq : ∀ c, D'.isPositive (σ c) = D.isPositive c
  /-- Edges are kept. -/
  edge_eq : ∀ x, Prod.map σ id (D.edge x) = D'.edge (Prod.map σ id x)
  /-- The point at a slot of the first diagram. -/
  lower_eq : ∀ e x, p e = some (.inl x) ↔ e = slot x
  /-- The point at a slot of the second diagram. -/
  upper_eq : ∀ e x, q e = some (.inl (Prod.map σ id x)) ↔ e = slot x
  /-- One point at each point of the first diagram. -/
  existsUnique_lower : ∀ P, ∃! e, p e = some P
  /-- One point at each point of the second diagram. -/
  existsUnique_upper : ∀ Q, ∃! e, q e = some Q

/-- Carried slots joined when the crossings in `P` are cut. -/
def carriedStrands (slot : Fin D.numCrossings × Fin 4 → E) (P : Fin D.numCrossings → Prop) :
    Setoid E :=
  EqvGen.setoid fun e e' =>
    ∃ x y, e = slot x ∧ e' = slot y ∧ cutSetoid D P (.inl x) (.inl y)

theorem carriedStrands_le_iff {P : Fin D.numCrossings → Prop} {s : Setoid E} :
    carriedStrands slot P ≤ s ↔ (∀ x, s (slot x) (slot (D.edge x))) ∧
      ∀ x, ¬P x.1 → s (slot x) (slot (orientedPartner D x)) := by
  refine ⟨fun h => ⟨fun x => h (.rel _ _ ⟨x, _, rfl, rfl, cutSetoid_edge x⟩),
    fun x hx => h (.rel _ _ ⟨x, _, rfl, rfl, cutSetoid_orientedPartner hx⟩)⟩,
    fun ⟨he, ho⟩ a b hab => ?_⟩
  induction hab with
  | rel a b h =>
    obtain ⟨x, y, rfl, rfl, hxy⟩ := h
    have : ∀ u v : MarkedPoint D.toUnorientedDiagram, cutSetoid D P u v →
        u = v ∨ ∃ x y, u = .inl x ∧ v = .inl y ∧ s (slot x) (slot y) := by
      intro u v huv
      induction huv with
      | rel u v h =>
        obtain ⟨x, rfl, rfl | ⟨hx, rfl⟩⟩ := h
        exacts [.inr ⟨_, _, rfl, rfl, he x⟩, .inr ⟨_, _, rfl, rfl, ho x hx⟩]
      | refl u => exact .inl rfl
      | symm u v _ ih =>
        exact ih.imp Eq.symm fun ⟨x, y, hx, hy, h⟩ => ⟨y, x, hy, hx, s.symm h⟩
      | trans u v w _ _ ih ih' =>
        rcases ih with rfl | ⟨x, y, rfl, rfl, h⟩
        · exact ih'
        rcases ih' with rfl | ⟨y', z, hy, rfl, h'⟩
        · exact .inr ⟨_, _, rfl, rfl, h⟩
        · exact .inr ⟨_, _, rfl, rfl, s.trans h (Sum.inl.inj hy ▸ h')⟩
    rcases this _ _ hxy with h | ⟨_, _, hx, hy, h⟩
    · rw [Sum.inl.inj h]
    · rw [Sum.inl.inj hx, Sum.inl.inj hy]
      exact h
  | refl a => exact s.refl a
  | symm a b _ ih => exact s.symm ih
  | trans a b c _ _ ih ih' => exact s.trans ih ih'

theorem carriedStrands_rel {P : Fin D.numCrossings → Prop} {x y : Fin D.numCrossings × Fin 4}
    (h : cutSetoid D P (.inl x) (.inl y)) : carriedStrands slot P (slot x) (slot y) :=
  .rel _ _ ⟨x, y, rfl, rfl, h⟩

/-- Cutting at fewer crossings joins carried strands. -/
theorem carriedStrands_mono {P Q : Fin D.numCrossings → Prop} (h : ∀ c, Q c → P c) :
    carriedStrands slot P ≤ carriedStrands slot Q :=
  carriedStrands_le_iff.2 ⟨fun x => carriedStrands_rel (cutSetoid_edge x),
    fun _ hx => carriedStrands_rel (cutSetoid_orientedPartner (hx ∘ h _))⟩

/-- Carried strands joined in two ways are those cut where both are. -/
theorem carriedStrands_sup {P Q : Fin D.numCrossings → Prop} :
    carriedStrands slot P ⊔ carriedStrands slot Q = carriedStrands slot fun c => P c ∧ Q c := by
  refine le_antisymm
    (sup_le (carriedStrands_mono fun _ h => h.1) (carriedStrands_mono fun _ h => h.2))
    (carriedStrands_le_iff.2 ⟨fun x => (le_sup_left : carriedStrands slot P ≤ _)
      (carriedStrands_rel (cutSetoid_edge x)), fun x hx => ?_⟩)
  by_cases hP : P x.1
  · exact (le_sup_right : carriedStrands slot Q ≤ _)
      (carriedStrands_rel (cutSetoid_orientedPartner fun hQ => hx ⟨hP, hQ⟩))
  · exact (le_sup_left : carriedStrands slot P ≤ _)
      (carriedStrands_rel (cutSetoid_orientedPartner hP))

/-- Along an injection, carried slots are joined exactly if the slots are. -/
theorem carriedStrands_slot_iff (hinj : Injective slot) {P : Fin D.numCrossings → Prop}
    {x : Fin D.numCrossings × Fin 4} {e : E} :
    carriedStrands slot P (slot x) e ↔ ∃ y, e = slot y ∧ cutSetoid D P (.inl x) (.inl y) := by
  refine ⟨fun h => ?_, fun ⟨y, hy, h⟩ => hy ▸ carriedStrands_rel h⟩
  suffices ∀ a b, carriedStrands slot P a b →
      a = b ∨ ∃ x y, a = slot x ∧ b = slot y ∧ cutSetoid D P (.inl x) (.inl y) by
    rcases this _ _ h with h | ⟨x', y, hx, hy, hxy⟩
    · exact ⟨x, h.symm, Setoid.refl' _ _⟩
    · exact ⟨y, hy, hinj hx ▸ hxy⟩
  intro a b hab
  induction hab with
  | rel a b h => exact .inr h
  | refl a => exact .inl rfl
  | symm a b _ ih =>
    exact ih.imp Eq.symm fun ⟨x, y, hx, hy, h⟩ => ⟨y, x, hy, hx, Setoid.symm' _ h⟩
  | trans a b c _ _ ih ih' =>
    rcases ih with rfl | ⟨x, y, rfl, rfl, h⟩
    · exact ih'
    rcases ih' with rfl | ⟨y', z, hy, rfl, h'⟩
    · exact .inr ⟨_, _, rfl, rfl, h⟩
    · exact .inr ⟨_, _, rfl, rfl, Setoid.trans' _ h (hinj hy ▸ h')⟩

/-- A point that is no carried slot is joined to no other. -/
theorem eq_of_carriedStrands {P : Fin D.numCrossings → Prop} {e e' : E} (he : ∀ x, e ≠ slot x)
    (h : carriedStrands slot P e e') : e' = e := by
  suffices ∀ u v, carriedStrands slot P u v →
      u = v ∨ ((∃ x, u = slot x) ∧ ∃ x, v = slot x) by
    rcases this e e' h with h' | ⟨⟨x, hx⟩, -⟩
    exacts [h'.symm, absurd hx (he x)]
  intro u v huv
  induction huv with
  | rel u v h =>
    obtain ⟨x, y, rfl, rfl, -⟩ := h
    exact .inr ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
  | refl u => exact .inl rfl
  | symm u v _ ih => exact ih.imp Eq.symm And.symm
  | trans u v w _ _ ih ih' =>
    rcases ih with rfl | ih
    · exact ih'
    rcases ih' with rfl | ih'
    exacts [.inr ih, .inr ⟨ih.1, ih'.2⟩]

namespace IsCarried

variable (h : IsCarried σ p q slot)
include h

theorem lower_slot (x : Fin D.numCrossings × Fin 4) : p (slot x) = some (.inl x) :=
  (h.lower_eq _ _).2 rfl

theorem upper_slot (x : Fin D.numCrossings × Fin 4) :
    q (slot x) = some (.inl (Prod.map σ id x)) :=
  (h.upper_eq _ _).2 rfl

theorem slot_injective : Injective slot := fun x y hxy =>
  Sum.inl.inj (Option.some.inj ((h.lower_slot x).symm.trans (hxy ▸ h.lower_slot y)))

theorem orientedPartner_eq (x : Fin D.numCrossings × Fin 4) :
    orientedPartner D' (Prod.map σ id x) = Prod.map σ id (orientedPartner D x) := by
  obtain ⟨c, s⟩ := x
  simp [orientedPartner, UnorientedDiagram.smoothPartner, h.isPositive_eq]

theorem markSlot_eq {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    {c : Fin D.numCrossings} (hc : IsDisorientedAt D B c) (hc' : IsDisorientedAt D' B' (σ c))
    (t b : Bool) :
    markSlot D' B' (⟨σ c, hc'⟩, t) b = Prod.map σ id (markSlot D B (⟨c, hc⟩, t) b) := by
  simp [markSlot, h.isPositive_eq]

/-- Strands of the second diagram are strands of the first. -/
theorem cutSetoid_of_image {P : Fin D'.numCrossings → Prop}
    {a b : MarkedPoint D'.toUnorientedDiagram} (hab : cutSetoid D' P a b) :
    a = b ∨ ∃ x y, a = .inl (Prod.map σ id x) ∧ b = .inl (Prod.map σ id y) ∧
      cutSetoid D (fun c => P (σ c)) (.inl x) (.inl y) := by
  have hsurj : Surjective (Prod.map σ (id : Fin 4 → Fin 4)) :=
    σ.surjective.prodMap surjective_id
  have hinj : Injective (Prod.map σ (id : Fin 4 → Fin 4)) := σ.injective.prodMap injective_id
  induction hab with
  | rel a b hr =>
    obtain ⟨x', rfl, rfl | ⟨hx, rfl⟩⟩ := hr <;> obtain ⟨x, rfl⟩ := hsurj x'
    · exact .inr ⟨x, D.edge x, rfl, by rw [h.edge_eq], cutSetoid_edge x⟩
    · exact .inr ⟨x, orientedPartner D x, rfl, by rw [h.orientedPartner_eq],
        cutSetoid_orientedPartner hx⟩
  | refl a => exact .inl rfl
  | symm a b _ ih =>
    exact ih.imp Eq.symm fun ⟨x, y, hx, hy, hxy⟩ => ⟨y, x, hy, hx, Setoid.symm' _ hxy⟩
  | trans a b c _ _ ih ih' =>
    rcases ih with rfl | ⟨x, y, rfl, rfl, hxy⟩
    · exact ih'
    rcases ih' with rfl | ⟨y', z, hy, rfl, hyz⟩
    · exact .inr ⟨_, _, rfl, rfl, hxy⟩
    · exact .inr ⟨_, _, rfl, rfl, Setoid.trans' _ hxy (hinj (Sum.inl.inj hy) ▸ hyz)⟩

/-- Carried points with joined ends generate the strands cut where both states are disoriented. -/
theorem linkedPoints_eq (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) {join : EndPoint D D' → EndPoint D D' → Prop}
    (hjoin : ∀ z z', join z z' ↔
      ∃ e P Q, z = inl P ∧ z' = inr Q ∧ p e = some P ∧ q e = some Q) :
    linkedPoints B B' p q join =
      carriedStrands slot fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D' B' (σ c) := by
  apply le_antisymm
  · intro e e' hee
    induction hee with
    | rel e e' hr =>
      rcases hr with ⟨P, P', he, he', hPP⟩ | ⟨P, P', he, he', hPP⟩ | ⟨z, z', he, he', hzz⟩
      · rcases strandStep_of_cutSetoid hPP with rfl | ⟨x, y, rfl, rfl, hxy⟩
        · rw [(h.existsUnique_lower P).unique he he']
        · rw [(h.lower_eq _ _).1 he, (h.lower_eq _ _).1 he']
          exact carriedStrands_rel (cutSetoid_mono (fun _ hc => hc.1) (cutSetoid_of_strandStep hxy))
      · rcases h.cutSetoid_of_image hPP with rfl | ⟨x, y, rfl, rfl, hxy⟩
        · rw [(h.existsUnique_upper P).unique he he']
        · rw [(h.upper_eq _ _).1 he, (h.upper_eq _ _).1 he']
          exact carriedStrands_rel (cutSetoid_mono (fun _ hc => hc.2) hxy)
      · obtain ⟨e₀, P, Q, rfl, rfl, hP, hQ⟩ := (hjoin z z').1 hzz
        rw [(h.existsUnique_lower P).unique he hP, (h.existsUnique_upper Q).unique he' hQ]
    | refl e => exact Setoid.refl' _ e
    | symm e e' _ ih => exact Setoid.symm' _ ih
    | trans e e' e'' _ _ ih ih' => exact Setoid.trans' _ ih ih'
  · refine carriedStrands_le_iff.2 ⟨fun x => .rel _ _ (.inl ⟨_, _, h.lower_slot x,
      h.lower_slot _, cutSetoid_edge x⟩), fun x hx => ?_⟩
    by_cases hB : IsDisorientedAt D B x.1
    · refine .rel _ _ (.inr (.inl ⟨_, _, h.upper_slot x, h.upper_slot _, ?_⟩))
      rw [← h.orientedPartner_eq]
      exact cutSetoid_orientedPartner fun hB' => hx ⟨hB, hB'⟩
    · exact .rel _ _ (.inl ⟨_, _, h.lower_slot x, h.lower_slot _, cutSetoid_orientedPartner hB⟩)

end IsCarried

end Canon.ClarkMorrisonWalker
