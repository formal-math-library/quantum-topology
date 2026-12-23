import Canon.Other.Proofs.Knot.Diagram.Reidemeister
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Contraction
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.Slots
import Mathlib.Data.Finset.Sort

/-!
# Erasing crossings of a diagram code

Erasing crossings with the strands running straight through is possible in exactly one way up to
isomorphism. It keeps the number of components, an edge between two surviving crossings stays,
and the free circles gained are the circles that had all their crossings erased.
-/

namespace Canon

namespace UnorientedDiagram

variable {D D' D'' : UnorientedDiagram} {S : Finset (Fin D.numCrossings)}
  {e : Fin D'.numCrossings → Fin D.numCrossings}

theorem passThrough_involutive (D : UnorientedDiagram) (S : Finset (Fin D.numCrossings)) :
    Function.Involutive (D.passThrough S) := by
  intro x
  by_cases h : x.1 ∈ S
  · have h' : (D.opposite x).1 ∈ S := h
    simp only [passThrough, h, h', if_true]
    exact D.opposite_involutive x
  · simp [passThrough, h]

theorem mem_closureUnder_passThrough_iff (x y : Fin D.numCrossings × Fin 4) :
    y ∈ closureUnder D.edge (D.passThrough S) x ↔
      generatedSetoid D.edge (D.passThrough S) x y :=
  mem_closureUnder_iff D.edge.injective (D.passThrough_involutive S).injective

/-- The relation that joins slots by edges and by passing straight through the crossings in `S`. -/
abbrev throughSetoid (D : UnorientedDiagram) (S : Finset (Fin D.numCrossings)) :
    Setoid (Fin D.numCrossings × Fin 4) :=
  generatedSetoid D.edge (D.passThrough S)

theorem numComponents_eq_card_quotient (D : UnorientedDiagram) :
    D.numComponents =
      Nat.card (Quotient (generatedSetoid D.edge D.opposite)) + D.numFreeCircles := by
  rw [numComponents,
    numClassesUnder_eq_card_quotient D.edge.injective D.opposite_involutive.injective]

namespace IsErasure

theorem injective (h : D.IsErasure S D' e) : Function.Injective e := h.1

theorem mem_range (h : D.IsErasure S D' e) (c : Fin D.numCrossings) :
    c ∈ Set.range e ↔ c ∉ S := h.2.1 c

theorem apply_not_mem (h : D.IsErasure S D' e) (c : Fin D'.numCrossings) : e c ∉ S :=
  (h.mem_range _).1 ⟨c, rfl⟩

theorem map_injective (h : D.IsErasure S D' e) :
    Function.Injective (Prod.map e (id : Fin 4 → Fin 4)) :=
  h.injective.prodMap Function.injective_id

theorem mem_range_map (h : D.IsErasure S D' e) (x : Fin D.numCrossings × Fin 4) :
    x ∈ Set.range (Prod.map e (id : Fin 4 → Fin 4)) ↔ x.1 ∉ S := by
  rw [← h.mem_range]
  exact ⟨fun ⟨y, hy⟩ => ⟨y.1, hy ▸ rfl⟩, fun ⟨c, hc⟩ => ⟨(c, x.2), Prod.ext hc rfl⟩⟩

theorem numCrossings_add (h : D.IsErasure S D' e) :
    D'.numCrossings + S.card = D.numCrossings := by
  classical
  have hS : Sᶜ = Finset.univ.image e := by
    ext c
    simpa [eq_comm] using (h.mem_range c).symm
  have := congrArg Finset.card hS
  rw [Finset.card_image_of_injective _ h.injective, Finset.card_compl] at this
  have := S.card_le_univ
  simp at *
  omega

theorem isStopAt (h : D.IsErasure S D' e) :
    IsStopAt D.opposite (D.passThrough S) (Prod.map e (id : Fin 4 → Fin 4)) where
  kept y := by simp [passThrough, h.apply_not_mem y.1]
  other x hx := by
    have : x.1 ∈ S := not_not.1 (mt (h.mem_range_map x).2 hx)
    simp [passThrough, this]
  map_kept y := (h.mem_range_map _).2 (h.apply_not_mem y.1)

/-- The two ends of an edge of the erased diagram are joined through the erased crossings. -/
theorem rel (h : D.IsErasure S D' e) (x : Fin D'.numCrossings × Fin 4) :
    D.throughSetoid S (Prod.map e id x) (Prod.map e id (D'.edge x)) :=
  (mem_closureUnder_passThrough_iff _ _).1 (h.2.2.1 x)

theorem edge_eq (h : D.IsErasure S D' e) {x y : Fin D'.numCrossings × Fin 4} (hne : y ≠ x)
    (hxy : D.throughSetoid S (Prod.map e id x) (Prod.map e id y)) : D'.edge x = y :=
  (h.isStopAt.existsUnique_exit h.map_injective D.edge_edge D.edge_ne D.opposite_involutive
    D.opposite_ne x).unique ⟨D'.edge_ne x, h.rel x⟩ ⟨hne, hxy⟩

/-- An edge between two surviving crossings stays. -/
theorem edge_eq_of_edge (h : D.IsErasure S D' e) {x y : Fin D'.numCrossings × Fin 4}
    (hxy : D.edge (Prod.map e id x) = Prod.map e id y) : D'.edge x = y :=
  h.edge_eq (fun he => D.edge_ne _ (hxy.trans (by rw [he]))) (.rel _ _ (Or.inl hxy))

theorem numComponents_eq (h : D.IsErasure S D' e) : D'.numComponents = D.numComponents :=
  h.2.2.2

/-- The free circles gained are the circles that had all their crossings erased. -/
theorem numFreeCircles_eq (h : D.IsErasure S D' e) :
    D'.numFreeCircles = D.numFreeCircles + h.isStopAt.numLost D.edge := by
  have hc := h.numComponents_eq
  rw [numComponents_eq_card_quotient, numComponents_eq_card_quotient,
    h.isStopAt.card_quotient_eq h.map_injective D.edge_edge D.edge_ne D.opposite_involutive
      D.opposite_ne (f' := D'.edge) (g' := D'.opposite) h.rel D'.edge_ne fun _ => rfl] at hc
  omega

/-- If `g` and `g'` pair the slots compatibly at the surviving crossings, and through the erased
ones `g` joins the same slots as straight passage, then they give as many circles. -/
theorem numClassesUnder_eq (h : D.IsErasure S D' e)
    {g k : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}
    {g' : Fin D'.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4}
    (hg : g.Involutive) (hg₀ : ∀ x, g x ≠ x) (hg' : g'.Injective)
    (H : IsStopAt g k (Prod.map e (id : Fin 4 → Fin 4)))
    (hk : generatedSetoid D.edge k = D.throughSetoid S)
    (hmap : ∀ y, Prod.map e id (g' y) = g (Prod.map e id y)) :
    numClassesUnder D.edge g + D.numFreeCircles =
      numClassesUnder D'.edge g' + D'.numFreeCircles := by
  rw [numClassesUnder_eq_card_quotient D.edge.injective hg.injective,
    numClassesUnder_eq_card_quotient D'.edge.injective hg', h.numFreeCircles_eq,
    H.card_quotient_eq h.map_injective D.edge_edge D.edge_ne hg hg₀ (f' := D'.edge)
      (fun y => hk ▸ h.rel y) D'.edge_ne hmap]
  have : H.numLost D.edge = h.isStopAt.numLost D.edge := by
    unfold IsStopAt.numLost
    rw [hk]
  omega

/-- Erasing the same crossings twice gives the same diagram. -/
theorem isIso {e' : Fin D''.numCrossings → Fin D.numCrossings} (h : D.IsErasure S D' e)
    (h' : D.IsErasure S D'' e') : D'.IsIso D'' := by
  have hr : Set.range e = Set.range e' := Set.ext fun c => (h.mem_range c).trans (h'.mem_range c).symm
  let φ : Fin D'.numCrossings ≃ Fin D''.numCrossings :=
    ((Equiv.ofInjective e h.injective).trans (Equiv.setCongr hr)).trans
      (Equiv.ofInjective e' h'.injective).symm
  have hφ : ∀ c, e' (φ c) = e c := fun c => by
    simp [φ, Equiv.apply_ofInjective_symm h'.injective]
  refine ⟨?_, φ, fun _ => false, fun x => ?_⟩
  · have hl : h.isStopAt.numLost D.edge = h'.isStopAt.numLost D.edge := by
      unfold IsStopAt.numLost
      refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
      constructor <;> intro hq y hy
      · exact hq (φ.symm y.1, y.2) (by
          rw [hy]; exact congrArg _ (Prod.ext ((hφ _).symm.trans (by simp)).symm rfl))
      · exact hq (φ y.1, y.2) (by rw [hy]; exact congrArg _ (Prod.ext (hφ _).symm rfl))
    rw [h.numFreeCircles_eq, h'.numFreeCircles_eq, hl]
  · simp only [Bool.false_eq_true, if_false, add_zero]
    have key : ∀ y : Fin D'.numCrossings × Fin 4,
        Prod.map e' id (φ y.1, y.2) = Prod.map e id y := fun y => Prod.ext (hφ y.1) rfl
    refine (h'.edge_eq (fun hh => D'.edge_ne x ?_) ?_).symm
    · have h1 := congrArg (Prod.map e' id) hh
      rw [key, key] at h1
      exact h.map_injective h1
    · rw [key, key]
      exact h.rel x

end IsErasure

variable (D S) in
/-- Any set of crossings can be erased. -/
theorem exists_isErasure : ∃ D' e, D.IsErasure S D' e := by
  classical
  let e : Fin Sᶜ.card → Fin D.numCrossings := Sᶜ.orderEmbOfFin rfl
  have he : Function.Injective e := (Sᶜ.orderEmbOfFin rfl).injective
  have hr : ∀ c, c ∈ Set.range e ↔ c ∉ S := fun c => by simp [e]
  have H : IsStopAt D.opposite (D.passThrough S) (Prod.map e (id : Fin 4 → Fin 4)) :=
    { kept := fun y => by simp [passThrough, (hr _).1 ⟨y.1, rfl⟩]
      other := fun x hx => by
        have : x.1 ∈ S := by
          by_contra hc
          obtain ⟨c, hc'⟩ := (hr _).2 hc
          exact hx ⟨(c, x.2), Prod.ext hc' rfl⟩
        simp [passThrough, this]
      map_kept := fun y => ⟨(y.1, y.2 + 2), rfl⟩ }
  have hι : Function.Injective (Prod.map e (id : Fin 4 → Fin 4)) :=
    he.prodMap Function.injective_id
  choose f hf huniq using fun y =>
    H.existsUnique_exit hι D.edge_edge D.edge_ne D.opposite_involutive D.opposite_ne y
  have hff : ∀ y, f (f y) = y := fun y =>
    (huniq (f y) y ⟨(hf y).1.symm, .symm _ _ (hf y).2⟩).symm
  refine ⟨⟨Sᶜ.card, D.numFreeCircles + H.numLost D.edge, ⟨f, f, hff, hff⟩, hff,
    fun y => (hf y).1⟩, e, he, hr, fun x => (mem_closureUnder_passThrough_iff _ _).2 (hf x).2, ?_⟩
  rw [numComponents_eq_card_quotient, numComponents_eq_card_quotient,
    H.card_quotient_eq hι D.edge_edge D.edge_ne D.opposite_involutive D.opposite_ne
      (g' := fun y => (y.1, y.2 + 2)) (fun y => (hf y).2) (fun y => (hf y).1) fun _ => rfl]
  rw [Nat.add_assoc, Nat.add_comm D.numFreeCircles]
  rfl

end UnorientedDiagram

end Canon
