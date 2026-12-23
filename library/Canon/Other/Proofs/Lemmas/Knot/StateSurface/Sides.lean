import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.EulerFormula
import Canon.Other.Proofs.Lemmas.Knot.SmoothingPlanar
import Mathlib.Data.Sym.Sym2

/-!
# Sides of the circles of the all-`A` state

Leaving a crossing by a slot, running along the edge and turning along the arc of the
`A`-smoothing is a permutation of the slots; its cycles are the state circles with a direction,
that is the two sides of each circle, the side being the one on the left. The faces of the code
stand for the faces of the state graph: the band at a crossing separates the faces at its corners
`[3, 0]` and `[1, 2]`. For a set `S` of crossings the faces are glued across the other bands. The
face on the left changes along a side only where a band of `S` is attached on that side.
-/

namespace Canon.UnorientedDiagram

variable (D : UnorientedDiagram)

/-- A slot faces its band when it is `1` or `3`: leaving by it, the band of its crossing is on
the left. -/
def FacesBand (x : Fin D.numCrossings × Fin 4) : Prop := x.2 = 1 ∨ x.2 = 3

instance : DecidablePred D.FacesBand := fun x => inferInstanceAs (Decidable (x.2 = 1 ∨ x.2 = 3))

variable {D}

/-- The arcs of the `A`-smoothing pair the slots `0, 1` and `2, 3`. -/
theorem arcPartner_false_apply (c : Fin D.numCrossings) (s : Fin 4) :
    D.arcPartner false (c, s) = (c, ![1, 0, 3, 2] s) := by
  simp [arcPartner, smoothPartner]

/-- The bands pair the slots `0, 3` and `1, 2`. -/
theorem arcPartner_true_apply (c : Fin D.numCrossings) (s : Fin 4) :
    D.arcPartner true (c, s) = (c, ![3, 2, 1, 0] s) := by
  simp [arcPartner, smoothPartner]

/-- Of the two slots of an arc one faces the band. -/
theorem facesBand_arcPartner (x : Fin D.numCrossings × Fin 4) :
    D.FacesBand (D.arcPartner false x) ↔ ¬ D.FacesBand x := by
  obtain ⟨c, s⟩ := x
  fin_cases s <;> simp [FacesBand, arcPartner_false_apply]

/-- Of the two slots at an end of a band one faces the band. -/
theorem facesBand_bandPartner (x : Fin D.numCrossings × Fin 4) :
    D.FacesBand (D.arcPartner true x) ↔ ¬ D.FacesBand x := by
  obtain ⟨c, s⟩ := x
  fin_cases s <;> simp [FacesBand, arcPartner_true_apply]

variable (D)

/-- To the next slot along a directed state circle. -/
def nextSlot : Equiv.Perm (Fin D.numCrossings × Fin 4) :=
  D.edge.trans (Function.Involutive.toPerm (D.arcPartner false) (D.arcPartner_arcPartner false))

/-- The sides of the state circles: the cycles of `nextSlot`. -/
abbrev Side : Type := Quotient (Equiv.Perm.SameCycle.setoid D.nextSlot)

/-- The side of a circle on the left when leaving by a slot. -/
def side (x : Fin D.numCrossings × Fin 4) : D.Side := Quotient.mk _ x

variable {D}

/-- The next slot is the arc partner of the other end of the edge. -/
theorem nextSlot_apply (x : Fin D.numCrossings × Fin 4) :
    D.nextSlot x = D.arcPartner false (D.edge x) := rfl

/-- Two slots give one side exactly when they are in one cycle of `nextSlot`. -/
theorem side_eq_iff {x y : Fin D.numCrossings × Fin 4} :
    D.side x = D.side y ↔ D.nextSlot.SameCycle x y :=
  Quotient.eq

/-- The next slot has the same side. -/
theorem side_nextSlot (x : Fin D.numCrossings × Fin 4) : D.side (D.nextSlot x) = D.side x :=
  (side_eq_iff.2 (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))).symm

/-- All later slots have the same side. -/
theorem side_iterate (k : ℕ) (x : Fin D.numCrossings × Fin 4) :
    D.side (D.nextSlot^[k] x) = D.side x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', side_nextSlot, ih]

/-- Two slots of one side follow one another. -/
theorem exists_iterate_eq {x y : Fin D.numCrossings × Fin 4} (h : D.side x = D.side y) :
    ∃ k, D.nextSlot^[k] x = y := by
  obtain ⟨k, hk⟩ := (side_eq_iff.1 h).exists_nat_pow_eq
  exact ⟨k, by rwa [← Equiv.Perm.coe_pow]⟩

/-- A function that `nextSlot` keeps is constant on each side. -/
theorem apply_eq_of_side_eq {α : Type*} {F : Fin D.numCrossings × Fin 4 → α}
    {x y : Fin D.numCrossings × Fin 4} (h : D.side x = D.side y)
    (hF : ∀ z, D.side z = D.side x → F (D.nextSlot z) = F z) : F x = F y := by
  obtain ⟨k, rfl⟩ := exists_iterate_eq h
  clear h
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', hF _ (side_iterate k x), ← ih]

/-- From the other end of an edge the next slot is the arc partner. -/
theorem nextSlot_edge (x : Fin D.numCrossings × Fin 4) :
    D.nextSlot (D.edge x) = D.arcPartner false x := by
  rw [nextSlot_apply, D.edge_edge]

/-- The arc partner has the side opposite to that of the slot. -/
theorem side_arcPartner (x : Fin D.numCrossings × Fin 4) :
    D.side (D.arcPartner false x) = D.side (D.edge x) := by
  rw [← nextSlot_edge, side_nextSlot]

/-- Going along a side one never comes to the other end of the edge. -/
theorem edge_ne_iterate (k : ℕ) : ∀ x : Fin D.numCrossings × Fin 4,
    D.nextSlot^[k] x ≠ D.edge x := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x h
    match k, h with
    | 0, h => exact D.edge_ne x h.symm
    | 1, h =>
      rw [Function.iterate_one, nextSlot_apply] at h
      exact D.arcPartner_ne false _ h
    | k + 2, h =>
      have he : D.arcPartner false (D.nextSlot x) = D.edge x := by
        rw [nextSlot_apply, arcPartner_arcPartner]
      refine ih k (by omega) (D.nextSlot x) (D.nextSlot.injective ?_)
      rw [nextSlot_edge, he, ← h, Function.iterate_succ_apply', Function.iterate_succ_apply]

/-- The two sides at an edge are different. -/
theorem side_edge_ne (x : Fin D.numCrossings × Fin 4) : D.side (D.edge x) ≠ D.side x := fun h => by
  obtain ⟨k, hk⟩ := exists_iterate_eq h.symm
  exact edge_ne_iterate k x hk

/-- One side has one opposite side. -/
theorem side_edge_congr {x y : Fin D.numCrossings × Fin 4} (h : D.side x = D.side y) :
    D.side (D.edge x) = D.side (D.edge y) :=
  apply_eq_of_side_eq (F := fun z => D.side (D.edge z)) h fun z _ => by
    rw [← side_arcPartner, nextSlot_apply, arcPartner_arcPartner]

variable (D)

/-- The state circle through a slot, as the unordered pair of its two sides. -/
def circleAt (x : Fin D.numCrossings × Fin 4) : Sym2 D.Side := s(D.side x, D.side (D.edge x))

variable {D}

/-- Two slots lie on one circle exactly when the second is on one of the two sides of the first. -/
theorem circleAt_eq_iff {x y : Fin D.numCrossings × Fin 4} :
    D.circleAt x = D.circleAt y ↔ D.side y = D.side x ∨ D.side y = D.side (D.edge x) := by
  rw [circleAt, circleAt, Sym2.eq_iff]
  refine ⟨fun h => h.imp (fun h => h.1.symm) (fun h => h.2.symm), fun h => ?_⟩
  rcases h with h | h
  · exact Or.inl ⟨h.symm, (side_edge_congr h).symm⟩
  · refine Or.inr ⟨?_, h.symm⟩
    rw [side_edge_congr h, D.edge_edge]

/-- One side lies on one circle. -/
theorem circleAt_eq_of_side_eq {x y : Fin D.numCrossings × Fin 4} (h : D.side x = D.side y) :
    D.circleAt x = D.circleAt y :=
  circleAt_eq_iff.2 (.inl h.symm)

/-- Both ends of an edge are on one circle. -/
theorem circleAt_edge (x : Fin D.numCrossings × Fin 4) :
    D.circleAt (D.edge x) = D.circleAt x :=
  circleAt_eq_iff.2 (.inr (by rw [D.edge_edge]))

/-- Both ends of an arc are on one circle. -/
theorem circleAt_arcPartner (x : Fin D.numCrossings × Fin 4) :
    D.circleAt (D.arcPartner false x) = D.circleAt x :=
  (circleAt_eq_of_side_eq (side_arcPartner x)).trans (circleAt_edge x)

/-- In an `A`-adequate code every band joins two different circles. -/
theorem IsAAdequate.circleAt_ne (hA : D.IsAAdequate) (x : Fin D.numCrossings × Fin 4) :
    D.circleAt (D.arcPartner true x) ≠ D.circleAt x := by
  have hrel : ∀ {u v : Fin D.numCrossings × Fin 4}, D.side u = D.side v →
      generatedSetoid D.edge (D.smoothPartner ∅) u v := by
    intro u v h
    obtain ⟨k, rfl⟩ := exists_iterate_eq h
    clear h
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply', nextSlot_apply]
      exact .trans _ _ _ ih (.trans _ _ _ (.rel _ _ (.inl rfl)) (.rel _ _ (.inr rfl)))
  have h02 : D.circleAt (x.1, 2) ≠ D.circleAt (x.1, 0) := by
    intro h
    refine hA x.1 ((mem_closureUnder_iff D.edge.injective
      (D.smoothPartner_involutive ∅).injective).2 ?_)
    rcases circleAt_eq_iff.1 h with h | h
    · exact hrel h
    · exact .trans _ _ _ (hrel h) (.symm _ _ (.rel _ _ (.inl rfl)))
  obtain ⟨c, s⟩ := x
  have h1 : D.circleAt (c, 1) = D.circleAt (c, 0) := circleAt_arcPartner (c, 0)
  have h3 : D.circleAt (c, 3) = D.circleAt (c, 2) := circleAt_arcPartner (c, 2)
  fin_cases s <;> simp [arcPartner_true_apply, h1, h3, h02, Ne.symm h02]

variable (D)

/-- The faces, glued across the bands of the crossings outside `S`. -/
def faceGlueSetoid (S : Finset (Fin D.numCrossings)) : Setoid (Fin D.numCrossings × Fin 4) :=
  Relation.EqvGen.setoid fun x y =>
    D.turn (D.edge x) = y ∨ ∃ c ∉ S, x = (c, 0) ∧ y = (c, 2)

/-- A face of the code with only the bands of `S` left. -/
abbrev GluedFace (S : Finset (Fin D.numCrossings)) : Type := Quotient (D.faceGlueSetoid S)

/-- The glued face on the left when leaving by a slot. -/
def leftFace (S : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings × Fin 4) : D.GluedFace S :=
  Quotient.mk _ (D.turn x)

variable {D} {S T : Finset (Fin D.numCrossings)}

/-- The face after an edge and a turn is the face behind the slot. -/
theorem mk_turn_edge (x : Fin D.numCrossings × Fin 4) :
    (Quotient.mk _ (D.turn (D.edge x)) : D.GluedFace S) = Quotient.mk _ x :=
  Quotient.sound (.symm _ _ (.rel _ _ (.inl rfl)))

/-- The face on the left of a slot is the face behind the other end of its edge. -/
theorem leftFace_eq_edge (S : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings × Fin 4) :
    D.leftFace S x = Quotient.mk _ (D.edge x) := by
  rw [leftFace, ← mk_turn_edge (D.edge x), D.edge_edge]

/-- Along a side the face on the left changes only at a band of `S` on that side. -/
theorem leftFace_nextSlot (x : Fin D.numCrossings × Fin 4)
    (h : ¬ (D.FacesBand (D.nextSlot x) ∧ (D.nextSlot x).1 ∈ S)) :
    D.leftFace S (D.nextSlot x) = D.leftFace S x := by
  rw [leftFace_eq_edge S x, leftFace, nextSlot_apply]
  rw [nextSlot_apply, facesBand_arcPartner, arcPartner_fst] at h
  generalize D.edge x = y at h ⊢
  obtain ⟨c, s⟩ := y
  fin_cases s <;> simp [FacesBand, turn, arcPartner_false_apply] at h ⊢
  · exact Quotient.sound (.symm _ _ (.rel _ _ (.inr ⟨c, h, rfl, rfl⟩)))
  · exact Quotient.sound (.rel _ _ (.inr ⟨c, h, rfl, rfl⟩))

/-- On a side without bands of `S` the face on the left is one. -/
theorem leftFace_eq_of_side_eq {x y : Fin D.numCrossings × Fin 4} (h : D.side x = D.side y)
    (hS : ∀ z, D.side z = D.side x → D.FacesBand z → z.1 ∉ S) :
    D.leftFace S x = D.leftFace S y :=
  apply_eq_of_side_eq h fun z hz => leftFace_nextSlot z fun hn =>
    hS _ ((side_nextSlot z).trans hz) hn.1 hn.2

/-- Fewer bands glue more faces. -/
theorem faceGlueSetoid_mono (h : T ⊆ S) : D.faceGlueSetoid S ≤ D.faceGlueSetoid T := by
  intro x y hxy
  induction hxy with
  | rel x y hr =>
    rcases hr with hr | ⟨c, hc, hr⟩
    · exact .rel _ _ (.inl hr)
    · exact .rel _ _ (.inr ⟨c, fun hT => hc (h hT), hr⟩)
  | refl x => exact .refl x
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- With fewer bands the faces are glued further. -/
def coarsen (h : T ⊆ S) : D.GluedFace S → D.GluedFace T :=
  Quotient.map id fun _ _ hxy => faceGlueSetoid_mono h hxy

/-- Gluing further keeps the face on the left. -/
@[simp] theorem coarsen_leftFace (h : T ⊆ S) (x : Fin D.numCrossings × Fin 4) :
    coarsen h (D.leftFace S x) = D.leftFace T x := rfl

/-- The two faces at a band outside `S` are glued. -/
theorem leftFace_eq_of_notMem {c : Fin D.numCrossings} (hc : c ∉ S) :
    D.leftFace S (c, 1) = D.leftFace S (c, 3) :=
  Quotient.sound (.symm _ _ (.rel _ _ (.inr ⟨c, hc, rfl, rfl⟩)))

/-- The face at the far end of a band is the face behind the slot it is left by. -/
theorem leftFace_bandPartner {x : Fin D.numCrossings × Fin 4} (hx : ¬ D.FacesBand x) :
    D.leftFace S (D.arcPartner true x) = Quotient.mk _ x := by
  obtain ⟨c, s⟩ := x
  fin_cases s <;> simp [FacesBand, arcPartner_true_apply] at hx ⊢ <;> rfl

end Canon.UnorientedDiagram
