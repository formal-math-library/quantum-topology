import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Checkerboard
import Canon.Other.Proofs.Lemmas.Knot.Flyping.FrameCode

/-!
# Frames of reduced planar codes

At a crossing that is not nugatory an edge path joins any slot to the next one without passing
through the crossing, and closes up to a cycle of edges. In a planar code it bounds faces, so the
opposite quadrants there lie on different faces: the frame of a reduced planar code is reduced.
-/

open Function

namespace Canon

namespace UnorientedDiagram

variable {D : UnorientedDiagram}

/-- An edge path away from a crossing between two slots gives a chain of edges with boundary at
them. -/
theorem exists_chain_of_turnExcept (c : Fin D.numCrossings) {x y : Fin D.numCrossings × Fin 4}
    (h : generatedSetoid D.edge (D.turnExcept c) x y) :
    ∃ g : Fin D.numCrossings × Fin 4 → ZMod 2, (∀ z, g (D.edge z) = g z) ∧
      (∀ d, d ≠ c → ∑ s, g (d, s) = (if x.1 = d then 1 else 0) + if y.1 = d then 1 else 0) ∧
      ∀ s, g (c, s) = (if x = (c, s) then 1 else 0) + if y = (c, s) then 1 else 0 := by
  have zero : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · refine ⟨fun z => (if x = z then 1 else 0) + if D.edge x = z then 1 else 0, fun z => ?_,
        fun d _ => ?_, fun s => rfl⟩
      · have h₁ : (x = D.edge z) = (D.edge x = z) := propext
          ⟨fun h => by rw [h, D.edge_edge], fun h => by rw [← h, D.edge_edge]⟩
        have h₂ : (D.edge x = D.edge z) = (x = z) := propext D.edge.injective.eq_iff
        simp only [h₁, h₂]
        exact add_comm _ _
      · have key : ∀ w : Fin D.numCrossings × Fin 4,
            ∑ s, (if w = (d, s) then (1 : ZMod 2) else 0) = if w.1 = d then 1 else 0 := by
          rintro ⟨a, b⟩
          by_cases ha : a = d <;> simp [Prod.ext_iff, ha]
        rw [Finset.sum_add_distrib, key, key]
    · refine ⟨0, fun _ => rfl, fun d hd => ?_, fun s => ?_⟩
      · have : (D.turnExcept c x).1 = x.1 := by unfold turnExcept; split_ifs <;> rfl
        simp [this, zero]
      · by_cases hx : x.1 = c
        · simp [turnExcept, hx, zero]
        · have h₁ : x ≠ (c, s) := fun e => hx (congrArg Prod.fst e)
          have h₂ : D.turnExcept c x ≠ (c, s) := fun e => hx (by
            have := congrArg Prod.fst e
            rwa [turnExcept, if_neg hx] at this)
          simp [h₁, h₂]
  | refl x => exact ⟨0, fun _ => rfl, fun _ _ => by simp [zero], fun _ => by simp [zero]⟩
  | symm x y _ ih =>
    obtain ⟨g, h₁, h₂, h₃⟩ := ih
    exact ⟨g, h₁, fun d hd => by rw [h₂ d hd, add_comm], fun s => by rw [h₃ s, add_comm]⟩
  | trans x y z _ _ ih ih' =>
    obtain ⟨g, h₁, h₂, h₃⟩ := ih
    obtain ⟨g', k₁, k₂, k₃⟩ := ih'
    have key : ∀ a b e : ZMod 2, a + b + (b + e) = a + e := by decide
    refine ⟨g + g', fun w => by simp [h₁, k₁], fun d hd => ?_, fun s => ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, h₂ d hd, k₂ d hd, key]
    · simp only [Pi.add_apply, h₃ s, k₃ s, key]

/-- In a planar code, opposite quadrants at a crossing that is not nugatory lie on different
faces. -/
theorem IsPlanar.not_faceSetoid_opposite (hD : D.IsPlanar) {c : Fin D.numCrossings}
    (hc : ¬ D.IsNugatory c) (s : Fin 4) :
    ¬ D.faceSetoid (c, s) (c, s + 2) := by
  have hinj : Injective (D.turnExcept c) := fun a b hab => by
    have key : ∀ z, (D.turnExcept c z).1 = z.1 := fun z => by
      unfold turnExcept; split_ifs <;> rfl
    have h1 : a.1 = b.1 := by rw [← key a, hab, key b]
    unfold turnExcept at hab
    rw [h1] at hab
    split_ifs at hab
    · exact hab
    · exact turn_injective _ hab
  have hrel : ∀ t : Fin 4, generatedSetoid D.edge (D.turnExcept c) (c, t) (c, t + 1) := by
    intro t
    by_contra hn
    refine hc ?_
    rw [IsNugatory, numClassesUnder_eq_card_quotient D.edge.injective (turn_injective _),
      numClassesUnder_eq_card_quotient D.edge.injective hinj]
    refine Setoid.card_quotient_lt_of_rel (a := (c, t)) (c := (c, t + 1)) ?_ hn ?_
    · refine Setoid.eqvGen_le ?_
      rintro a b (rfl | rfl)
      · exact .rel _ _ (Or.inl rfl)
      · unfold turnExcept
        split_ifs
        · exact .refl _
        · exact .rel _ _ (Or.inr rfl)
    · exact .rel _ _ (Or.inr rfl)
  obtain ⟨g, hedge, hsum, hat⟩ := exists_chain_of_turnExcept c (hrel (s + 3))
  have hsum' : ∀ d, ∑ t, g (d, t) = 0 := fun d => by
    rcases eq_or_ne d c with rfl | hd
    · simp only [hat, Prod.mk.injEq, true_and]
      clear hsum hat
      revert s
      decide
    · simp [hsum d hd, hd.symm]
  obtain ⟨f, hf⟩ := hD.exists_faceBoundary_eq hedge hsum'
  have step : ∀ t : Fin 4, f (Quotient.mk'' (c, t)) + f (Quotient.mk'' (c, t + 1)) =
      (if s + 3 = t then 1 else 0) + if s + 3 + 1 = t then 1 else 0 := fun t => by
    refine (congrFun hf (c, t)).trans ?_
    simp [hat]
  intro hface
  have hq : (Quotient.mk'' (c, s) : Quotient D.faceSetoid) = Quotient.mk'' (c, s + 2) :=
    Quotient.sound hface
  have h₀ := step s
  have h₁ := step (s + 1)
  rw [show s + 1 + 1 = s + 2 from by rw [add_assoc]; rfl, ← hq] at h₁
  have : ∀ t : Fin 4, t + 3 ≠ t ∧ t + 3 + 1 = t ∧ t + 3 ≠ t + 1 ∧ t ≠ t + 1 := by decide
  obtain ⟨e₁, e₂, e₃, e₄⟩ := this s
  simp only [if_neg e₁, e₂, if_neg e₃, if_neg e₄, if_true] at h₀ h₁
  revert h₀ h₁
  generalize f (Quotient.mk'' (c, s)) = a
  generalize f (Quotient.mk'' (c, s + 1)) = b
  revert a b
  decide

end UnorientedDiagram

namespace Flyping.Frame

variable {C : Type*} [Fintype C] (F : Frame C)

/-- The frame of a reduced planar code is reduced. -/
theorem isReduced_of_code (hp : F.code.IsPlanar) (hr : F.code.IsReduced) : F.IsReduced := by
  have key : ∀ (o : Bool) (k : C × Bool),
      ¬ F.code.faceSetoid (numbering (k, o)) (numbering (flip k, o)) := fun o k => by
    have : numbering (flip k, o) = ((numbering (k, o)).1, (numbering (k, o)).2 + 2) := by
      obtain ⟨d, i⟩ := k
      cases i <;> cases o <;> exact Prod.ext rfl (by simp [numbering, slot, overSlot, underSlot])
    rw [this]
    exact hp.not_faceSetoid_opposite (hr _) _
  intro k
  refine ⟨fun h => key true k ?_, fun h => key false k ?_⟩
  all_goals
    generalize flip k = l at h ⊢
    induction h with
    | rel a b hab =>
      subst hab
      exact .rel _ _ (Or.inl (F.turn_edge_numbering a _))
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b e _ _ ih ih' => exact .trans _ _ _ ih ih'

end Flyping.Frame

end Canon
