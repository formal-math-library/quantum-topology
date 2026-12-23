import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ClosedPoints

/-!
# The points of a kink

At the smoothing of a kink that cuts off the loop, the loop runs through the two slots of the
monogon and no others, so it is a circle inside the piece.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.IsKink.exists_smallCircle`.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram.IsKink

open BarNatan BarNatan.Smoothing Sum

variable {n : ℕ} {P : UnorientedVirtualTangleDiagram n} {z : Fin P.numCrossings} {s : Fin 4}
  {B : Finset (Fin P.numCrossings)}

/-- The loop of a kink is a circle where the smoothing cuts it off. -/
theorem exists_smallCircle (hk : P.IsKink z s) (h₁ : P.IsPlanar)
    (hB : z ∈ B ↔ (s : ℕ) % 2 = 1) :
    ∃ K, stateComponent h₁ B (inl (inl (z, s))) = circleComponent K := by
  refine ⟨_, stateComponent_of_circle h₁ B fun o ho => ?_⟩
  let W : Finset P.Place := {inl (z, s), inl (z, s + 1)}
  have hedge : ∀ x ∈ W, P.edge x ∈ W := by
    have h' := P.edge_edge (inl (z, s))
    rw [show P.edge (inl (z, s)) = inl (z, s + 1) from hk] at h'
    simp only [W, Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl)
    exacts [.inr hk, .inl h']
  have hpair : ∀ x ∈ W, P.smoothPartner B x ∈ W := by
    have e : (if z ∈ B then ![3, 2, 1, 0] s else ![1, 0, 3, 2] s) = s + 1 ∧
        (if z ∈ B then ![3, 2, 1, 0] (s + 1) else ![1, 0, 3, 2] (s + 1)) = s := by
      rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with hs | hs
      · rw [if_neg (by simp [hB, hs]), if_neg (by simp [hB, hs])]
        exact (by decide : ∀ s : Fin 4, (s : ℕ) % 2 = 0 →
          ![1, 0, 3, 2] s = s + 1 ∧ ![1, 0, 3, 2] (s + 1) = s) s hs
      · rw [if_pos (hB.2 hs), if_pos (hB.2 hs)]
        exact (by decide : ∀ s : Fin 4, (s : ℕ) % 2 = 1 →
          ![3, 2, 1, 0] s = s + 1 ∧ ![3, 2, 1, 0] (s + 1) = s) s hs
    simp only [W, Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) <;> simp [smoothPartner, e.1, e.2]
  have hle : P.stateSetoid B ≤ Setoid.ker fun x => x ∈ W := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact propext ⟨hedge x, fun h => by simpa [P.edge_edge] using hedge _ h⟩
    · exact propext ⟨hpair x, fun h => by simpa [P.smoothPartner_involutive _ x] using hpair _ h⟩
  simpa [W] using (iff_of_eq (Setoid.ker_def.1 (hle ho))).1 (by simp [W])

end Canon.UnorientedVirtualTangleDiagram.IsKink

end
