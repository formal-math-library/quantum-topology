import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RelabelBirthDeath
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SaddleStep

/-!
# Euler characteristics of the surfaces of edges and steps

The surface of an edge or of a saddle has Euler characteristic minus one, that of a birth or a
death one and that of a relabelling zero, in every state.

## Main results

* `ClarkMorrisonWalker.eulerChar_stateSurface_edge` and the same for the steps.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum

variable {D D' : LinkDiagram}

/-- The surfaces along carried points all have the Euler characteristic of one. -/
theorem IsCarried.eulerChar_stateSurface {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {E : Type}
    [Fintype E] {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
    {q : E → Option (MarkedPoint D'.toUnorientedDiagram)} {slot : Fin D.numCrossings × Fin 4 → E}
    (h : IsCarried σ p q slot) {join : EndPoint D D' → EndPoint D D' → Prop}
    (hjoin : ∀ z z', join z z' ↔
      ∃ e P Q, z = inl P ∧ z' = inr Q ∧ p e = some P ∧ q e = some Q)
    {d : ℤ} (hd : ∑ e, cylinderWeight σ p q ∅ ((∅ : Finset (Fin D.numCrossings)).image σ) e =
      4 * d) (B : Finset (Fin D.numCrossings)) {B' : Finset (Fin D'.numCrossings)}
    (hB' : B' = B.image σ) :
    (stateSurface (isSeamPairing_crossingMate σ B B') join).eulerChar = d := by
  subst hB'
  have := (h.isPointSurface B (B.image σ) hjoin).four_mul_eulerChar
  rw [h.cylinderWeight_image B ∅, hd] at this
  omega

/-- The surface of an edge has Euler characteristic minus one. -/
theorem eulerChar_stateSurface_edge {B C : Finset (Fin D.numCrossings)} (h : B ⋖ C) :
    (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B C) (samePoint D)).eulerChar =
      -1 := by
  obtain ⟨c, hc, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
  have := ((isCarried_self D).isPointSurface B (insert c B)
    (isCarried_self D).samePoint_iff).four_mul_eulerChar
  have hw : ∑ e : MarkedPoint D.toUnorientedDiagram,
      cylinderWeight (Equiv.refl _) some some B (insert c B) e = -4 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single c (fun x _ hx => ?_)
      (fun hn => absurd (Finset.mem_univ _) hn)]
    · cases hp : D.isPositive c <;> simp [cylinderWeight, IsDisorientedAt, hc, hp]
    · refine Finset.sum_eq_zero fun i _ => ?_
      simp [cylinderWeight, IsDisorientedAt, hx]
  omega

/-- The surface of a relabelling has Euler characteristic zero. -/
theorem eulerChar_stateSurface_relabel (M : D.Relabelling D') (B : Finset (Fin D.numCrossings)) :
    (stateSurface (isSeamPairing_crossingMate M.crossing B (B.image M.crossing))
      (alongMap M.point)).eulerChar = 0 := by
  refine (isCarried_relabel M).eulerChar_stateSurface (fun z z' => ⟨?_, ?_⟩) ?_ B rfl
  · rintro ⟨x, hz, hz'⟩
    exact ⟨x, x, _, hz, hz', rfl, rfl⟩
  · rintro ⟨e, P, Q, hz, hz', hP, hQ⟩
    obtain rfl := Option.some.inj hP
    obtain rfl := Option.some.inj hQ
    exact ⟨e, hz, hz'⟩
  · refine Finset.sum_eq_zero fun e _ => ?_
    rcases e with x | i <;> simp [cylinderWeight, IsDisorientedAt, M.isPositive_eq]

/-- The surface of a birth has Euler characteristic one. -/
theorem eulerChar_stateSurface_birth (B : Finset (Fin D.numCrossings)) :
    (stateSurface (isSeamPairing_crossingMate (D := D) (D' := D.addCircle) (Equiv.refl _) B B)
      (MovieStep.birthJoin D)).eulerChar = 1 := by
  have := (isCarried_birth D).eulerChar_stateSurface (join := MovieStep.birthJoin D)
    (fun z z' => ⟨fun ⟨x, hz, hz'⟩ => ⟨_, x, _, hz, hz', keptOf_eq_some_iff.2 rfl, rfl⟩,
      fun ⟨e, P, Q, hz, hz', hP, hQ⟩ => ⟨P, hz, hz'.trans (congrArg inr
        ((Option.some.inj hQ).symm.trans (keptOf_eq_some_iff.1 hP)))⟩⟩)
    (sum_cylinderWeight_birth D) B (B' := B) Finset.image_id.symm
  exact this

/-- The surface of a death has Euler characteristic one. -/
theorem eulerChar_stateSurface_death (B : Finset (Fin D.numCrossings)) :
    (stateSurface (isSeamPairing_crossingMate (D := D.addCircle) (D' := D) (Equiv.refl _) B B)
      (MovieStep.deathJoin D)).eulerChar = 1 := by
  have := (isCarried_death D).eulerChar_stateSurface (join := MovieStep.deathJoin D)
    (fun z z' => ⟨fun ⟨x, hz, hz'⟩ => ⟨_, _, x, hz, hz', rfl, keptOf_eq_some_iff.2 rfl⟩,
      fun ⟨e, P, Q, hz, hz', hP, hQ⟩ => ⟨Q, hz.trans (congrArg inl
        ((Option.some.inj hP).symm.trans (keptOf_eq_some_iff.1 hQ))), hz'⟩⟩)
    (sum_cylinderWeight_death D) B (B' := B) Finset.image_id.symm
  exact this

/-- The surface of a saddle has Euler characteristic minus one. -/
theorem eulerChar_stateSurface_saddle (band : D.SaddleBand) (B : Finset (Fin D.numCrossings)) :
    (stateSurface (isSeamPairing_crossingMate (D := D) (D' := D.saddle band) (Equiv.refl _) B B)
      (MovieStep.saddleJoin band)).eulerChar = -1 := by
  have := (BandStrands.isPointSurface_saddle band B).four_mul_eulerChar
  simp only [BandStrands.bandWeight, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  omega

end Canon.ClarkMorrisonWalker

end
