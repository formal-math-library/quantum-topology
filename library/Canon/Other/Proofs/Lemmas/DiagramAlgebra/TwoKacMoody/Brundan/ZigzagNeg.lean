import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Omega
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Zigzag

/-!
# The second adjunction on a downward strand

The anti-involution carries the zigzag of the second cup and cap on an upward strand, for the dual
scalars, to the zigzag on a downward strand.

## Main statements

* `Canon.TwoKacMoody.Brundan.cupL_mul_capL_neg`: the zigzag on a downward strand.
-/

noncomputable section

namespace Canon

namespace TwoKacMoody.Brundan

open SignedIndex TwoPresentation CategorifiedQuantumGroup
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k}
  (C : BubbleParameters R P) {lam : X}

/-- The zigzag of the second cup and cap on an upward strand as a congruence of diagrams. -/
lemma congr_cupLDiagram_mul_capLDiagram (i : I) (x : X) :
    (A R P).Congr x [pos i] [pos i]
      ((qA R).whisker k [] [pos i] (cupLDiagram C i (x + R.seqWeight [pos i])) *
        (qA R).whisker k [pos i] [] (capLDiagram C i x)) 1 := by
  have h₁ := whisker_mem_diagrams [] [pos i]
    (cupLDiagram_mem C i (x + R.seqWeight [pos i]))
  have h₂ := whisker_mem_diagrams [pos i] [] (capLDiagram_mem C i x)
  simp only [List.nil_append, List.append_nil, List.cons_append] at h₁ h₂
  refine congr_of_toA (mul_mem_diagrams h₁ h₂) (one_mem_diagrams _) ?_
  have h := cupL_mul_capL_pos (lam := x) C [] i []
  rw [cupLA, capLA, loc_apply, loc_apply] at h
  simp only [List.nil_append, List.append_nil, List.cons_append, RootDatum.seqWeight_nil,
    add_zero] at h
  rw [map_mul, map_one, mul_one, ← mul_assoc]
  refine Eq.trans ?_ h
  rw [toA, e, e, idArrow_mul_toArrows (S := A R P) h₁, idArrow_mul_toArrows (S := A R P) h₂,
    ← idArrow_mul_toArrows (S := A R P) h₂, ← mul_assoc, arrow_mul_idArrow]

/-- The second cup and cap satisfy the zigzag identity on a downward strand. -/
theorem cupL_mul_capL_neg (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    cupLA C lam (u ++ [neg i]) i v * capLA C lam u i (neg i :: v) =
      e R P lam (u ++ neg i :: v) := by
  set μ := lam + R.seqWeight v with hμ
  have hw : lam + (A R P).quiver.pathWeight v = μ := by
    rw [hμ, show (A R P).quiver.pathWeight v = R.seqWeight v from R.toGeneralized_seqWeight v]
  have hμ' : lam + R.seqWeight (neg i :: v) = μ + R.seqWeight [neg i] := by
    rw [hμ]
    simp [RootDatum.seqWeight]
    abel
  have hneg : -(-μ + R.seqWeight [pos i]) = μ + R.seqWeight [neg i] := by
    simp [RootDatum.seqWeight]
    abel
  have hω := omega_congr (congr_cupLDiagram_mul_capLDiagram (dualScalars C) i (-μ))
  have hcup := omega_capLDiagram (dualScalars C) i (-μ)
  have hcap := omega_cupLDiagram (dualScalars C) i (-μ + R.seqWeight [pos i])
  rw [dualScalars_dualScalars, neg_neg] at hcup
  rw [dualScalars_dualScalars, hneg] at hcap
  simp only [omega_mul, omega_whisker, omega_one, flipPath, List.map_cons, List.map_nil,
    SignedIndex.swap, neg_neg] at hω
  have hcap' : (A R P).Congr (μ + (A R P).quiver.pathWeight [neg i]) [neg i, pos i] []
      (omega k R (cupLDiagram (dualScalars C) i (-μ + R.seqWeight [pos i])))
      (capLDiagram C i (μ + R.seqWeight [neg i])) := by
    rwa [show (A R P).quiver.pathWeight [neg i] = R.seqWeight [neg i] from
      R.toGeneralized_seqWeight _]
  have hcup' : (A R P).Congr (μ + (A R P).quiver.pathWeight []) [] [pos i, neg i]
      (omega k R (capLDiagram (dualScalars C) i (-μ))) (cupLDiagram C i μ) := by
    rwa [pathWeight_nil, add_zero]
  have h₁ := whisker_mem_diagrams [neg i] [] (cupLDiagram_mem C i μ)
  have h₂ := whisker_mem_diagrams [] [neg i] (capLDiagram_mem C i (μ + R.seqWeight [neg i]))
  simp only [List.nil_append, List.append_nil, List.cons_append] at h₁ h₂
  have h₃ : (qA R).whisker k [neg i] [] (omega k R (capLDiagram (dualScalars C) i (-μ))) ∈
      (qA R).diagrams k [neg i] [neg i, pos i, neg i] := by
    simpa [SignedIndex.swap] using whisker_mem_diagrams [neg i] []
      (omega_mem (capLDiagram_mem (dualScalars C) i (-μ)))
  have hz : (A R P).Congr (lam + (A R P).quiver.pathWeight v) [neg i] [neg i]
      ((qA R).whisker k [neg i] [] (cupLDiagram C i μ) *
        (qA R).whisker k [] [neg i] (capLDiagram C i (μ + R.seqWeight [neg i]))) 1 := by
    rw [hw]
    refine ((Congr.mul_left h₃ (hcap'.whisker [] [neg i])).trans
      ((hcup'.whisker [neg i] []).mul_right h₂)).symm.trans ?_
    exact hω
  have h := localArrow_eq_of_congr u hz (mul_mem_diagrams h₁ h₂) (one_mem_diagrams _)
  rw [← localArrow_mul (S := A R P) u v h₁, localArrow_one] at h
  have e₁ := loc_whisker (P := P) (lam := lam) u v [neg i] [] [] (cupLDiagram C i μ)
  have e₂ := loc_whisker (P := P) (lam := lam) u v [] [neg i] [neg i, pos i]
    (capLDiagram C i (μ + R.seqWeight [neg i]))
  simp only [List.nil_append, List.append_nil, List.cons_append, loc] at e₁ e₂
  rw [e₁, e₂] at h
  simp only [cupLA, capLA, loc, ← hμ, hμ', e]
  simpa using h

end TwoKacMoody.Brundan

end Canon

end
