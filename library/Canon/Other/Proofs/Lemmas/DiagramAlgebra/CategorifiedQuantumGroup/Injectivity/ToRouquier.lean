import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Cyclic
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Iso

/-!
# The map to Rouquier's algebra

For cyclic parameters the bubble scalars one turn the relations of the cyclic categorified quantum
group into those with unit bubbles, so the map from the former to Rouquier's graded algebra is one
from the categorified quantum group.

## Main definitions

* `Canon.CategorifiedQuantumGroup.toRouquier`: the map.

## Main statements

* `Canon.CategorifiedQuantumGroup.respects_toRouquier`: it respects the relations.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I}

namespace CategorifiedQuantumGroup

open TwoPresentation

variable (R : RootDatum D X) (P : KLRParameters D k) [P.IsCyclic]

/-- The bubble scalars one. -/
def unitBubbles : BubbleParameters R P where
  c _ _ := 1
  c_add_root _ i j := by rw [P.t_eq_one, one_mul]

variable {R P}

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma scaledClockwiseBubble_unitBubbles (i : I) (x : X) (j : ℕ) :
    scaledClockwiseBubble (unitBubbles R P) i x j = clockwiseBubble k R i x j := by
  unfold scaledClockwiseBubble clockwiseBubble
  split_ifs
  · rfl
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j <;> rw [fakeScaledClockwiseBubble, fakeClockwiseBubble]
      · simp [unitBubbles]
      · simp only [unitBubbles, Units.val_one, neg_smul, one_smul]
        congr 1
        exact Finset.sum_congr rfl fun l _ => by rw [← ih l l.2 (by omega)]; rfl

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma scaledCounterclockwiseBubble_unitBubbles (i : I) (x : X) (j : ℕ) :
    scaledCounterclockwiseBubble (unitBubbles R P) i x j = counterclockwiseBubble k R i x j := by
  unfold scaledCounterclockwiseBubble counterclockwiseBubble
  split_ifs
  · rfl
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j <;> rw [fakeScaledCounterclockwiseBubble, fakeCounterclockwiseBubble]
      · simp [unitBubbles]
      · simp only [unitBubbles, inv_one, Units.val_one, neg_smul, one_smul]
        congr 1
        exact Finset.sum_congr rfl fun l _ => by rw [← ih l l.2 (by omega)]; rfl

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- With unit scalars every relation of the categorified quantum group is a cyclic one. -/
lemma LocalRelation.cyclicRelation {x : X} {s t : SignedSequence I}
    {a b : (quiver R).DiagramAlgebra k} (h : LocalRelation R P x s t a b) :
    CyclicRelation (unitBubbles R P) x s t a b := by
  have hu : ∀ y i, (unitBubbles R P).c y i = 1 := fun _ _ => rfl
  have hb := @scaledClockwiseBubble_unitBubbles (R := R) (P := P)
  have hb' := @scaledCounterclockwiseBubble_unitBubbles (R := R) (P := P)
  cases h with
  | zigzagLeft s => exact .zigzagLeft x s
  | zigzagRight s => exact .zigzagRight x s
  | dotCyclicLeft i => exact .dotCyclicLeft x i
  | dotCyclicRight i => exact .dotCyclicRight x i
  | crossCyclicRight i j =>
    simpa [hu] using CyclicRelation.crossCyclicRight (C := unitBubbles R P) x i j
  | crossCyclicLeft i j =>
    simpa [hu] using CyclicRelation.crossCyclicLeft (C := unitBubbles R P) x i j
  | nilHeckeLeft i => exact .nilHeckeLeft x i
  | nilHeckeRight i => exact .nilHeckeRight x i
  | dotSlideLeft h => exact .dotSlideLeft x h
  | dotSlideRight h => exact .dotSlideRight x h
  | crossSquare i j => exact .crossSquare x i j
  | braid i j l h => exact .braid x i j l h
  | braidDifference h => exact .braidDifference x h
  | mixedEF h => simpa [hu] using CyclicRelation.mixedEF (C := unitBubbles R P) x h
  | mixedFE h => simpa [hu] using CyclicRelation.mixedFE (C := unitBubbles R P) x h
  | clockwiseNegative i m h => exact .clockwiseNegative x i m h
  | counterclockwiseNegative i m h => exact .counterclockwiseNegative x i m h
  | clockwiseDegreeZero i h =>
    simpa [hu] using CyclicRelation.clockwiseDegreeZero (C := unitBubbles R P) x i h
  | counterclockwiseDegreeZero i h =>
    simpa [hu] using CyclicRelation.counterclockwiseDegreeZero (C := unitBubbles R P) x i h
  | curlRight i =>
    simpa [hu, hb, hb'] using CyclicRelation.curlRight (C := unitBubbles R P) x i
  | curlLeft i =>
    simpa [hu, hb, hb'] using CyclicRelation.curlLeft (C := unitBubbles R P) x i
  | decomposeEF i =>
    simpa [hu, hb, hb'] using CyclicRelation.decomposeEF (C := unitBubbles R P) x i
  | decomposeFE i =>
    simpa [hu, hb, hb'] using CyclicRelation.decomposeFE (C := unitBubbles R P) x i

variable (R P)

/-- The map of the categorified quantum group to Rouquier's graded algebra on generators. -/
def toRouquier : GeneratorMap (presentation R P) (TwoKacMoody.Brundan.A R P) where
  pathWeight_eq := (TwoKacMoody.Brundan.fromCyclic (unitBubbles R P)).pathWeight_eq
  map := TwoKacMoody.Brundan.fromImage (unitBubbles R P)
  map_mem := TwoKacMoody.Brundan.fromImage_mem (unitBubbles R P)

/-- The relations of the categorified quantum group hold in Rouquier's algebra. -/
theorem respects_toRouquier : (toRouquier R P).Respects := by
  rintro x s t _ ⟨a, b, h, rfl⟩
  exact TwoKacMoody.Brundan.respects_fromCyclic (unitBubbles R P) x s t _
    ⟨a, b, h.cyclicRelation, rfl⟩

end CategorifiedQuantumGroup

end Canon

end
