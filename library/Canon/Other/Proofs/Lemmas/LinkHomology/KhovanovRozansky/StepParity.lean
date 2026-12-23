import Canon.Other.Proofs.Lemmas.Knot.SaddleComponents
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Degree
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Resolution

/-!
# Morse moves change the parity of the resolutions

The parity of the number of Seifert circles is that of the components and crossings together, so
a birth, a death and a saddle, which keep the crossings and change the components by one, change
it. So the odd maps of these steps have the parity of the change.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram}

/-- The parity of the resolutions is that of the crossings and components together. -/
lemma resolutionParity_eq (D : LinkDiagram) :
    resolutionParity D = (D.numCrossings + D.numComponents : ℕ) := by
  refine (ZMod.natCast_eq_natCast_iff' _ _ 2).2 ?_
  have h := D.even_numSeifertCircles_add
  rw [Nat.even_iff] at h
  omega

private lemma resolutionParity_eq_add_one (hc : D'.numCrossings = D.numCrossings)
    (hk : D'.numComponents + 1 = D.numComponents ∨ D'.numComponents = D.numComponents + 1) :
    resolutionParity D' = resolutionParity D + 1 := by
  rw [resolutionParity_eq, resolutionParity_eq, hc, ← Nat.cast_one, ← Nat.cast_add,
    ZMod.natCast_eq_natCast_iff']
  omega

/-- A new circle changes the parity. -/
lemma resolutionParity_addCircle (D : LinkDiagram) :
    resolutionParity D.addCircle = resolutionParity D + 1 :=
  resolutionParity_eq_add_one rfl (.inr (Nat.add_assoc _ _ _).symm)

/-- A saddle changes the parity. -/
lemma resolutionParity_saddle (D : LinkDiagram) (b : D.SaddleBand) :
    resolutionParity (D.saddle b) = resolutionParity D + 1 :=
  resolutionParity_eq_add_one rfl (D.numComponents_saddle b)

end Canon.LinkHomology.KhovanovRozansky

end
