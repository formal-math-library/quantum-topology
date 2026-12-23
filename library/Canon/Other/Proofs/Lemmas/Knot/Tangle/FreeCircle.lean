import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FillMoves

/-!
# A free circle added to a code

A code with one more free circle has the same crossings and edges; added in a hole, the circle is
one more free circle of the filled code.

## Main definitions

* `Canon.VirtualTangleDiagram.addFreeCircle`

## Main results

* `Canon.ArcCode.orientedFill_isIso_addFreeCircle`
-/

noncomputable section

namespace Canon

namespace VirtualTangleDiagram

variable {b : ℕ}

/-- The code with one more free circle. -/
def addFreeCircle (D : VirtualTangleDiagram b) : VirtualTangleDiagram b :=
  { D with numFreeCircles := D.numFreeCircles + 1 }

/-- A free circle keeps renumberings. -/
theorem IsIso.addFreeCircle {D D' : VirtualTangleDiagram b} (h : D.IsIso D') :
    D.addFreeCircle.IsIso D'.addFreeCircle := by
  obtain ⟨hfree, h⟩ := h
  exact ⟨congrArg (· + 1) hfree, h⟩

/-- A free circle keeps planarity. -/
theorem isPlanar_addFreeCircle {D : VirtualTangleDiagram b} :
    D.addFreeCircle.IsPlanar ↔ D.IsPlanar := by
  have h : D.addFreeCircle.turn = D.turn := funext fun x => by rcases x with x | i <;> rfl
  unfold UnorientedVirtualTangleDiagram.IsPlanar UnorientedVirtualTangleDiagram.numFaces
  rw [h]
  exact Iff.rfl

/-- Only the number of the free circles changes. -/
private theorem circles_eq {T : VirtualTangleDiagram b} {m n : ℕ} (h : n = m) :
    ({ T with numFreeCircles := m } : VirtualTangleDiagram b) = { T with numFreeCircles := n } :=
  h ▸ rfl

end VirtualTangleDiagram

namespace ArcCode

open VirtualTangleDiagram

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {D : ArcCode k l} {s : ∀ i, Fin (k i) → Bool}
  {t : Fin l → Bool}

/-- A circle added in one hole is one more circle of the filled code. -/
theorem orientedFill_isIso_addFreeCircle (hD : D.IsDirected s t)
    {T T' : ∀ i, VirtualTangleDiagram (k i)} {h : ∀ i, (T i).isInward = s i}
    {h' : ∀ i, (T' i).isInward = s i} {i₀ : Fin d} (h₀ : T' i₀ = (T i₀).addFreeCircle)
    (hrest : ∀ i, i ≠ i₀ → T' i = T i) :
    (D.orientedFill hD T' h').IsIso (D.orientedFill hD T h).addFreeCircle := by
  obtain rfl : T' = fun i =>
      { T i with numFreeCircles := (T i).numFreeCircles + if i = i₀ then 1 else 0 } :=
    funext fun i => by
      by_cases hi : i = i₀
      · subst hi
        exact h₀.trans (circles_eq (T := T i) (congrArg ((T i).numFreeCircles + ·) (if_pos rfl)))
      · exact (hrest i hi).trans
          (circles_eq (T := T i) (n := (T i).numFreeCircles + if i = i₀ then 1 else 0)
            ((congrArg ((T i).numFreeCircles + ·) (if_neg hi)).trans (Nat.add_zero _)))
  refine ⟨?_, rfl, Equiv.refl _, fun _ => rfl, fun x => ?_⟩
  · show D.numFreeCircles + ∑ i, ((T i).numFreeCircles + if i = i₀ then 1 else 0) +
        (D.loops fun i => (T i).edge).card =
      D.numFreeCircles + ∑ i, (T i).numFreeCircles + (D.loops fun i => (T i).edge).card + 1
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀, if_pos (Finset.mem_univ _)]
    omega
  · have hid : ∀ z : (Fin (D.orientedFill hD T h).numCrossings × Fin 4) ⊕ Fin l,
        Sum.map (Prod.map (Equiv.refl _) id) id z = z := by rintro (⟨c, a⟩ | o) <;> rfl
    exact (hid _).trans (congrArg _ (hid x).symm)

end ArcCode

end Canon

end
