/-
The codes of a tangle without components.
-/
import Canon.Lemmas.Tangle.Raw.Presents
import Canon.Lemmas.Tangle.ExistsMarking
import Canon.Lemmas.Tangle.MatchingPlanar

/-!
# Tangles without components

A tangle with no arc and no closed curve is in generic position, and its codes are the codes
without end points, without crossings and without closed components; such a code is a diagram
code.
-/

open Set

namespace TangleB

/-- A tangle without components has no points. -/
theorem carrier_eq_empty (T : TangleB 0 0) : T.carrier = ∅ := by
  unfold TangleB.carrier
  simp

/-- The diagram of a tangle without components has no crossings. -/
theorem crossings_eq_empty (T : TangleB 0 0) : T.crossings = ∅ := by
  ext c
  simp [TangleB.crossings, T.carrier_eq_empty]

/-- A tangle without components is in generic position. -/
theorem hasGenericProjection_of_isEmpty (T : TangleB 0 0) : T.HasGenericProjection := by
  have hj : T.jets = ∅ := by
    ext j
    simp [TangleB.jets]
  refine ⟨fun j h => ?_, fun j h => ?_, fun p h => ?_⟩
  · rw [hj] at h
    exact absurd h (notMem_empty _)
  · rw [hj] at h
    exact absurd h (notMem_empty _)
  · rw [T.carrier_eq_empty] at h
    exact absurd h (notMem_empty _)

namespace RawPD

/-- Every code of a tangle without components has no crossings and no closed components. -/
theorem Presents.numCrossings_loops_of_isEmpty {T : TangleB 0 0} {D : RawPD 0 0}
    {o : D.Orientation} (h : D.Presents o T) : D.numCrossings = 0 ∧ D.loops = 0 := by
  obtain ⟨-, comp, par, hm⟩ := h
  constructor
  · by_contra hne
    have hpos : 0 < D.numCrossings := Nat.pos_of_ne_zero hne
    have hmem := hm.2.2.2.2.2.1.mapsTo (mem_univ (⟨0, hpos⟩ : Fin D.numCrossings))
    rw [T.crossings_eq_empty] at hmem
    exact absurd hmem (notMem_empty _)
  · rw [hm.2.2.2.2.2.2.2.2.2.2.2.2.2]
    exact Nat.card_eq_zero.2 (Or.inl ⟨fun x => x.1.elim0⟩)

/-- A tangle without components has a code. -/
theorem exists_presents_of_isEmpty (T : TangleB 0 0) :
    ∃ (D : RawPD 0 0) (o : D.Orientation), D.Presents o T :=
  let ⟨P, o, comp, par, h⟩ := exists_marking T T.hasGenericProjection_of_isEmpty (a := 0) (b := 0)
    (Nat.card_eq_zero.2 (Or.inl ⟨fun x => x.1.1.elim0⟩))
    (Nat.card_eq_zero.2 (Or.inl ⟨fun x => x.1.1.elim0⟩))
  ⟨P, o, T.hasGenericProjection_of_isEmpty, comp, par, h⟩

end RawPD

namespace PD

/-- Every code of a tangle without components has no crossings and no closed components. -/
theorem Presents.numCrossings_loops_of_isEmpty {T : TangleB 0 0} {D : PD 0 0}
    {o : D.Orientation} (h : D.Presents o T) : D.numCrossings = 0 ∧ D.loops = 0 :=
  RawPD.Presents.numCrossings_loops_of_isEmpty ((presents_toRaw D o T).2 h)

/-- A tangle without components has a code. -/
theorem exists_presents_of_isEmpty (T : TangleB 0 0) :
    ∃ (D : PD 0 0) (o : D.Orientation), D.Presents o T := by
  obtain ⟨R, o, hR⟩ := RawPD.exists_presents_of_isEmpty T
  have hc : R.numCrossings = 0 := hR.numCrossings_loops_of_isEmpty.1
  have : IsEmpty R.Crossing := ⟨fun c => (Fin.cast hc c).elim0⟩
  have hpl : R.IsPlanar :=
    R.isPlanar_of_isDiagram (τ := id)
      ⟨fun p => rfl, fun p => isEmptyElim p, fun p => isEmptyElim p⟩ fun p => isEmptyElim p
  exact ⟨R.toPD hpl, Orientation.ofRaw (D := R.toPD hpl) o,
    (presents_toRaw (R.toPD hpl) (Orientation.ofRaw (D := R.toPD hpl) o) T).1 hR⟩

end PD

end TangleB
