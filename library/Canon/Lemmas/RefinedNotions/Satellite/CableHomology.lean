/-
Khovanov homology of the cables of a framed link, as the homology of its satellites.
-/
import Canon.Lemmas.RefinedNotions.Satellite.CableCode
import Canon.Lemmas.RefinedNotions.Satellite.CodeOrientation

/-!
# The values of the satellite functor of a framed link

The homology of the satellite functor of a framed link, with nothing off, takes powers of the
essential circle to the Khovanov homology of the directed cable.

## Main results

* `RefinedNotions.exists_homology_satellite`: **the values are Khovanov homologies**.
-/

open CategoryTheory FoamCat Diagram

namespace RefinedNotions

/-- The homology of the bracket in one bidegree as Khovanov homology in the shifted one. -/
theorem nonempty_equiv_homology {R : Type} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {D : PD} {o : D.Orientation} {i j a b : ℤ}
    (h : Nonempty (M ≃ₗ[R] KhovanovB.bracketHomology R D a b))
    (ha : a = i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (hb : b = j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
      2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) :
    Nonempty (M ≃ₗ[R] KhovanovB.homology R D o i j) := by
  subst ha hb
  exact h

/-- **The values of satellites are the Khovanov homologies of cables**: the directions of the
parallels orient the code of the cable, and the satellite of a framed link coloured by powers of the
essential circle has in the bidegree `(i, j)` its Khovanov homology `H^{i,-j}`. -/
theorem exists_homology_satellite {r : ℕ} {T : FramedTangle r [] []}
    {Φ : (Fin r → ShiftedDottedTL ℚ) ⥤ TangleHomotopyCategory ℚ 0}
    (hΦ : IsSatelliteFunctor T Φ (some 0)) (m : Fin r → ℕ) :
    ∃ o : (cableCode T m).Orientation,
      ((Finset.univ.filter fun c : Fin (cableCode T m).numCrossings =>
        (cableCode T m).sign o c = 1).card = crossingCount 1 (cabledDiagram T.layers m) ∧
      (Finset.univ.filter fun c : Fin (cableCode T m).numCrossings =>
        (cableCode T m).sign o c = -1).card = crossingCount (-1) (cabledDiagram T.layers m)) ∧
      ∀ i j : ℤ, Nonempty ((tautologicalHomology ℚ).obj (Φ.obj (powerTuple ℚ 0 m)) (i, j) ≃ₗ[ℚ]
        KhovanovB.homology ℚ (cableCode T m) o i (-j)) := by
  obtain ⟨o, h⟩ : ∃ o : (cableCode T m).Orientation,
      (Finset.univ.filter fun c : Fin (cableCode T m).numCrossings =>
        (cableCode T m).sign o c = 1).card = crossingCount 1 (cabledDiagram T.layers m) ∧
      (Finset.univ.filter fun c : Fin (cableCode T m).numCrossings =>
        (cableCode T m).sign o c = -1).card = crossingCount (-1) (cabledDiagram T.layers m) :=
    exists_orientation_wordCode (cabledDiagram T.layers m)
      (isPath_cabledDiagram m T.isPath) (fits_of_isPath (isPath_cabledDiagram m T.isPath)).1
      (fits_of_isPath (isPath_cabledDiagram m T.isPath)).2
  refine ⟨o, h, fun i j => nonempty_equiv_homology
    (nonempty_homology_satellite_bracket hΦ 0 m i j) ?_ ?_⟩
  · rw [h.2]
    simp
  · rw [h.1, h.2]
    simp

end RefinedNotions
