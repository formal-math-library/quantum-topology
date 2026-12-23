/-
Khovanov homology of the sliced diagrams of the cables of a framed link, as that of satellites.
-/
import Canon.Lemmas.Khovanov.IsoHomology
import Canon.Lemmas.RefinedNotions.Satellite.CableHomology
import Canon.Lemmas.RefinedNotions.Satellite.SlicedCode

/-!
# The values of the satellite functor and the sliced diagrams of cables

The cable of a framed link, its layers read as the rows of a sliced link diagram, has Khovanov's
homology.  It is the homology of the satellite functor on powers of the essential circle.

## Main results

* `RefinedNotions.exists_homology_slicedCable`: **the values are the Khovanov homologies of cables**.
-/

open CategoryTheory FoamCat Diagram Diagram.Sliced

namespace RefinedNotions

/-- An orientation of a diagram is one of every relabelling, with as many crossings of either sign
and the same homology. -/
theorem exists_orientation_of_iso {D D' : PD} (h : D.Iso D') (o : D.Orientation) :
    ∃ o' : D'.Orientation,
      (∀ ε : ℤ, (Finset.univ.filter fun c => D'.sign o' c = ε).card =
        (Finset.univ.filter fun c => D.sign o c = ε).card) ∧
      ∀ i j : ℤ, Nonempty (KhovanovB.homology ℚ D' o' i j ≃ₗ[ℚ] KhovanovB.homology ℚ D o i j) := by
  obtain ⟨e, r, h'⟩ := (PD.iso_iff D D').1 h
  refine ⟨h'.mapOrientation o, h'.card_filter_sign o, fun i j => ?_⟩
  exact ⟨KhovanovB.bracketHomologyEquivOfIso ℚ h' D.isPlanar (by rw [h'.card_filter_sign])
    (by rw [h'.card_filter_sign, h'.card_filter_sign])⟩

/-- **The values of satellites are the Khovanov homologies of the sliced diagrams of cables.** -/
theorem exists_homology_slicedCable {r : ℕ} {T : FramedTangle r [] []}
    {Φ : (Fin r → ShiftedDottedTL ℚ) ⥤ TangleHomotopyCategory ℚ 0}
    (hΦ : IsSatelliteFunctor T Φ (some 0)) (m : Fin r → ℕ) :
    let P := toPD (slicedWord 0 ((cabledDiagram T.layers m).map PlanarPiece.ofLayer))
    ∃ o : P.Orientation,
      ((Finset.univ.filter fun c : Fin P.numCrossings => P.sign o c = 1).card =
          crossingCount 1 (cabledDiagram T.layers m) ∧
        (Finset.univ.filter fun c : Fin P.numCrossings => P.sign o c = -1).card =
          crossingCount (-1) (cabledDiagram T.layers m)) ∧
      ∀ i j : ℤ, Nonempty ((tautologicalHomology ℚ).obj (Φ.obj (powerTuple ℚ 0 m)) (i, j) ≃ₗ[ℚ]
        KhovanovB.homology ℚ P o i (-j)) := by
  obtain ⟨o, h, e⟩ := exists_homology_satellite hΦ m
  obtain ⟨o', h', e'⟩ := exists_orientation_of_iso (D := cableCode T m) (iso_wordCode _ _ _) o
  refine ⟨o', ⟨(by rw [← h.1]; exact_mod_cast h' 1), (by rw [← h.2]; exact_mod_cast h' (-1))⟩,
    fun i j => ?_⟩
  obtain ⟨f⟩ := e i j
  obtain ⟨f'⟩ := e' i (-j)
  exact ⟨f.trans f'.symm⟩

end RefinedNotions
