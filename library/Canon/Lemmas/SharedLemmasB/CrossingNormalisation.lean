import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.WordArcs

/-!
# The complex of an elementary braid and the bracket of a crossing

The normalised complex of an elementary braid is obtained from the formal complex of one crossing
by moving it down by one in both degrees and placing it among the vertical strands.

## Main results

* `SharedLemmasB.nonempty_crossingComplex_iso_crossingBracket`: this comparison.
-/

open CategoryTheory BarNatan

namespace SharedLemmasB

/-- The complex `BarNatan.crossingComplex` of an elementary braid is the operation of the arc
diagram around its crossing on the complex `BarNatan.crossingBracket` of a crossing, moved down by
one in the homological and in the quantum degree. -/
theorem nonempty_crossingComplex_iso_crossingBracket (R : Type) [CommRing R] {n : ℕ} (i : ℕ)
    (hi : i + 1 < n) :
    Nonempty (crossingComplex R i hi ≅
      boundedAboveOperation ((crossingArcs i hi).shiftedDotOp (isDrawable_crossingArcs i hi))
        (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_crossingArcs i hi)) (Or.inl rfl)
        (fun _ => shiftedComplex (ShiftedDotted.shiftBy R 4 (-1)) (-1) (Or.inl rfl)
          (crossingBracket R true))
        fun _ => boundedAbove_holeComplex R) := by
  have := additive_mapMat (oneHoleOp (R := R) (crossingArcs i hi) (isDrawable_crossingArcs i hi))
  obtain ⟨eH⟩ := nonempty_twoTerm_holeEdge_iso (R := R)
    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
  obtain ⟨eC⟩ := nonempty_mapped_holeEdge_iso (R := R) (Or.inl rfl) i hi true (-1)
    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
  have : (Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R 4)) ⋙
      (crossingArcs i hi).shiftedDotOp (isDrawable_crossingArcs i hi)).Additive :=
    oneHoleOp_additive (R := R) _ (isDrawable_crossingArcs i hi)
  obtain ⟨eU⟩ := nonempty_boundedAboveOperation_unique
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_crossingArcs i hi))
    (Or.inl rfl) (holeComplex R) (boundedAbove_holeComplex R)
  exact ⟨eqToIso (crossingComplex_eq_signedCrossing R i hi) ≪≫ eC.symm ≪≫
    ((oneHoleOp (crossingArcs i hi) (isDrawable_crossingArcs i hi)).mapMat_.mapHomologicalComplex
      _).mapIso eH ≪≫ eU.symm⟩

end SharedLemmasB
