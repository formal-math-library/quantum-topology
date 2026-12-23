import Canon.Bridge.Proofs.Knot.DoubleTwist
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Double twist knots in space and in the sphere: the two definitions agree

A link in space with period one is a double twist link `J(k, l)` when it has, without directions,
the double twist diagram (`Canon.Link.IsDoubleTwist`); a link in the 3-sphere is one when it is
isotopic to a link in space that has the diagram with some direction (`Knot.IsDoubleTwist`). For a
link in space the two say the same: `SharedLemmasB.DoubleTwistKnots.isDoubleTwist_iff`. So do the two
definitions of the knot `5₂` (`SharedLemmasB.DoubleTwistKnots.isFiveTwo_iff`) and those of the knot
`6₁` (`SharedLemmasB.DoubleTwistKnots.isSixOne_iff`).
-/

open scoped Manifold

namespace SharedLemmasB.DoubleTwistKnots

/-- A link in space is the double twist link `J(k, l)` in period one exactly when its image in the
3-sphere is the double twist link `J(k, l)`. -/
theorem isDoubleTwist_iff (k l : ℤ) {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toPeriodOne.IsDoubleTwist k l ↔ Knot.IsDoubleTwist k l L.toSphere := by
  have hD := Knot.isIso_doubleTwistDiagram_toUnoriented k l
  have h : (∃ o, (Knot.doubleTwistDiagram k l).IsDiagramOf o L) ↔
      L.toPeriodOne.IsDoubleTwist k l :=
    Diagram.PD.exists_isDiagramOf_iff_represents.trans
      ⟨fun h => h.of_isIso hD, fun h => h.of_isIso hD.symm⟩
  rw [← h]
  refine exists_congr fun o => ⟨fun ho => ⟨L, .refl _, ho⟩, ?_⟩
  rintro ⟨L', hL, ho⟩
  exact ho.of_isotopic (Knot.Link.isotopic_toSphere_iff.1 hL).symm

/-- A knot in space is the knot `5₂` in period one exactly when its image in the 3-sphere is the
knot `5₂`. -/
theorem isFiveTwo_iff (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.toPeriodOneKnot.IsFiveTwo ↔ Knot.IsFiveTwo K.toSphere :=
  or_congr (isDoubleTwist_iff 2 (-3) K) (isDoubleTwist_iff (-2) 3 K)

/-- A knot in space is the knot `6₁` in period one exactly when its image in the 3-sphere is the
knot `6₁`. -/
theorem isSixOne_iff (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.toPeriodOneKnot.IsSixOne ↔ Knot.IsSixOne K.toSphere :=
  or_congr (isDoubleTwist_iff 2 (-4) K) (isDoubleTwist_iff (-2) 4 K)

end SharedLemmasB.DoubleTwistKnots
