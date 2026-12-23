/-
Closed oriented 3-manifolds with chart signs and with oriented tangent spaces.
-/
import Canon.AlgebraicTopology.InstantonFloer.Functor
import Canon.Bordism.Basic
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation

/-!
# Two forms of a closed oriented 3-manifold

Instanton homology has `InstantonFloer.OrientedThreeManifold`, whose orientation is a sign for
the preferred chart at each point; the bordism category of dimension four has the objects
`BordismB.ClosedOrientedManifold 3`, whose orientation is one of the tangent spaces.  The
connected objects of the second kind are the objects of the first kind, and the same maps
preserve the orientations.

## Main results

* `SharedLemmasB.OrientedThreeManifolds.signsEquiv`: chart signs are orientations of the tangent
  spaces.
* `SharedLemmasB.OrientedThreeManifolds.equiv`: the two kinds of 3-manifolds.
* `SharedLemmasB.OrientedThreeManifolds.preserves_iff`: the maps which preserve orientation.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.OrientedThreeManifolds

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- An orientation by signs of the preferred charts is the same as an orientation of the tangent
spaces: the sign is `1` where the chart preserves the orientation. -/
def signsEquiv : HQFT.ManifoldOrientation I M ≃ Manifold.Orientation I M where
  toFun o := o.toOrientation
  invFun := DefectTQFT.SphereCobordism.ofOrientation
  left_inv o := by
    obtain ⟨s, hs⟩ := o
    simp only [DefectTQFT.SphereCobordism.ofOrientation]
    congr 1
    funext m
    rcases Int.units_eq_one_or (s m) with h | h
    · exact (if_pos (if_pos h)).trans h.symm
    · refine (if_neg fun he => ?_).trans h.symm
      have hne : s m ≠ 1 := h ▸ by decide
      exact Module.Ray.ne_neg_self _ ((if_neg hne).symm.trans he).symm
  right_inv := DefectTQFT.SphereCobordism.toOrientation_ofOrientation

/-- The objects of instanton homology are the connected objects of the oriented bordism category
of dimension four. -/
def equiv : InstantonFloer.OrientedThreeManifold ≃
    {M : BordismB.ClosedOrientedManifold 3 // ConnectedSpace M.carrier} where
  toFun M := ⟨{ carrier := M.Y, orientation := signsEquiv M.orientation }, M.connectedSpace⟩
  invFun M :=
    let _ := M.2
    { Y := M.1.carrier, orientation := signsEquiv.symm M.1.orientation }
  left_inv M := by simp
  right_inv M := by simp

/-- A map preserves the orientations of the one kind exactly when it preserves those of the
other. -/
theorem preserves_iff (M N : InstantonFloer.OrientedThreeManifold) (f : M.Y → N.Y) :
    (equiv M).1.orientation.Preserves (equiv N).1.orientation f ↔
      M.orientation.IsPreserving N.orientation f :=
  forall_congr' fun m => HQFT.ManifoldOrientation.preservesAt_toOrientation_iff _ _ m

end SharedLemmasB.OrientedThreeManifolds

end
