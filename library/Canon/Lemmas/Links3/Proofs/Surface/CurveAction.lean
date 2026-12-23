import Canon.Lemmas.Links3.Proofs.Surface.SmoothCurve
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Puncture
import Canon.Published3.Surface.CurveAction

/-!
# The action of diffeomorphisms on the curves of a punctured surface

Let `M` be a surface with a finite set `P` of marked points.  The official action
`Published3.curveAction` sends a simple closed curve of `M ∖ P`, as a set of points, to its image
under a homeomorphism that maps `P` onto itself.  `Canon.QuantumRep.mapCurve` sends a smooth
simple closed curve of `M ∖ P`, with its parameter, to its image under a diffeomorphism that maps
`P` onto itself.

The two actions agree: the set of points of the image of a smooth curve is the official image of its
set of points.
-/

open TopologicalSpace
open scoped Manifold ContDiff

namespace Published3.Links.CurveAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  {P : Finset M}

/-- The set of points of a smooth simple closed curve of `M ∖ P`, as a simple closed curve of `M`
that contains no point of `P`. -/
def points (γ : Canon.SimpleClosedCurve I (Canon.QuantumRep.puncturedOpens P)) :
    PuncturedCurve (P : Set M) :=
  ⟨Subtype.val '' γ.range,
    (SmoothDiagram.isSimpleClosedCurve_range γ).image Topology.IsEmbedding.subtypeVal,
    Set.disjoint_left.2 fun _ ⟨y, _, hy⟩ h => y.2 (hy ▸ h)⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {o : Canon.ManifoldOrientation I M}

/-- A diffeomorphism that carries `P` onto itself, among the homeomorphisms that do so. -/
def toPreserving :
    Canon.markedDiffeomorphismGroup o (P : Set M) →* Homeomorph.preserving (P : Set M) :=
  Subgroup.inclusion fun _ h => h.2.2

/-- **The action on simple closed curves.**  The image of a smooth simple closed curve under a
diffeomorphism of the punctured surface has the same points as the official image. -/
theorem points_mapCurve (f : Canon.markedDiffeomorphismGroup o (P : Set M))
    (γ : Canon.SimpleClosedCurve I (Canon.QuantumRep.puncturedOpens P)) :
    points (Canon.QuantumRep.mapCurve f γ) =
      curveAction (P : Set M) (toPreserving f) (points γ) := by
  refine Subtype.ext ?_
  show Subtype.val '' Set.range (Canon.QuantumRep.puncturedMap f ∘ γ.toFun) =
    (f : M ≃ₜ M) '' (Subtype.val '' Set.range γ.toFun)
  rw [← Set.range_comp, ← Set.range_comp, ← Set.range_comp]
  rfl

end Published3.Links.CurveAction
