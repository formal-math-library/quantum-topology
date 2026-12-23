/-
The two maps of the thickened dual fat graph of an ideal triangulation to the surface.
-/
import Canon.Lemmas.Surface.FatGraph.Triangulation
import Canon.Models.Published5.ThickenedDual

/-!
# The thickened dual fat graph of an ideal triangulation: the two maps agree

The classification of mapping classes uses the fat graph `Surface.FatGraph.ofTriangulation` dual to
an ideal triangulation and the homeomorphism `Surface.FatGraph.triangulationHomeomorph` of its
thickening with the surface.  `Published5.dualFatGraph` and `Published5.IsTriangulationHomeomorph`
are the graph and the homeomorphism of the source.  Both graphs have the sides of the triangles as
half-edges; the rotation of the one is the inverse of that of the other.  Both thickenings are glued
from a strip for every half-edge, of height `∞` in the one and `1` in the other, and for the map
`y ↦ y / (1 + y)` between the heights the two maps to the surface are the same.

## Main definitions

* `Links5.thickeningHomeomorph`: the homeomorphism of the two thickenings.

## Main results

* `Links5.opp_dualFatGraph`, `Links5.rot_dualFatGraph`: the two graphs agree.
* `Links5.apply_thickeningHomeomorph`: the two maps to the surface agree.
-/

noncomputable section

open Surface Surface.FatGraph Surface.IdealRealization unitInterval

namespace Links5

variable {S : Type*} [TopologicalSpace S] {F : Type} {E : Type*} (T : IdealTriangulation S F E)
  (hT : ∀ e, T.IsInteriorEdge e)

/-- The side that is glued to the side `h` of a triangle. -/
theorem partner_eq (h : F × Fin 3) : partner T.side h.1 h.2 = (ofTriangulation T hT).τ h :=
  T.eq_otherSide hT (partner_spec (Published5.not_isBoundarySide T hT h.1 h.2)).1
    (partner_spec (Published5.not_isBoundarySide T hT h.1 h.2)).2

/-- The two graphs have the same edges. -/
theorem opp_dualFatGraph (h : F × Fin 3) :
    (Published5.dualFatGraph T).opp (.inl h) = .inl ((ofTriangulation T hT).τ h) :=
  (Published5.dualFatGraph.opp_inl T hT h).trans (congrArg _ (partner_eq T hT h))

/-- The half-edges of a vertex are in the opposite order. -/
theorem rot_dualFatGraph (h : F × Fin 3) :
    (Published5.dualFatGraph T).rot (.inl h) = .inl ((ofTriangulation T hT).σ.symm h) :=
  congrArg Sum.inl <| ((ofTriangulation T hT).σ.eq_symm_apply).2 <| Prod.ext rfl <|
    (add_assoc h.2 1 2).trans (add_zero h.2)

/-- The points of a triangle that the two maps use. -/
theorem spokePoint_eq (k j : Fin 3) (s : I) (y : Set.Ico (0 : ℝ) 1) :
    Published5.spokePoint k j s y = ⟨triangleCoord k j s y, triangleCoord_mem k j s.2 y.2⟩ := by
  refine Subtype.ext (funext fun i => ?_)
  simp only [Published5.spokePoint, triangleCoord]
  split_ifs <;> ring

/-- The two maps agree on every strip. -/
theorem strip_eq (h : F × Fin 3) (t : I) (y : NNReal) :
    Published5.dualFatGraph.strip T h t ⟨vertexFraction y, vertexFraction_mem y⟩ =
      triangulationHomeomorph T hT (Thickening.mk (G := ofTriangulation T hT) h t y) := by
  have e : partner T.side h.1 h.2 = T.otherSide hT h := partner_eq T hT h
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · refine (if_pos ht).trans (Eq.trans ?_ (congrArg T.toHomeomorph (if_pos ht).symm))
    exact congrArg (T.faceMap h.1) (spokePoint_eq ..)
  · refine (if_neg ht).trans (Eq.trans ?_ (congrArg T.toHomeomorph (if_neg ht).symm))
    rw [e]
    exact congrArg (T.faceMap (T.otherSide hT h).1) (spokePoint_eq ..)

/-- The homeomorphism of the two thickened graphs. -/
def thickeningHomeomorph :
    (ofTriangulation T hT).Thickening ≃ₜ (Published5.dualFatGraph T).surface :=
  (triangulationHomeomorph T hT).trans (Published5.triangulationHomeomorph T hT).symm

/-- It takes every strip to the strip of the same half-edge, and shrinks its height. -/
theorem thickeningHomeomorph_mk (h : F × Fin 3) (t : I) (y : NNReal) :
    thickeningHomeomorph T hT (Thickening.mk (G := ofTriangulation T hT) h t y) =
      (Published5.dualFatGraph T).stripPoint (.inl h) t ⟨vertexFraction y, vertexFraction_mem y⟩ :=
  ((Published5.triangulationHomeomorph T hT).symm_apply_eq).2 <| (strip_eq T hT h t y).symm

/-- **The two maps to the surface agree.** -/
theorem apply_thickeningHomeomorph {Φ : (Published5.dualFatGraph T).surface ≃ₜ S}
    (hΦ : Published5.IsTriangulationHomeomorph T Φ) (x : (ofTriangulation T hT).Thickening) :
    Φ (thickeningHomeomorph T hT x) = triangulationHomeomorph T hT x :=
  (congrArg (· (thickeningHomeomorph T hT x)) (hΦ.eq T hT)).trans
    ((Published5.triangulationHomeomorph T hT).apply_symm_apply _)

end Links5
