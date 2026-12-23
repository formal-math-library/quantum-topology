/-
A film for the flat brane whose chain crosses the Lagrangian.
-/
import Canon.Geometry.SkeinCount.Brane.Linking
import Canon.Lemmas.SkeinCount.Linking.Circle

/-!
# The half-plane as a film

The half-plane `{x₁ ≤ 0, x₂ = 0}` is a film for the flat brane whose chain comes back to `ℝ³` in the
third axis.

## Main definition

* `SkeinsOnBranes.Flat.film`: the film.
-/

open Module Set
open SkeinCount.Flat (Part)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Flat

/-- The third axis, downwards, bounds the half-plane. -/
theorem isBoundedAt (s : ℝ) (q : EuclideanHalfSpace 2) :
    crossed.IsBoundedAt s filmOrientation filmMap q (Sum.inr (crossingPoint (q.val 1))) := by
  obtain ⟨e, c, he, hc, h0, h⟩ := exists_frames s q
  refine ⟨finrank_three_add_one, e, c, he, hc, h0.trans ?_, h⟩
  rw [if_pos (show filmOrientation.toFun q = halfPlaneFrame.orientation from rfl), one_smul]

/-- The chain comes back to `ℝ³` where the four-space does. -/
theorem mem_crossing {s : ℝ} {q : crossed.Chain × EuclideanSpace ℝ (Fin 3)} :
    q ∈ crossed.crossing s ↔ ∃ v, q.1 = Sum.inr v ∧ crossing v = real q.2 :=
  mem_closure_iff

/-- **The half-plane `{x₁ ≤ 0, x₂ = 0}`** with the weight two, a film for the brane whose chain
crosses `ℝ³`. -/
def film : crossed.Film where
  chainComponent := .const _ (0 : EuclideanSpace ℝ (Fin 3))
  chainComponent_boundaryParam _ := Subsingleton.elim _ _
  carrier := EuclideanHalfSpace 2
  orientation := filmOrientation
  weight := .const _ 2
  component := .const _ (0 : EuclideanSpace ℝ (Fin 3))
  toFun _ := filmMap
  contMDiff_toFun := contMDiff_filmMap.comp contMDiff_snd
  isProperMap_toFun := isProperMap_id.prodMap isProperMap_filmMap
  exists_boundary_equiv s := (exists_boundary_equiv s).imp fun e he b => by
    have h := he b
    exact ⟨(congrArg Prod.snd h), congrArg (fun q => crossed.chainWeight q.1) h, rfl,
      (congrArg Prod.fst h).symm ▸ isBoundedAt s b.1⟩

/-- The number of points of the circle on the half-plane. -/
theorem curveNumber_circle {p : ℝ} (hp : 0 ≤ p) (s : ℝ) : film.curveNumber s (circle p) =
    if p ≤ 1 then Finsupp.single ((0 : EuclideanSpace ℝ (Fin 3)) : ConnectedComponents _) (-2)
      else 0 :=
  finsum_circle _ 2 hp

end SkeinsOnBranes.Flat
