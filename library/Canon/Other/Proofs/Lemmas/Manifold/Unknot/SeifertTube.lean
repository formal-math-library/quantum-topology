import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube
import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The Seifert-framed tube about the unit circle

The standard tube about the unit circle in `ℝ³` is oriented, and its longitude bounds above the
plane of the circle.
-/

noncomputable section

open Topology Module Set
open scoped _root_.Manifold ContDiff

namespace Canon.UnknotTube

theorem lift_eq : UnknotTube.lift = tube ∘ solidTorusCoord := by
  funext v
  simp [UnknotTube.lift, tube, solidTorusCoord, Circle.coe_exp]

theorem isPositiveFrame_standard_single (p : V) :
    IsPositiveFrame ((standardOrientation 3).orient p)
      fun i => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) := by
  have h := isPositiveFrame_orientation_self ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm))
  convert h using 1
  · rfl
  · funext i
    simp

/-- The tube is an oriented tube about the unit circle. -/
theorem isOrientedTube_tube : IsOrientedTube (standardOrientation 3) knot tube where
  isOpenEmbedding := isOpenEmbedding_tube
  isLocalDiffeomorph := isLocalDiffeomorph_tube
  range_core := range_core
  orientation v := by
    refine ⟨finrank_euclideanSpace_fin, ?_⟩
    rw [← lift_eq]
    obtain ⟨_, h⟩ := preserves_lift v
    have := (h _).1 (isPositiveFrame_standard_single v)
    rwa [show lift v = tube (solidTorusCoord v) by rw [lift_eq]; rfl] at this

/-- The tube is Seifert framed: its longitude bounds above the plane. -/
theorem isSeifertFramedTube_tube : IsSeifertFramedTube (standardOrientation 3) knot tube := by
  refine ⟨isOrientedTube_tube, ?_⟩
  let H : Set V := {p | 0 < p 2}
  have hH : Convex ℝ H := by
    apply convex_halfSpace_gt
    exact (coord 2).toLinearMap.isLinear
  have hne : H.Nonempty := ⟨point 0 1, by simp [H]⟩
  have := hH.contractibleSpace hne
  let ι : C(↥H, ↥knotᶜ) :=
    ⟨fun p => ⟨p.1, fun h => (ne_of_gt p.2) h.1⟩, continuous_subtype_val.subtype_mk _⟩
  have hpos : ∀ z : Circle, tube (z, 1) ∈ H := fun z => by
    show 0 < tube (z, 1) 2
    rw [tube_two]; simpa using den_pos 1
  let γ : C(Circle, ↥H) :=
    ⟨fun z => ⟨tube (z, 1), hpos z⟩,
      (contMDiff_tube.continuous.comp (by fun_prop : Continuous
        fun z : Circle => (z, (1 : ℂ)))).subtype_mk
        hpos⟩
  have e : isOrientedTube_tube.longitude = ι.comp γ := rfl
  show IsNullHomologousCurve _
  rw [e]
  show abelianizedClass (FundamentalGroup.map (ι.comp γ) 1 (FundamentalGroup.fromPath
    ⟦circlePath⟧)) =
    0
  rw [show FundamentalGroup.map (ι.comp γ) 1 (FundamentalGroup.fromPath ⟦circlePath⟧) =
    FundamentalGroup.map ι (γ 1) (curveClass γ) from rfl,
    show FundamentalGroup.map ι (γ 1) (curveClass γ) = 1 by
      rw [Subsingleton.elim (curveClass γ) (1 : FundamentalGroup ↥H (γ 1))]
      exact map_one _]
  simp [abelianizedClass]
  rfl

end Canon.UnknotTube

end
