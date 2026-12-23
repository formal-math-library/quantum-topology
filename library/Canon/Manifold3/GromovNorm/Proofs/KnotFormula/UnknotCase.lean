/-
The exterior of the unknot is Seifert fibred.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Bridge.Proofs.Knot.TubeExterior
import Canon.Lemmas.Knot.GreatCircleGroup
import Canon.Lemmas.Knot.UnknotSpanningDisc
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Manifold3.Models.SeifertSolidTorus
import Canon.Other.Proofs.Lemmas.Knot.Unknot.Exterior

/-!
# The exterior of the unknot

A tube about an unknot is carried to a tube about the great circle, whose exterior is a solid
torus, so it is Seifert fibred.

## Main results

* `Manifold3.GromovThurston.nonempty_homeomorph_solidTorus_exterior_of_isUnknot`
* `Manifold3.GromovThurston.nonempty_seifertFibration_exterior_of_isUnknot`
-/

noncomputable section

open Set Metric
open scoped Manifold

namespace Manifold3.GromovThurston

/-- The exterior of an unknot is a solid torus. -/
theorem nonempty_homeomorph_solidTorus_exterior_of_isUnknot
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (hU : Canon.IsUnknotInSphere K.carrier) :
    Nonempty (↥T.exterior ≃ₜ closedBall (0 : ℂ) 1 × Circle) := by
  obtain ⟨h, -, hh⟩ := hU
  let T₀ := Knot.SphereTube.tube 0
  let σ := T₀.solidTorus
  have hσ : Canon.IsSmoothTube σ :=
    ⟨T₀.circleTube 0, T₀.isOpenEmbedding_circleTube 0,
      (T₀.isLocalDiffeomorph_circleTube 0).contMDiff,
      fun p => ((T₀.isLocalDiffeomorph_circleTube 0 p).mfderivToContinuousLinearEquiv
        (by simp)).injective, fun _ => rfl⟩
  have hcore : Canon.tubeCore (h.symm ∘ T.solidTorus) = Canon.tubeCore σ := by
    rw [Canon.tubeCore_homeomorph_comp, T.tubeCore_solidTorus, ← hh, ← image_comp, h.symm_comp_self,
      image_id, (Knot.SphereTube.tube 0).tubeCore_solidTorus, Knot.SphereTube.carrier_greatCircle]
    rfl
  obtain ⟨e⟩ := (T.isTube_solidTorus.homeomorph_comp h.symm)
    |>.nonempty_homeomorph_knotExterior_of_isSmoothTube hσ hcore
  let f : ↥T.exterior ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
    (Homeomorph.setCongr T.knotExterior_solidTorus.symm).trans <|
      (Canon.knotExteriorHomeomorph h.symm T.solidTorus).trans <| e.trans <|
        (Homeomorph.setCongr (Knot.SphereTube.tube 0).knotExterior_solidTorus).trans <|
          Knot.SphereTube.exteriorHomeomorph.trans UnknotExterior.homeomorph
  exact ⟨f⟩

/-- The exterior of an unknot is a solid torus, so it is Seifert fibred. -/
theorem nonempty_seifertFibration_exterior_of_isUnknot
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (hU : Canon.IsUnknotInSphere K.carrier) : Nonempty (SeifertFibration ↥T.exterior) := by
  obtain ⟨f⟩ := nonempty_homeomorph_solidTorus_exterior_of_isUnknot T hU
  exact nonempty_seifertFibration_solidTorus.map fun F => F.map f.symm

end Manifold3.GromovThurston
