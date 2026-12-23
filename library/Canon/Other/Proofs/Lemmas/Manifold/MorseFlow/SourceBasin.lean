import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.SaddleArc
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BasinChart
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ConeCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LowEquiv

/-!
# The basin of the source as space with the radial flow

The linear chart at the source, carried along the flow, identifies space with the set of points
that come from the source, the dilation by `exp t` with the time `t` map. A linear change of
coordinates moves finitely many given points off the distinguished ray.

## Main definitions

* `HeegaardFlow.IsBasinChart H E`: such an identification, preserving orientations.

## Main results

* `HeegaardFlow.exists_isBasinChart_offRay`.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

namespace HeegaardFlow

variable {M : ClosedOrientedManifold 3} (H : HeegaardFlow M)

/-- An identification of space with the basin of the source, preserving orientations, which turns
dilations into the flow. -/
structure IsBasinChart (E : EuclideanSpace ℝ (Fin 3) → M.carrier) : Prop
    extends IsBasinMap H.flow H.source E where
  /-- It preserves orientations. -/
  positive : ∀ y, PreservesOrientationAt (standardOrientation 3) M.orientation E y

namespace IsBasinChart

variable {H} {E : EuclideanSpace ℝ (Fin 3) → M.carrier} (hE : H.IsBasinChart E)
include hE

/-- The source is the only point of the basin with preimage zero. -/
theorem invFun_eq_zero_iff {x : M.carrier} (hx : x ∈ range E) :
    invFun E x = 0 ↔ x = H.source := by
  obtain ⟨y, rfl⟩ := hx
  rw [leftInverse_invFun hE.injective, ← hE.map_zero, hE.injective.eq_iff]

/-- The inverse preserves orientations. -/
theorem preservesOrientationAt_invFun {x : M.carrier} (hx : x ∈ range E) :
    PreservesOrientationAt M.orientation (standardOrientation 3) (invFun E) x := by
  obtain ⟨y, rfl⟩ := hx
  exact (hE.positive y).of_comp_right
    ((preservesOrientationAt_id y).congr
      (.of_forall fun z => leftInverse_invFun hE.injective z))
    ((hE.isLocalDiffeomorphAt_invFun (mem_range_self y)).mdifferentiableAt (by simp))
    ((hE.isLocalDiffeomorph y).mdifferentiableAt (by simp))

/-- A positive linear change of coordinates gives another identification. -/
theorem comp_linearEquiv {L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : 0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] _).toLinearMap) :
    H.IsBasinChart (E ∘ L) where
  toIsBasinMap := hE.toIsBasinMap.comp_linearEquiv L
  positive y := by
    refine (hE.positive _).comp ?_ ((hE.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      L.differentiableAt.mdifferentiableAt
    rw [GraphSplitting.preservesOrientationAt_iff_det_pos, ContinuousLinearEquiv.fderiv]
    exact hL

end IsBasinChart

/-- The basin of the source has such an identification. -/
theorem exists_isBasinChart : ∃ E, H.IsBasinChart E := by
  obtain ⟨φ, hφ, hpos, -⟩ := GraphSplitting.exists_positive_chart H.toLinearZeroFlow
    M.orientation (H.mem_zeros_zero_iff.2 (rfl : H.source = _))
  obtain ⟨E, hE, hnear⟩ := hφ.exists_isBasinMap H.isFlow H.contMDiff_field
  exact ⟨E, hE, fun y => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun z _ => (hE.isLocalDiffeomorph z).contMDiffAt.of_le (by simp))
    (fun z _ => bijective_differential (hE.isLocalDiffeomorph z) (by simp)) (mem_univ 0)
    (hpos.congr hnear) (mem_univ y)⟩

/-- The coordinates permuted cyclically, the last unit vector sent to `(1, c, 0)`. -/
def tiltEquiv (c : ℝ) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => !₂[y 2, y 0 + c * y 2, y 1]
      invFun := fun x => !₂[x 1 - c * x 0, x 2, x 0]
      map_add' := fun y z => by
        ext l; fin_cases l <;> simp
        ring
      map_smul' := fun s y => by
        ext l; fin_cases l <;> simp
        ring
      left_inv := fun y => by ext l; fin_cases l <;> simp
      right_inv := fun y => by ext l; fin_cases l <;> simp }

/-- Finitely many points other than the source lie off the ray in a suitable identification. -/
theorem exists_isBasinChart_offRay (s : Set M.carrier) (hs : s.Finite) (hsrc : H.source ∉ s) :
    ∃ E, H.IsBasinChart E ∧ ∀ y, E y ∈ s → y ∈ Cone.offRay := by
  obtain ⟨E, hE⟩ := H.exists_isBasinChart
  obtain ⟨c, hc⟩ := (hs.image fun x => invFun E x 1 / invFun E x 0).exists_notMem
  refine ⟨E ∘ tiltEquiv c, hE.comp_linearEquiv ?_, fun y hy => ?_⟩
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, tiltEquiv]
  · by_contra hray
    have h2 : ‖y‖ ≤ y 2 := not_lt.1 hray
    have hsq := Cone.norm_sq_eq_sum y
    have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), norm_nonneg y]
    have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), norm_nonneg y]
    have hy2 : y 2 ≠ 0 := fun h => hsrc (by
      have : y = 0 := by ext l; fin_cases l <;> simp [h0, h1, h]
      rw [this, comp_apply, _root_.map_zero (tiltEquiv c), hE.map_zero] at hy
      exact hy)
    refine hc ⟨_, hy, ?_⟩
    rw [comp_apply]
    simp only [leftInverse_invFun hE.injective (tiltEquiv c y)]
    simp [tiltEquiv, h0, hy2]

end HeegaardFlow

end Canon
