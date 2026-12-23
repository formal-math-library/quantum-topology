/-
First homology of the linear curves of the torus.
-/
import Canon.Models.FirstHomology
import Canon.Skein.Torus.Basic
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop

/-!
# Loops on the torus and first homology

* `FirstHomology.H1map_torusCurve`: the curve `z ↦ (z ^ p, z ^ q)` acts on first homology as `p`
  times the meridian plus `q` times the longitude.
* `FirstHomology.H1map_eq_torusCurve`: every loop acts as the curve of its coordinate degrees.
-/

noncomputable section

open Topology

namespace FirstHomology

/-- The two coordinates of the image of a class of the circle under a linear curve. -/
theorem deg_H1map_torusCurve (a b : ℤ) (h : H1 ℤ Circle) :
    deg1 ℤ (H1map ℤ (torusCurve a b) h) = a * circleEquiv ℤ h ∧
      deg2 ℤ (H1map ℤ (torusCurve a b) h) = b * circleEquiv ℤ h := by
  constructor
  · rw [deg1_apply, H1map_apply_apply,
      show pr1.comp (torusCurve a b) = powMap a from rfl, H1map_powMap, map_zsmul, smul_eq_mul]
  · rw [deg2_apply, H1map_apply_apply,
      show pr2.comp (torusCurve a b) = powMap b from rfl, H1map_powMap, map_zsmul, smul_eq_mul]

/-- The curve of a pair is that combination of meridian and longitude on first homology. -/
theorem H1map_torusCurve (p q : ℤ) :
    H1map ℤ (torusCurve p q) =
      p • H1map ℤ (torusCurve 1 0) + q • H1map ℤ (torusCurve 0 1) := by
  refine LinearMap.ext fun h => ?_
  change H1map ℤ (torusCurve p q) h =
    p • H1map ℤ (torusCurve 1 0) h + q • H1map ℤ (torusCurve 0 1) h
  -- a class of the torus is determined by its two coordinates
  rw [← deg_decomp ℤ (H1map ℤ (torusCurve p q) h),
    ← deg_decomp ℤ (p • H1map ℤ (torusCurve 1 0) h + q • H1map ℤ (torusCurve 0 1) h)]
  congr 2
  · rw [map_add, map_zsmul, map_zsmul, (deg_H1map_torusCurve p q h).1,
      (deg_H1map_torusCurve 1 0 h).1, (deg_H1map_torusCurve 0 1 h).1, smul_eq_mul, smul_eq_mul]
    ring
  · rw [map_add, map_zsmul, map_zsmul, (deg_H1map_torusCurve p q h).2,
      (deg_H1map_torusCurve 1 0 h).2, (deg_H1map_torusCurve 0 1 h).2, smul_eq_mul, smul_eq_mul]
    ring

/-- Every loop acts on first homology as the linear curve of its coordinate degrees. -/
theorem H1map_eq_torusCurve (γ : C(Circle, Circle × Circle)) :
    H1map ℤ γ = H1map ℤ (torusCurve (Torus.loopClass γ 0) (Torus.loopClass γ 1)) := by
  refine H1map_eq_of_homotopic ℤ ?_
  have h1 : (ContinuousMap.fst.comp γ).Homotopic
      (ContinuousMap.fst.comp (torusCurve (Torus.loopClass γ 0) (Torus.loopClass γ 1))) :=
    Circle.homotopic_of_degree_eq (congrFun (Torus.loopClass_slopeMap _ _) 0).symm
  have h2 : (ContinuousMap.snd.comp γ).Homotopic
      (ContinuousMap.snd.comp (torusCurve (Torus.loopClass γ 0) (Torus.loopClass γ 1))) :=
    Circle.homotopic_of_degree_eq (congrFun (Torus.loopClass_slopeMap _ _) 1).symm
  exact h1.prodMk h2

end FirstHomology
