/-
The coordinates of a datum carry its class.
-/
import Canon.Lemmas.SeibergWitten.Reduction.Main
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.CircleMaps
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.DatumExists.EndCoord

/-!
# The coordinates of a datum

The coordinates of an end of a datum carry its class: on the outer half of the end they are those
of the turned fields, so they are positive there and hence on the slab, and the class takes the
first coordinate of a period on each class of the torus.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.det_collarMatrix_endMap_pos`: they are positive.
* `SeibergWitten.TorsionSide.TorusManifold.Data.isClassCoord_endCoord`: they carry the class.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Function Module Manifold AlgebraicTopology SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}
  {e : Fin 3 → P.Field} (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun x)

include ho in
/-- **The coordinates of a datum are positive** in every positive frame. -/
theorem PreData.det_collarMatrix_endMap_pos (d : P.PreData b) (i : Fin P.numEnds) {w : ℝ}
    (hw : 1 < w) {y : Fin 3 → ℝ} (hy : y ∈ slab w) :
    0 < (collarMatrix he (P.endMap i (d.endCoord i)) y).det := by
  set Φ := P.endMap i (d.endCoord i)
  have hΦ : IsTorusCollar (𝓡 3) Φ
      (torusPeriods.map ((d.endCoord i).symm : (Fin 3 → ℝ) →+ (Fin 3 → ℝ))) w :=
    P.isTorusCollar_endMap i (d.endCoord i) (d.endCoord_two i) w
  set z : Fin 3 → ℝ := Pi.single 2 1
  have hzs : z ∈ slab w := by simpa [z, mem_slab] using hw
  -- the sign at height one, where the coordinates are those of the turned fields
  have hone : 0 < (collarMatrix he Φ z).det := by
    have hz2 : 0 < z 2 := by simp [z]
    have hx : 0 < d.exhaustion (Φ z) := by
      rw [d.exhaustion_endMap i hz2]
      exact hz2
    set T := axisTurn (direction d.isFrame d.endField (Φ z))
    have hmat : collarMatrix he Φ z = T * frameMatrix he d.frame (Φ z) := by
      ext j l
      have hv : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ z (Pi.single j 1) : EuclideanSpace ℝ (Fin 3)) =
          ∑ m, (T * frameMatrix he d.frame (Φ z)) j m • e m (Φ z) := by
        rw [d.mfderiv_endMap i z hz2 j]
        simp only [flatField, Matrix.mul_apply, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← sum_frameMatrix_smul he d.frame q (Φ z), Finset.smul_sum]
        exact Finset.sum_congr rfl fun m _ => smul_smul _ _ _
      simp only [collarMatrix, Matrix.of_apply]
      exact (congrArg (he.coeff l (Φ z)) hv).trans (he.coeff_sum_smul (mem_univ _) _ l)
    rw [hmat, Matrix.det_mul, (axisTurn_orthogonal (d.direction_two _ hx)
      (d.isRotatedFlatRegion.sum_direction_sq _ hx)).2, one_mul]
    exact det_frameMatrix_pos_of_orientation_eq he d.isFrame
      (finCongr finrank_euclideanSpace_fin.symm) _ ((ho _).trans (d.orientation_eq _).symm)
  -- and everywhere, as the determinant does not vanish on the slab
  have hcont : ContinuousOn (fun v => (collarMatrix he Φ v).det) (slab w) := fun v hv => by
    simp only [Matrix.det_fin_three]
    have hc : ∀ i j, ContinuousWithinAt (fun u => collarMatrix he Φ u i j) (slab w) v := fun i j =>
      (hΦ.contDiffAt_collarMatrix he hv i j).continuousAt.continuousWithinAt
    exact (((((((hc 0 0).mul (hc 1 1)).mul (hc 2 2)).sub
      (((hc 0 0).mul (hc 1 2)).mul (hc 2 1))).sub (((hc 0 1).mul (hc 1 0)).mul (hc 2 2))).add
      (((hc 0 1).mul (hc 1 2)).mul (hc 2 0))).add (((hc 0 2).mul (hc 1 0)).mul (hc 2 1))).sub
      (((hc 0 2).mul (hc 1 1)).mul (hc 2 0))
  have hconv : Convex ℝ (slab w) := by
    rw [show slab w = (fun v : Fin 3 → ℝ => v 2) ⁻¹' Ioo (-w) w from by
      ext v
      exact (abs_lt : |v 2| < w ↔ _)]
    exact (convex_Ioo (-w) w).linear_preimage
      (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
  by_contra hneg
  obtain ⟨v, hv, h0⟩ := hconv.isPreconnected.intermediate_value hy hzs hcont
    ⟨not_lt.1 hneg, hone.le⟩
  exact hΦ.det_collarMatrix_ne_zero he hv h0

include ho in
/-- **The coordinates of a datum carry its class.** -/
theorem Data.isClassCoord_endCoord (d : P.Data b) (i : Fin P.numEnds) :
    P.IsClassCoord he b d.periods i (d.endCoord i) where
  apply_two := d.endCoord_two i
  dense := d.dense_periods i
  det_pos y hy := d.det_collarMatrix_endMap_pos he ho i one_lt_two
    (mem_slab.2 ((mem_slab.1 hy).trans one_lt_two))
  periods_eq p q hp hq c := by
    obtain ⟨X, X', hsum, hlin⟩ := d.exists_endPeriods i
    set v := (d.endCoord i).symm ![(p c : ℝ), q c, 0]
    have hv : d.endCoord i v = ![(p c : ℝ), q c, 0] := (d.endCoord i).apply_symm_apply _
    have hv2 : v 2 = 0 := by
      rw [← d.endCoord_two i v, hv]
      simp
    have h := hlin v hv2
    rw [hv] at h
    rw [Basis.constr_apply_fintype]
    refine Eq.trans ?_ ((hsum p q hp hq c).trans h)
    exact Finset.sum_congr rfl fun j _ => by
      simp [zsmul_eq_mul, Basis.equivFun_apply, Basis.coord_apply, mul_comm]

end SeibergWitten.TorsionSide.TorusManifold

end
