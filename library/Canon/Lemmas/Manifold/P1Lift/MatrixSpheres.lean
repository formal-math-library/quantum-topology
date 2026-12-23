/-
The homotopy groups of the matrices of size three with positive determinant, up to degree four.
-/
import Canon.Lemmas.Bordism.P1.MatrixHomotopy
import Canon.Lemmas.HomotopyGroup.BasedMapCube
import Canon.Lemmas.HomotopyGroup.SphereConnectivity
import Canon.Lemmas.HomotopyGroup.SphereSelfMap
import Canon.Lemmas.Manifold3.ComplexSphere.Quaternion

/-!
# The homotopy groups of the matrices of positive determinant

The complex matrices of size three with positive real determinant form a path connected space, which
has trivial homotopy groups in degrees one and two.  In degree three the group is cyclic: a map of a
sphere of dimension at most four deforms to the unit quaternions, that is to `SU(2)`, times a fixed
matrix.

## Main definitions

* `Manifold.P1Lift.quaternionOrbit A`: the unit quaternions times the matrix `A`.

## Main results

* `Manifold.P1Lift.pathConnectedSpace_posDet`: the space is path connected.
* `Manifold.P1Lift.surjective_piMap_quaternionOrbit`: the unit quaternions give all classes in
  degrees one to four.
* `Manifold.P1Lift.subsingleton_pi_posDet`: degrees one and two.
* `Manifold.P1Lift.exists_piMap_quaternionOrbit_zpow`: degree three is cyclic.
-/

open Metric Module Matrix DeltaGeneratedQuillen SphereCollapse
open scoped Quaternion Topology Topology.Homotopy unitInterval Manifold ContDiff

noncomputable section

namespace Manifold.P1Lift

/-- The inverse of a matrix of positive determinant. -/
theorem HasPosDet.inv {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : HasPosDet A) : HasPosDet A⁻¹ := by
  obtain ⟨r, hr, h⟩ := hA
  exact ⟨r⁻¹, inv_pos.2 hr, by rw [det_nonsing_inv, h, Ring.inverse_eq_inv', Complex.ofReal_inv]⟩

/-- The determinant is invertible. -/
theorem HasPosDet.isUnit_det {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : HasPosDet A) : IsUnit A.det := by
  obtain ⟨r, hr, h⟩ := hA
  exact h ▸ (Complex.ofReal_ne_zero.2 hr.ne').isUnit

/-- The inverse depends continuously on a matrix of positive determinant. -/
theorem continuous_inv_posDet : Continuous fun A : PosDet => (A : Matrix (Fin 3) (Fin 3) ℂ)⁻¹ := by
  have h : Continuous fun A : PosDet =>
      (A : Matrix (Fin 3) (Fin 3) ℂ).det⁻¹ • (A : Matrix (Fin 3) (Fin 3) ℂ).adjugate :=
    (continuous_subtype_val.matrix_det.inv₀ fun A => A.2.isUnit_det.ne_zero).smul
      continuous_subtype_val.matrix_adjugate
  exact h.congr fun A => by rw [inv_def, Ring.inverse_eq_inv']

/-- The matrices of unit quaternions multiply. -/
theorem coe_quaternionBlock_mul (p q : sphere (0 : ℍ[ℝ]) 1) :
    (quaternionBlock (p * q) : Matrix (Fin 3) (Fin 3) ℂ) =
      quaternionBlock p * quaternionBlock q := by
  rw [coe_quaternionBlock, coe_quaternionBlock, coe_quaternionBlock, Gauge.firstRowBlock_mul,
    unitSphere.coe_mul, map_mul, single_one_vecMul]
  rfl

/-- The unit quaternions times a fixed matrix of positive determinant. -/
def quaternionOrbit (A : PosDet) : C(sphere (0 : ℍ[ℝ]) 1, PosDet) where
  toFun q := ⟨quaternionBlock q * A, (quaternionBlock q).2.mul A.2⟩
  continuous_toFun := ((continuous_subtype_val.comp quaternionBlock.continuous).mul
    continuous_const).subtype_mk _

/-- The orbit begins at the matrix. -/
theorem quaternionOrbit_one (A : PosDet) : quaternionOrbit A 1 = A :=
  Subtype.ext (by
    show (quaternionBlock 1 : Matrix (Fin 3) (Fin 3) ℂ) * A = A
    rw [coe_quaternionBlock_one, one_mul])

/-- **The unit quaternions give all classes in degrees one to four** of the matrices of positive
determinant: a map of the sphere to these is homotopic to one which takes its values in the unit
quaternions, and the values at the base point are divided out. -/
theorem surjective_piMap_quaternionOrbit (A : PosDet) {d : ℕ} (hd : d < 4) :
    Function.Surjective (piMap (quaternionOrbit A) (quaternionOrbit_one A) (d + 1)) := by
  intro a
  induction a using Quotient.inductionOn with
  | h f =>
    obtain ⟨g, hg, hgN⟩ := exists_factor f
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1 + 1))) = d + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    obtain ⟨u, ⟨H⟩⟩ := exists_homotopic_quaternionBlock (F := EuclideanSpace ℝ (Fin (d + 1)))
      (by rw [finrank_euclideanSpace_fin]; omega) g
    have hN : ∀ s ∈ Cube.boundary (Fin (d + 1)), collapse (d + 1) s = northPole (d + 1) :=
      (collapse (d + 1)).2
    let p : Ω^ (Fin (d + 1)) (sphere (0 : ℍ[ℝ]) 1) 1 :=
      ⟨⟨fun s => u (collapse (d + 1) s) * (u (northPole (d + 1)))⁻¹, by fun_prop⟩, fun s hs => by
        show u (collapse (d + 1) s) * (u (northPole (d + 1)))⁻¹ = 1
        rw [hN s hs, mul_inv_cancel]⟩
    have hH : Continuous fun z : I × (Fin (d + 1) → I) => (H (z.1, collapse (d + 1) z.2)).1 *
        (H (z.1, northPole (d + 1))).1⁻¹ * A.1 :=
      ((continuous_subtype_val.comp (H.continuous.comp (continuous_fst.prodMk
        ((collapse (d + 1)).1.continuous.comp continuous_snd)))).mul
          (continuous_inv_posDet.comp (H.continuous.comp
            (continuous_fst.prodMk continuous_const)))).mul continuous_const
    refine ⟨GenLoop.homotopyClass p, Quotient.sound (GenLoop.Homotopic.symm
      ⟨⟨⟨⟨fun z => ⟨_, ((H (z.1, collapse (d + 1) z.2)).2.mul
        (H (z.1, northPole (d + 1))).2.inv).mul A.2⟩, hH.subtype_mk _⟩, fun s => Subtype.ext ?_,
          fun s => Subtype.ext ?_⟩, fun t s hs => Subtype.ext ?_⟩⟩)⟩
    · show (H (0, collapse (d + 1) s)).1 * (H (0, northPole (d + 1))).1⁻¹ * A.1 = (f s).1
      rw [H.apply_zero, H.apply_zero, hg, hgN, mul_assoc, nonsing_inv_mul _ A.2.isUnit_det, mul_one]
    · show (H (1, collapse (d + 1) s)).1 * (H (1, northPole (d + 1))).1⁻¹ * A.1 =
        (quaternionBlock (u (collapse (d + 1) s) * (u (northPole (d + 1)))⁻¹)).1 * A.1
      rw [H.apply_one, H.apply_one, coe_quaternionBlock_mul]
      congr 2
      refine inv_eq_left_inv ?_
      show (quaternionBlock (u (northPole (d + 1)))⁻¹).1 *
        (quaternionBlock (u (northPole (d + 1)))).1 = 1
      rw [← coe_quaternionBlock_mul, inv_mul_cancel, coe_quaternionBlock_one]
    · show (H (t, collapse (d + 1) s)).1 * (H (t, northPole (d + 1))).1⁻¹ * A.1 = (f s).1
      rw [hN s hs, mul_nonsing_inv _ (H _).2.isUnit_det, one_mul]
      exact congrArg Subtype.val (f.2 s hs).symm

/-- The three-sphere and the unit quaternions. -/
def threeSphereHomeomorph : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : ℍ[ℝ]) 1 :=
  Quaternion.linearIsometryEquivTuple.symm.toHomeomorph.subtype fun x => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
    exact (Quaternion.linearIsometryEquivTuple.symm.norm_map x).symm.congr_left

/-- **The homotopy groups in degrees one and two** of the matrices of positive determinant are
trivial. -/
theorem subsingleton_pi_posDet (A : PosDet) {d : ℕ} (hd : d < 2) :
    Subsingleton (π_ (d + 1) PosDet A) := by
  have h := HomotopyGroup.subsingleton_of_homeomorph threeSphereHomeomorph
    (EuclideanSpace.subsingleton_homotopyGroup_sphere_of_lt d.succ_pos
      (show d + 1 < 3 by omega) (threeSphereHomeomorph.symm 1))
  rw [Homeomorph.apply_symm_apply] at h
  exact (surjective_piMap_quaternionOrbit A (by omega)).subsingleton

/-- The matrices of positive determinant are path connected. -/
theorem pathConnectedSpace_posDet : PathConnectedSpace PosDet := by
  have hG := Manifold3.ComplexSphere.pathConnectedSpace_unitQuaternion
  have h : ∀ A : PosDet, Joined A (quaternionBlock 1) := fun A => by
    have : CompactSpace (EuclideanSpace ℝ (Fin 0)) := Finite.compactSpace
    obtain ⟨u, ⟨H⟩⟩ := exists_homotopic_quaternionBlock (F := EuclideanSpace ℝ (Fin 0)) (by simp)
      (ContinuousMap.const (EuclideanSpace ℝ (Fin 0)) A)
    exact Joined.trans ⟨H.evalAt 0⟩ ((hG.joined (u 0) 1).map quaternionBlock.continuous)
  exact ⟨⟨quaternionBlock 1⟩, fun A B => (h A).trans (h B).symm⟩

/-- **Degree three is cyclic**: a loop which covers the unit quaternions once gives all classes of
the matrices of positive determinant. -/
theorem exists_piMap_quaternionOrbit_zpow (A : PosDet) {c : Ω^ (Fin 3) (sphere (0 : ℍ[ℝ]) 1) 1}
    (hc : GenLoop.IsCollapse c) (a : π_ 3 PosDet A) :
    ∃ n : ℤ, piMap (quaternionOrbit A) (quaternionOrbit_one A) 3 (GenLoop.homotopyClass c) ^ n =
      a := by
  obtain ⟨b, rfl⟩ := surjective_piMap_quaternionOrbit A (d := 2) (by omega) a
  obtain ⟨n, rfl⟩ := hc.bijective_zpow.2 b
  exact ⟨n, (piMap_zpow _ _ 2 _ n).symm⟩

end Manifold.P1Lift
