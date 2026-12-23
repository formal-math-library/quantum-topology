/-
The frames of the three-sphere: homotopy type and fundamental group.
-/
import Canon.Manifold.Models.SphereFrames
import Canon.Lemmas.Manifold.QuaternionPairFrame
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# The frame bundle of the three-sphere

The space of the frames of the unit sphere `S³` read in `ℝ⁴`, a copy of the oriented frame
bundle of the sphere, is homotopy equivalent to the product of real projective three-space and
the three-sphere: a frame goes to the pair of quaternions `(q₁ q̄₀, q₂ q̄₀)` of its
Gram–Schmidt orthonormalisation `(q₀, q₁, q₂, q₃)` and to its first vector, and a pair
`(a, b)` of anticommuting square roots of `-1` with a point `x` goes back to the frame
`(x, a x, b x, a b x)`.  Hence the fundamental group of the oriented frame bundle of the
three-sphere has two elements.

## Main definitions and results

* `Manifold.ClosedBall.SphereFrames.homotopyEquivPair`: the homotopy equivalence.
* `Manifold.ClosedBall.natCard_fundamentalGroup_frameBundle_sphere_three`: the fundamental
  group of the oriented frame bundle of the three-sphere has two elements.
-/

open Metric InnerProductSpace
open scoped Quaternion
open Module

noncomputable section

namespace Manifold

namespace ClosedBall

open PositiveFrames

namespace SphereFrames

variable {n : ℕ}

/-- The first vector of the Gram–Schmidt orthonormalisation of a tuple whose first vector has
norm one is that vector. -/
theorem gramSchmidtNormed_zero {w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))}
    (h : ‖w 0‖ = 1) : gramSchmidtNormed ℝ w 0 = w 0 := by
  have h0 : gramSchmidt ℝ w 0 = w 0 := gramSchmidt_bot ℝ w
  rw [gramSchmidtNormed_eq_inv_norm_smul, h0, h, inv_one, one_smul]

/-- The segment from a frame of the sphere read in `ℝⁿ⁺¹` to its Gram–Schmidt
orthonormalisation consists of frames of the sphere. -/
theorem lineMap_gramSchmidtNormed_mem {w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))}
    (hw : w ∈ SphereFrames n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) • w + s • gramSchmidtNormed ℝ w ∈ SphereFrames n := by
  have h0 : ((1 - s) • w + s • gramSchmidtNormed ℝ w) 0 = w 0 := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, gramSchmidtNormed_zero hw.2.1, ← add_smul,
      sub_add_cancel, one_smul]
  refine ⟨PositiveFrames.lineMap_gramSchmidtNormed_mem hw.1 hs0 hs1, ?_, fun i => ?_⟩
  · rw [h0]
    exact hw.2.1
  · have ho : Orthonormal ℝ (gramSchmidtNormed ℝ w) :=
      gramSchmidtNormed_orthonormal (linearIndependent_and_span_eq_top hw.1).1
    have h1 : inner ℝ (w 0) (gramSchmidtNormed ℝ w i.succ) = 0 := by
      rw [← gramSchmidtNormed_zero hw.2.1]
      exact ho.2 (Fin.succ_ne_zero i).symm
    rw [h0, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, inner_add_right, inner_smul_right,
      inner_smul_right, hw.2.2 i, h1, mul_zero, mul_zero, add_zero]

/-- An orthonormal tuple of positive determinant is a frame of the sphere read in `ℝⁿ⁺¹`. -/
theorem mem_of_orthonormal {w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))}
    (ho : Orthonormal ℝ w) (hw : w ∈ PositiveFrames (n + 1)) : w ∈ SphereFrames n :=
  ⟨hw, ho.1 0, fun i => ho.2 (Fin.succ_ne_zero i).symm⟩

/-- The inclusion of the frames of the sphere read in `ℝⁿ⁺¹` into the positive frames. -/
def toPositiveFrames (n : ℕ) : C(SphereFrames n, PositiveFrames (n + 1)) :=
  ⟨fun w => ⟨w.1, w.2.1⟩, continuous_subtype_val.subtype_mk _⟩

/-- The map from the frames of the three-sphere read in `ℝ⁴` to the product of the space of
pairs of anticommuting square roots of `-1` and the sphere: a frame goes to the pair of
quaternions of its orthonormalisation and to its first vector. -/
def toPair : C(SphereFrames 3, Quaternion.ImPairs × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun w :=
    (⟨quatPair (orthonormalize 4 (toPositiveFrames 3 w) : Fin 4 → EuclideanSpace ℝ (Fin 4)),
      quatPair_mem_imPairs (orthonormal_orthonormalize _)⟩, point w)
  continuous_toFun :=
    ((continuous_quatPair.comp (continuous_subtype_val.comp
      ((orthonormalize 4).continuous.comp (toPositiveFrames 3).continuous))).subtype_mk _).prodMk
        continuous_point

/-- The map from the product of the space of pairs of anticommuting square roots of `-1` and
the three-sphere to the frames of the sphere read in `ℝ⁴`: the pair `(a, b)` and the point `x`
go to `(x, a x, b x, a b x)`. -/
def ofPair : C(Quaternion.ImPairs × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, SphereFrames 3) where
  toFun y := ⟨pairFrame (y.1 : ℍ[ℝ] × ℍ[ℝ]) (y.2 : EuclideanSpace ℝ (Fin 4)),
    mem_of_orthonormal (n := 3) (orthonormal_pairFrame y.1.2 (mem_sphere_zero_iff_norm.1 y.2.2))
      (pairFrame_mem y.1.2 (mem_sphere_zero_iff_norm.1 y.2.2))⟩
  continuous_toFun :=
    (continuous_pairFrame.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem toPair_ofPair (y : Quaternion.ImPairs × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    toPair (ofPair y) = y := by
  have hy : ‖(y.2 : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2.2
  have ho : Orthonormal ℝ
      ((toPositiveFrames 3 (ofPair y) : PositiveFrames 4) : Fin 4 → EuclideanSpace ℝ (Fin 4)) :=
    orthonormal_pairFrame y.1.2 hy
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext rfl)
  change quatPair (orthonormalize 4 (toPositiveFrames 3 (ofPair y)) :
    Fin 4 → EuclideanSpace ℝ (Fin 4)) = _
  rw [orthonormalize_eq_self ho]
  exact quatPair_pairFrame _ hy

/-- The composition of the two maps is the Gram–Schmidt orthonormalisation. -/
theorem coe_ofPair_toPair (w : SphereFrames 3) :
    (ofPair (toPair w) : Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      gramSchmidtNormed ℝ (w : Fin 4 → EuclideanSpace ℝ (Fin 4)) := by
  have ho := orthonormal_orthonormalize (toPositiveFrames 3 w)
  have h0 : (orthonormalize 4 (toPositiveFrames 3 w) : Fin 4 → EuclideanSpace ℝ (Fin 4)) 0 =
      (w : Fin 4 → EuclideanSpace ℝ (Fin 4)) 0 :=
    gramSchmidtNormed_zero (n := 3) w.2.2.1
  have h1 := pairFrame_quatPair ho (orthonormalize 4 (toPositiveFrames 3 w)).2
  rw [h0] at h1
  exact h1

/-- The frames of the three-sphere read in `ℝ⁴` form a space homotopy equivalent to the product
of the space of pairs of anticommuting square roots of `-1`, a copy of real projective
three-space, and the three-sphere. -/
def homotopyEquivPair : ContinuousMap.HomotopyEquiv (SphereFrames 3)
    (Quaternion.ImPairs × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun := toPair
  invFun := ofPair
  left_inv := by
    refine ⟨
      { toFun := fun y => ⟨(1 - (1 - (y.1 : ℝ))) • (y.2 : Fin 4 → EuclideanSpace ℝ (Fin 4)) +
          (1 - (y.1 : ℝ)) • gramSchmidtNormed ℝ (y.2 : Fin 4 → EuclideanSpace ℝ (Fin 4)),
          lineMap_gramSchmidtNormed_mem (n := 3) y.2.2 (sub_nonneg.2 y.1.2.2)
            (sub_le_self 1 y.1.2.1)⟩
        continuous_toFun := ?_
        map_zero_left := fun w => ?_
        map_one_left := fun w => ?_ }⟩
    · have hG : Continuous fun y : unitInterval × SphereFrames 3 =>
          gramSchmidtNormed ℝ (y.2 : Fin 4 → EuclideanSpace ℝ (Fin 4)) :=
        continuous_subtype_val.comp ((orthonormalize 4).continuous.comp
          ((toPositiveFrames 3).continuous.comp continuous_snd))
      have ht : Continuous fun y : unitInterval × SphereFrames 3 => (y.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have hw : Continuous fun y : unitInterval × SphereFrames 3 =>
          (y.2 : Fin 4 → EuclideanSpace ℝ (Fin 4)) :=
        continuous_subtype_val.comp continuous_snd
      exact (((continuous_const.sub (continuous_const.sub ht)).smul hw).add
        ((continuous_const.sub ht).smul hG)).subtype_mk _
    · refine Subtype.ext ?_
      rw [ContinuousMap.comp_apply, coe_ofPair_toPair]
      simp
    · refine Subtype.ext ?_
      simp
  right_inv := by
    have h : toPair.comp ofPair = ContinuousMap.id _ := ContinuousMap.ext toPair_ofPair
    rw [h]

/-- The fundamental group of the space of frames of the three-sphere read in `ℝ⁴` has two
elements. -/
theorem natCard_fundamentalGroup_three (w : SphereFrames 3) :
    Nat.card (FundamentalGroup (SphereFrames 3) w) = 2 := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have e1 := FundamentalGroup.mulEquivOfHomotopyEquiv homotopyEquivPair w
  have e2 := FundamentalGroup.fstMulEquiv (homotopyEquivPair w).1 (homotopyEquivPair w).2
  have e3 := FundamentalGroup.mulEquivOfHomotopyEquiv
    Quaternion.adPairHomeomorph.symm.toHomotopyEquiv (homotopyEquivPair w).1
  rw [Nat.card_congr (e1.trans (e2.trans e3)).toEquiv]
  exact Manifold3.SphereQuotient.card_fundamentalGroup_signSubgroup _

end SphereFrames

/-- The fundamental group of the oriented frame bundle of the three-sphere has two elements. -/
theorem natCard_fundamentalGroup_frameBundle_sphere_three
    (p₀ : OrientedFrameBundle (sphereOrientation 3)) :
    Nat.card (FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) p₀) = 2 := by
  rw [Nat.card_congr (FundamentalGroup.mulEquivOfHomotopyEquiv
    (sphereFrameHomeomorph 3).toHomotopyEquiv p₀).toEquiv]
  exact SphereFrames.natCard_fundamentalGroup_three _

end ClosedBall

end Manifold
