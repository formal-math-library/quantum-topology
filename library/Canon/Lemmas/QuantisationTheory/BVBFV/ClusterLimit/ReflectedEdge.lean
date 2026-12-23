/-
The flat edge as a factor of a cluster, with its sign under the reflection of an axis.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatShear

/-!
# The flat edge as a factor of a cluster

On a space `Y` of relative positions the flat edge of width one is a form on motions of the normal
vectors and velocities in `Y`, depending on the two points through their difference and their
heights.  The reflection of an axis multiplies it by minus one.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.flatFactor`: the factor.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.flatFactor_reflect`
* `QuantisationTheory.BVBFV.ClusterLimit.exists_horizontal_axes`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Module AngularForm
open scoped Manifold ContDiff Topology RealInnerProductSpace
open BVBFV
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Factor

variable {n N : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ℓ : Coord (n + 1) →L[ℝ] ℝ} {G' : Coord (n + 1) →L[ℝ] Coord N} {ν : Coord N}

/-- The flat velocity of the image of a pair at width one. -/
def flatVelocity (ℓ : Coord (n + 1) →L[ℝ] ℝ) (G' : Coord (n + 1) →L[ℝ] Coord N) (ν : Coord N)
    (pa pb : Y →L[ℝ] Coord (n + 1)) (y : Y) : Y →L[ℝ] Coord N :=
  G'.comp (pa - pb) + ((heightVelocity ℓ (pa y) (pb y) 1).comp
    ((0 : Y →L[ℝ] Coord (n + 1)).prod (pa.prod (pb.prod (0 : Y →L[ℝ] ℝ))))).smulRight ν

theorem flatVelocity_apply (pa pb : Y →L[ℝ] Coord (n + 1)) (y v : Y) :
    flatVelocity ℓ G' ν pa pb y v = G' (pa v - pb v) +
      (profileVelocity 1 (ℓ (pa y)) 0 (ℓ (pa v)) +
        profileVelocity 1 (ℓ (pb y)) 0 (ℓ (pb v))) • ν := by
  simp [flatVelocity, heightVelocity_apply]

/-- The flat edge of width one as a form on motions of the normal vectors and relative
velocities. -/
def flatFactor (g : Coord N → ℝ) (A : Coord (n + 1) →L[ℝ] Coord N)
    (ℓ : Coord (n + 1) →L[ℝ] ℝ) (G' : Coord (n + 1) →L[ℝ] Coord N) (ν : Coord N) (c : ℝ)
    (pa pb : Y →L[ℝ] Coord (n + 1)) (y : Y) :
    ((Coord N →L[ℝ] Coord (n + 1)) × Y) [⋀^Fin n]→L[ℝ] ℝ :=
  c • (universalEdge g A
      (G' (pa y - pb y) + edgeHeight ℓ (pa y) (pb y) 1 • ν)).compContinuousLinearMap
    ((ContinuousLinearMap.id ℝ (Coord N →L[ℝ] Coord (n + 1))).prodMap
      (flatVelocity ℓ G' ν pa pb y))

variable {g : Coord N → ℝ} {A : Coord (n + 1) →L[ℝ] Coord N} {O : Coord N →L[ℝ] Coord N}
  {R : Coord (n + 1) →L[ℝ] Coord (n + 1)}

/-- **The sign of a reflection.**  If the map `T` of the relative positions reflects the
difference of the points and keeps their heights, it multiplies the factor by the determinant of
the reflection. -/
theorem flatFactor_reflect (hO : ∀ v, O (O v) = v) (hR : ∀ v, R (R v) = v)
    (hleft : ∀ v, leftInv A (O v) = R (leftInv A v))
    (hnormal : ∀ v, O (v - rangeProj A v) = v - rangeProj A v) (hgO : ∀ v, g (O v) = g v)
    (hG : ∀ x, O (G' x) = G' (R x)) (hν : O ν = ν) (c : ℝ) {pa pb : Y →L[ℝ] Coord (n + 1)}
    {T : Y →L[ℝ] Y} (hd : ∀ y, pa (T y) - pb (T y) = R (pa y - pb y))
    (ha : ∀ y, ℓ (pa (T y)) = ℓ (pa y)) (hb : ∀ y, ℓ (pb (T y)) = ℓ (pb y)) (y : Y) :
    (flatFactor g A ℓ G' ν c pa pb (T y)).compContinuousLinearMap
        ((ContinuousLinearMap.compL ℝ (Coord N) (Coord (n + 1)) (Coord (n + 1)) R).prodMap T) =
      LinearMap.det R.toLinearMap • flatFactor g A ℓ G' ν c pa pb y := by
  set u := G' (pa y - pb y) + edgeHeight ℓ (pa y) (pb y) 1 • ν
  have hu : G' (pa (T y) - pb (T y)) + edgeHeight ℓ (pa (T y)) (pb (T y)) 1 • ν = O u := by
    simp [u, hd, hG, hν, edgeHeight, ha, hb]
  ext v
  simp only [flatFactor, hu, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
  rw [mul_left_comm (LinearMap.det R.toLinearMap)]
  congr 1
  rw [← smul_eq_mul (a := LinearMap.det R.toLinearMap), ← ContinuousAlternatingMap.smul_apply,
    ← universalEdge_reflect hO hR hleft hnormal hgO u,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  refine Prod.ext rfl ?_
  simp [flatVelocity_apply, hd, hG, hν, ha, hb]

end Factor

section Axes

variable {m N : ℕ} {A : Coord (m + 1) →L[ℝ] Coord N}

/-- **The horizontal axes**: the kernel of a nonzero functional has `m` axes which are orthonormal
in the metric of an immersion. -/
theorem exists_horizontal_axes (hA : A ∈ immersive) {ℓ : Coord (m + 1) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    ∃ a : Fin m → Coord (m + 1),
      (∀ i, ℓ (a i) = 0) ∧ Orthonormal ℝ fun i => A (a i) := by
  set K := LinearMap.ker (ℓ : Coord (m + 1) →ₗ[ℝ] ℝ)
  set K' := K.map (A : Coord (m + 1) →ₗ[ℝ] Coord N)
  have hK : finrank ℝ K = m := by
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero
      (f := (ℓ : Coord (m + 1) →ₗ[ℝ] ℝ)) (fun h0 => hℓ (ContinuousLinearMap.ext fun x =>
        DFunLike.congr_fun h0 x))
    rw [finrank_euclideanSpace_fin] at h1
    exact Nat.succ_injective h1
  have hK' : finrank ℝ K' = m := by
    rw [← hK]
    exact (LinearEquiv.finrank_eq (K.equivMapOfInjective (A : Coord (m + 1) →ₗ[ℝ] Coord N)
      (injective_of_mem_immersive hA))).symm
  set b := stdOrthonormalBasis ℝ K'
  choose a ha using fun i : Fin (finrank ℝ K') => Submodule.mem_map.1 (b i).2
  refine ⟨fun i => a (Fin.cast hK'.symm i), fun i => (ha _).1, ?_⟩
  have hb := (b.orthonormal.comp (Fin.cast hK'.symm) (Fin.cast_injective _)).comp_linearIsometry
    K'.subtypeₗᵢ
  refine (?_ : (fun i => A (a (Fin.cast hK'.symm i))) = _) ▸ hb
  funext i
  exact (ha _).2

end Axes

end QuantisationTheory.BVBFV.ClusterLimit

end
