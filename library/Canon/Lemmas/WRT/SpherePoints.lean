/-
Two banded points on the 2-sphere, and the reflections of the sphere.
-/
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.WRT.BandedPoints
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Two banded points on the sphere

The short arcs `t ↦ (sin t, 0, ± cos t)`, `|t| ≤ 1`, around the two poles of the 2-sphere are two
banded points, with any two colours.  The reflections in the coordinate planes are
diffeomorphisms of the sphere: the one changing the sign of the last coordinate exchanges the
two intervals, the one changing the sign of the first turns each of them round.

## Main definitions

* `WRT.SpherePoints.sphereSurface`: the 2-sphere as an extended surface.
* `WRT.SpherePoints.points c`: the two banded points with the colours `c`.
* `WRT.SpherePoints.reflection j`: the reflection in the plane of the other two coordinates.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT.SpherePoints

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The 2-sphere with the zero subspace of its first cohomology. -/
abbrev sphereSurface : ExtendedSurface where
  surface := ClosedOrientedManifold.sphere 2
  lagrangian := ⊥
  isLagrangian := ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥

/-- The sign of the pole of the arc `i`. -/
def poleSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- The curve of the arc `i` in space. -/
def curve (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin t, 0, poleSign i * Real.cos t]

/-- The sign of a pole squares to one. -/
theorem poleSign_sq (i : Fin 2) : poleSign i * poleSign i = 1 := by
  fin_cases i <;> simp [poleSign]

/-- The curves lie on the unit sphere. -/
theorem norm_curve (i : Fin 2) (t : ℝ) : ‖curve i t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [curve, Fin.sum_univ_three, mul_pow, sq (poleSign i), poleSign_sq]

/-- The arc `i` as a curve in the unit sphere of space. -/
def sphereArc (i : Fin 2) (t : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 :=
  ⟨curve i t, mem_sphere_zero_iff_norm.2 (norm_curve i t)⟩

/-- The arc `i` on the sphere. -/
def arc (i : Fin 2) (t : ℝ) : sphereSurface.surface.carrier :=
  sphereArc i t

/-- The curves are smooth. -/
theorem contDiff_curve (i : Fin 2) : ContDiff ℝ ∞ (curve i) := by
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · simpa [curve] using Real.contDiff_sin
  · simpa [curve] using contDiff_const
  · simpa [curve] using contDiff_const.mul Real.contDiff_cos

/-- The arcs are smooth in the sphere. -/
theorem contMDiff_sphereArc (i : Fin 2) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (sphereArc i) :=
  (contDiff_curve i).contMDiff.codRestrict_sphere
    fun t => mem_sphere_zero_iff_norm.2 (norm_curve i t)

/-- The arcs have non-zero velocity. -/
theorem mfderivWithin_sphereArc_ne_zero (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (sphereArc i) (Icc (-1) 1) t ≠ 0 := by
  intro h
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
    (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
  have hc := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2)
    (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))) t
    (Manifold.mdifferentiableAt_coe_sphere (n := 2) (sphereArc i t))
    (((contMDiff_sphereArc i) t).mdifferentiableAt (by simp)).mdifferentiableWithinAt hu
  have hd : HasDerivAt (fun s => (curve i s).ofLp 0) (Real.cos t) t := by
    simpa [curve] using Real.hasDerivAt_sin t
  have hc' : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (curve i) (Icc (-1) 1) t = 0 := by
    refine hc.trans (ContinuousLinearMap.ext fun v => ?_)
    exact (congrArg (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) Subtype.val (sphereArc i t))
      (DFunLike.congr_fun h v)).trans (map_zero _)
  rw [mfderivWithin_eq_fderivWithin] at hc'
  have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasFDerivWithinAt t
    ((((contDiff_curve i).differentiable (by simp)) t).differentiableWithinAt
      (s := Icc (-1 : ℝ) 1)).hasFDerivWithinAt)
  have h1 := (uniqueDiffOn_Icc (by norm_num) t ht).eq h0 hd.hasFDerivAt.hasFDerivWithinAt
  have h3 : fderivWithin ℝ (curve i) (Icc (-1) 1) t (1 : ℝ) = 0 := DFunLike.congr_fun hc' (1 : ℝ)
  have h2 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h1
  simp [h3] at h2
  exact absurd h2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, ht.1],
    by linarith [Real.pi_gt_three, ht.2]⟩).ne

/-- The two arcs are embedded and disjoint. -/
theorem arc_injective {i j : Fin 2} {t s : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hs : s ∈ Icc (-1 : ℝ) 1) (h : arc i t = arc j s) : i = j ∧ t = s := by
  have hc : curve i t = curve j s := congrArg Subtype.val h
  have hsin : Real.sin t = Real.sin s := by
    simpa [curve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 0) hc
  have hts : t = s := Real.injOn_sin
    ⟨by linarith [Real.pi_gt_three, ht.1], by linarith [Real.pi_gt_three, ht.2]⟩
    ⟨by linarith [Real.pi_gt_three, hs.1], by linarith [Real.pi_gt_three, hs.2]⟩ hsin
  refine ⟨?_, hts⟩
  subst hts
  have h2 : poleSign i * Real.cos t = poleSign j * Real.cos t := by
    simpa [curve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 2) hc
  have hp : (0 : ℝ) < Real.cos t := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three, ht.1], by linarith [Real.pi_gt_three, ht.2]⟩
  have h3 := mul_right_cancel₀ hp.ne' h2
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [poleSign] at h3

/-- The two banded points at the poles, with the colours `c`. -/
def points (c : Fin 2 → ℕ) : BandedPoints sphereSurface where
  count := 2
  interval := arc
  colour := c
  contMDiffOn_interval i := (contMDiff_sphereArc i).contMDiffOn
  mfderivWithin_interval_ne_zero i _ ht := mfderivWithin_sphereArc_ne_zero i ht
  interval_injective _ _ _ ht _ hs h := arc_injective ht hs h

/-- The change of the sign of the coordinate `j`. -/
def signChange (j : Fin 3) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The reflection of the sphere changing the sign of the coordinate `j`. -/
def reflection (j : Fin 3) :
    sphereSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ sphereSurface.surface.carrier where
  toEquiv := Manifold.sphereEquiv (signChange j)
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 2) (signChange j)).of_le (by simp)
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 2) (signChange j).symm).of_le (by simp)

/-- The reflection in the equator exchanges the two arcs. -/
theorem reflection_two_arc (i : Fin 2) (t : ℝ) : reflection 2 (arc i t) = arc (1 - i) t := by
  refine Subtype.ext ?_
  show signChange 2 (curve i t) = curve (1 - i) t
  ext k
  fin_cases i <;> fin_cases k <;> simp [signChange, curve, poleSign]

/-- The reflection in the plane of the last two coordinates turns each arc round. -/
theorem reflection_zero_arc (i : Fin 2) (t : ℝ) : reflection 0 (arc i t) = arc i (-t) := by
  refine Subtype.ext ?_
  show signChange 0 (curve i t) = curve i (-t)
  ext k
  fin_cases k <;> simp [signChange, curve]

end WRT.SpherePoints
