/-
Coordinates on a cusp whose radius grows into the cusp.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CuspTubeMetric

/-!
# Coordinates on a cusp whose radius grows into the cusp

`Hyperbolic.CuspTube` replaces the end of a cusp, so outside its seam the radius grows as the
height decreases.  A tube that replaces the other side of a cusp torus continues into the end: its
warping functions decrease like `exp (-r)`.  For a cusp chart `C`, a radius `R` and a stretch
`s` of the coordinate along the core, `C.endParam R s` sends `(r, x, y)` to the point of the cusp
of height `2 exp (r - R)` over the point of the torus with coordinates `(x, y / s)`.

* `Hyperbolic.CompleteStructure.CuspChart.contMDiff_endParam`,
  `CuspChart.inner_mfderiv_endParam`: it is smooth and pulls the hyperbolic metric back to
  `dr² + (exp (R - r) / 2)² dx² + (exp (R - r) / (2 s))² dy²`.
* `CuspChart.endParam_eq_apply`, `CuspChart.endParam_eq_iff`,
  `CuspChart.exists_endParam_eq_apply`: its values, fibres and image in the cusp.
-/

open Bundle Set Riemannian Hyperbolic
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hyperbolic.CompleteStructure.CuspChart

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} (C : S.CuspChart)

/-- The coordinates `(R - r - log 2, x, y / s)` of the cusp of a point `(r, x, y)`. -/
def endCoord (R s : ℝ) (z : E3) : E3 :=
  !₂[R - z 0 - Real.log 2, z 1, z 2 / s]

/-- The point of the cusp of height `2 exp (r - R)` with torus coordinates `(x, y / s)`. -/
def endParam (R s : ℝ) (z : E3) : X :=
  S.proj (C.g • UpperHalfSpace.horo.symm (PinchedFilling.cuspAffine C.dir 0 (endCoord R s z)))

/-- Reversing the radius and stretching turns `exp r` into `exp (R - r) / 2`. -/
theorem pullsBackNear_endCoord (R s : ℝ) (z : E3) :
    PullsBackNear
      (warpedMetric (fun r => Real.exp (R - r) / 2) fun r => Real.exp (R - r) / (2 * s))
      (warpedMetric Real.exp Real.exp) (endCoord R s) z := by
  let L : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[-w 0, w 1, w 2 / s]
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp
        all_goals ring
      map_smul' := fun a v => by
        ext i
        fin_cases i <;> simp
        all_goals ring }
  have hL : ∀ w, endCoord R s w = L w + !₂[R - Real.log 2, 0, 0] := fun w => by
    ext i
    fin_cases i <;> simp [endCoord, L]
    all_goals ring
  refine PullsBackNear.of_forall (fun w u v => ?_) z
  rw [funext hL, (L.hasFDerivAt.add_const _).fderiv, warpedMetric_apply, warpedMetric_apply]
  have e : Real.exp (R - w 0 - Real.log 2) = Real.exp (R - w 0) / 2 := by
    rw [Real.exp_sub, Real.exp_log two_pos]
  simp [L, show -w 0 + (R - Real.log 2) = R - w 0 - Real.log 2 by ring, e]
  ring

/-- The coordinates `endCoord R s` are smooth. -/
theorem contDiff_endCoord (R s : ℝ) : ContDiff ℝ ∞ (endCoord R s) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [endCoord] <;> fun_prop

/-- A point at radius at least `R - log 2` lies in the cusp, at height `2 exp (r - R)`. -/
theorem endParam_eq_apply {R s : ℝ} {z : E3} (hz : R - Real.log 2 ≤ z 0) :
    ∃ h : 2 * Real.exp (z 0 - R) ∈ Ici (1 : ℝ), C.endParam R s z =
      C.E (Circle.exp (C.scale * (z 1 - C.shear * z 2 / (s * C.width))),
        Circle.exp (2 * Real.pi * z 2 / (s * C.width)), ⟨2 * Real.exp (z 0 - R), h⟩) := by
  have hy : endCoord R s z 0 ≤ 0 := by
    simp [endCoord]
    linarith
  have e : Real.exp (0 - endCoord R s z 0) = 2 * Real.exp (z 0 - R) := by
    rw [show 0 - endCoord R s z 0 = Real.log 2 + (z 0 - R) by simp [endCoord]; ring, Real.exp_add,
      Real.exp_log two_pos]
  refine ⟨e ▸ Real.one_le_exp (sub_nonneg.2 hy), (C.proj_cuspAffine_eq_apply 0 hy).trans ?_⟩
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext e))
  · refine congrArg Circle.exp ?_
    simp [endCoord]
    left
    ring
  · refine congrArg Circle.exp ?_
    simp [endCoord]
    ring

/-- Two points at radius at least `R - log 2` with the same image differ by a period of the torus
stretched by `s`, and conversely. -/
theorem endParam_eq_iff {R s : ℝ} (hs : s ≠ 0) {z z' : E3} (hz : R - Real.log 2 ≤ z 0)
    (hz' : R - Real.log 2 ≤ z' 0) :
    C.endParam R s z = C.endParam R s z' ↔ z' 0 = z 0 ∧ ∃ m n : ℤ,
      z' 1 = z 1 + m * ‖C.w‖ + n * C.shear ∧ z' 2 = z 2 + n * (s * C.width) := by
  have hy : endCoord R s z 0 ≤ 0 := by
    simp [endCoord]
    linarith
  have hy' : endCoord R s z' 0 ≤ 0 := by
    simp [endCoord]
    linarith
  constructor
  · intro h
    obtain ⟨h0, m, n, h1, h2⟩ := PinchedFilling.exists_int_of_proj_cuspAffine_eq C C.w_eq C.v_eq 0
      hy hy' h
    simp [endCoord] at h0 h1 h2
    refine ⟨h0, m, n, h1, ?_⟩
    field_simp at h2
    linarith
  · rintro ⟨h0, m, n, h1, h2⟩
    have e : endCoord R s z' = endCoord R s z +
        !₂[0, m * ‖C.w‖ + n * C.shear, n * C.width] := by
      ext i
      fin_cases i <;> simp [endCoord, h0, h1, h2]
      · ring
      · field_simp
    rw [endParam, endParam, e]
    exact (PinchedFilling.proj_cuspAffine_add C C.w_eq C.v_eq 0 m n hy).symm

/-- Every point of the cusp, of height `t`, is the image of a point of radius `R + log (t / 2)`. -/
theorem exists_endParam_eq_apply (R : ℝ) {s : ℝ} (hs : s ≠ 0)
    (q : Circle × Circle × Ici (1 : ℝ)) :
    ∃ z : E3, z 0 = R + Real.log ((q.2.2 : ℝ) / 2) ∧ R - Real.log 2 ≤ z 0 ∧
      C.endParam R s z = C.E q := by
  obtain ⟨θ₁, hθ₁⟩ := Circle.exp_surjective q.1
  obtain ⟨θ₂, hθ₂⟩ := Circle.exp_surjective q.2.1
  have ht : (1 : ℝ) ≤ q.2.2 := q.2.2.2
  have ht0 : (0 : ℝ) < q.2.2 := zero_lt_one.trans_le ht
  let z : E3 := !₂[R + Real.log ((q.2.2 : ℝ) / 2),
    θ₁ / C.scale + C.shear * θ₂ / (2 * Real.pi), θ₂ * (s * C.width) / (2 * Real.pi)]
  have hz : R - Real.log 2 ≤ z 0 := by
    show R - Real.log 2 ≤ R + Real.log ((q.2.2 : ℝ) / 2)
    rw [Real.log_div ht0.ne' two_ne_zero]
    linarith [Real.log_nonneg ht]
  refine ⟨z, rfl, hz, ?_⟩
  obtain ⟨h, e⟩ := C.endParam_eq_apply (s := s) hz
  have := C.scale_pos.ne'
  have := C.width_ne_zero
  have := Real.pi_ne_zero
  rw [e]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
  · rw [← hθ₁]
    refine congrArg Circle.exp ?_
    simp [z]
    field_simp
    ring
  · rw [← hθ₂]
    refine congrArg Circle.exp ?_
    simp [z]
    field_simp
  · show 2 * Real.exp (R + Real.log ((q.2.2 : ℝ) / 2) - R) = q.2.2
    rw [add_sub_cancel_left, Real.exp_log (by positivity)]
    ring

/-- In horospherical coordinates `endParam` is a smooth change of coordinates between the two
metrics. -/
theorem exists_endParam_eq_proj (R s : ℝ) :
    ∃ τ : E3 → E3, ContDiff ℝ ∞ τ ∧
      C.endParam R s = (fun z => S.proj (UpperHalfSpace.horo.symm (τ z))) ∧
      ∀ z, PullsBackNear
        (warpedMetric (fun r => Real.exp (R - r) / 2) fun r => Real.exp (R - r) / (2 * s))
        (warpedMetric Real.exp Real.exp) τ z := by
  let γ := fun y : E3 => UpperHalfSpace.horo (moebius C.g (UpperHalfSpace.horo.symm
    (PinchedFilling.cuspAffine C.dir 0 y)))
  have hγ : ContDiff ℝ ∞ γ :=
    (contDiff_horo_isometry (moebius C.g)).comp (PinchedFilling.contDiff_cuspAffine _ _)
  refine ⟨γ ∘ endCoord R s, hγ.comp (contDiff_endCoord R s), funext fun z => ?_, fun z => ?_⟩
  · show C.endParam R s z = S.proj (UpperHalfSpace.horo.symm (UpperHalfSpace.horo _))
    rw [Homeomorph.symm_apply_apply]
    rfl
  · have h := (PinchedFilling.pullsBackNear_cuspAffine C.norm_dir 0 Real.exp (endCoord R s z)).comp
      (PinchedFilling.pullsBackNear_horo_isometry (moebius C.g) _)
      ((PinchedFilling.contDiff_cuspAffine _ _).contDiffAt.of_le (by simp))
      ((contDiff_horo_isometry _).contDiffAt.of_le (by simp))
    simp only [sub_zero] at h
    exact (pullsBackNear_endCoord R s z).comp h
      ((contDiff_endCoord R s).contDiffAt.of_le (by simp)) (hγ.contDiffAt.of_le (by simp))

variable [ChartedSpace E3 X]

/-- `endParam` is smooth. -/
theorem contMDiff_endParam
    (hp : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) (R s : ℝ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (C.endParam R s) := by
  obtain ⟨τ, hτ, hc, -⟩ := C.exists_endParam_eq_proj R s
  exact hc ▸ hp.comp hτ.contMDiff

variable [IsManifold (𝓡 3) ∞ X]
  {gH : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : X => TangentSpace (𝓡 3) x)}

/-- `endParam` pulls the hyperbolic metric back to the metric of a cusp of decreasing radius,
stretched along the core. -/
theorem inner_mfderiv_endParam
    (hp : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : E3 => S.proj (UpperHalfSpace.horo.symm y))
    (hg : ∀ y a b : E3, gH.inner (S.proj (UpperHalfSpace.horo.symm y))
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y a)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y b) =
        warpedMetric Real.exp Real.exp y a b)
    (R s : ℝ) (z a b : E3) :
    gH.inner (C.endParam R s z) (mfderiv (𝓡 3) (𝓡 3) (C.endParam R s) z a)
        (mfderiv (𝓡 3) (𝓡 3) (C.endParam R s) z b) =
      warpedMetric (fun r => Real.exp (R - r) / 2) (fun r => Real.exp (R - r) / (2 * s)) z a b := by
  obtain ⟨τ, hτ, hc, hm⟩ := C.exists_endParam_eq_proj R s
  rw [hc]
  exact (FillingData.inner_mfderiv_proj_comp hp hg hτ hm).2 z a b

end Hyperbolic.CompleteStructure.CuspChart
