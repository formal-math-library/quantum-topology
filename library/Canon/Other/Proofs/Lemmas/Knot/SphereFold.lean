import Canon.Other.Proofs.Lemmas.Knot.SphereCurves
import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# The sphere cut along its equator

The map `(x, y, z) ↦ (2zx, 2zy, 2z² - 1)` carries each open hemisphere diffeomorphically onto the
sphere without its south pole, preserving orientation on the northern one; followed by the
antipodal map it does so on the southern one onto the sphere without its north pole.
-/

noncomputable section

open Module Set Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.SphereCurves

/-- The height of a point of the sphere. -/
def zCoord (P : UnitSphere 2) : ℝ := (P : EuclideanSpace ℝ (Fin 3)) 2

theorem continuous_zCoord : Continuous zCoord :=
  ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous).comp
    continuous_subtype_val

theorem sum_sq (P : UnitSphere 2) :
    (P : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (P : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (P : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have h := P.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa [Fin.sum_univ_three] using h

theorem mem_sphere_of_sum_sq {v : EuclideanSpace ℝ (Fin 3)}
    (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simpa [Fin.sum_univ_three] using h

/-- The folding map on space. -/
def foldMap (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * v 2 * v 0, 2 * v 2 * v 1, 2 * v 2 ^ 2 - 1]

theorem foldMap_mem (P : UnitSphere 2) : foldMap P ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  mem_sphere_of_sum_sq (by
    simp [foldMap]
    linear_combination 4 * (P : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 * sum_sq P)

/-- The folding map of the sphere. -/
def fold (P : UnitSphere 2) : UnitSphere 2 := ⟨foldMap P, foldMap_mem P⟩

theorem contDiff_foldMap : ContDiff ℝ ∞ foldMap :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp [foldMap] <;> fun_prop

theorem contMDiff_fold : ContMDiff (𝓡 2) (𝓡 2) ∞ fold := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (contDiff_foldMap.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere (n := 2)
    foldMap_mem

theorem contMDiff_neg_fold : ContMDiff (𝓡 2) (𝓡 2) ∞ fun P => -fold P := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact contMDiff_neg_sphere.comp contMDiff_fold

/-- A tangent vector to the sphere is orthogonal to the point. -/
theorem inner_sphereIncl (P : UnitSphere 2) (u : EuclideanSpace ℝ (Fin 2)) :
    (P : EuclideanSpace ℝ (Fin 3)) 0 * sphereIncl P u 0 +
      (P : EuclideanSpace ℝ (Fin 3)) 1 * sphereIncl P u 1 +
      (P : EuclideanSpace ℝ (Fin 3)) 2 * sphereIncl P u 2 = 0 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : sphereIncl P u ∈ (ℝ ∙ (P : EuclideanSpace ℝ (Fin 3)))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := 2) P]
    exact ⟨u, rfl⟩
  have h' := Submodule.mem_orthogonal_singleton_iff_inner_right.1 h
  simp [PiLp.inner_apply, Fin.sum_univ_three] at h'
  linarith

/-- The derivative of the folding map of space. -/
theorem fderiv_foldMap (v a : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ foldMap v a =
      !₂[2 * (v 2 * a 0 + v 0 * a 2), 2 * (v 2 * a 1 + v 1 * a 2), 4 * v 2 * a 2] := by
  let p (j : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hp : ∀ j, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) => w j) (p j) v :=
    fun j => (p j).hasFDerivAt
  have hc : ∀ j, fderiv ℝ (fun w => foldMap w j) v a = fderiv ℝ foldMap v a j := fun j => by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp v
      ((contDiff_foldMap.differentiable (by simp)) v).hasFDerivAt
    exact DFunLike.congr_fun (show HasFDerivAt (fun w => foldMap w j) _ v from h).fderiv a
  ext j
  rw [← hc]
  fin_cases j
  · simp [foldMap, p, (((hp 2).const_mul 2).fun_mul (hp 0)).fderiv]; ring
  · simp [foldMap, p, (((hp 2).const_mul 2).fun_mul (hp 1)).fderiv]; ring
  · show fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) => 2 * w 2 ^ 2 - 1) v a = 4 * v 2 * a 2
    simp only [pow_two, ← mul_assoc]
    rw [((((hp 2).const_mul 2).fun_mul (hp 2)).sub_const 1).fderiv]
    simp [p]; ring

/-- The differential of the folding map, seen in space. -/
theorem sphereIncl_differential_fold (P : UnitSphere 2) (u : EuclideanSpace ℝ (Fin 2)) :
    sphereIncl (fold P) (differential (𝓡 2) (𝓡 2) fold P u) =
      fderiv ℝ foldMap P (sphereIncl P u) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hι : ContMDiff (𝓡 2) (𝓡 3) 1 (Subtype.val : UnitSphere 2 → EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_coe_sphere
  have h1 := mfderiv_comp P ((hι (fold P)).mdifferentiableAt one_ne_zero)
    ((contMDiff_fold P).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp P
    ((contDiff_foldMap.differentiable (by simp)) (P : EuclideanSpace ℝ (Fin 3))).mdifferentiableAt
    ((hι P).mdifferentiableAt one_ne_zero)
  rw [mfderiv_eq_fderiv] at h2
  exact (DFunLike.congr_fun h1 u).symm.trans (DFunLike.congr_fun h2 u)

theorem sphereIncl_differential_neg_fold (P : UnitSphere 2) (u : EuclideanSpace ℝ (Fin 2)) :
    sphereIncl (-fold P) (differential (𝓡 2) (𝓡 2) (fun Q => -fold Q) P u) =
      -fderiv ℝ foldMap P (sphereIncl P u) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hι : ContMDiff (𝓡 2) (𝓡 3) 1 (Subtype.val : UnitSphere 2 → EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_coe_sphere
  have h1 := mfderiv_comp P ((hι (-fold P)).mdifferentiableAt one_ne_zero)
    ((contMDiff_neg_fold P).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp P
    ((contDiff_foldMap.differentiable (by simp)).neg
      (P : EuclideanSpace ℝ (Fin 3))).mdifferentiableAt
    ((hι P).mdifferentiableAt one_ne_zero)
  rw [mfderiv_eq_fderiv, fderiv_neg] at h2
  exact (DFunLike.congr_fun h1 u).symm.trans (DFunLike.congr_fun h2 u)

/-- The Jacobian of the folding map: it multiplies the area of a tangent frame by `4z`. -/
theorem det_foldMap (P : UnitSphere 2) (u w : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.of ![(fold P : EuclideanSpace ℝ (Fin 3)).ofLp,
        (fderiv ℝ foldMap P (sphereIncl P u)).ofLp,
        (fderiv ℝ foldMap P (sphereIncl P w)).ofLp]).det =
      4 * zCoord P * (Matrix.of ![(P : EuclideanSpace ℝ (Fin 3)).ofLp, (sphereIncl P u).ofLp,
        (sphereIncl P w).ofLp]).det := by
  have hu := inner_sphereIncl P u
  have hw := inner_sphereIncl P w
  have hP := sum_sq P
  simp only [fderiv_foldMap, fold, foldMap, zCoord, Matrix.det_fin_three]
  simp
  set x := (P : EuclideanSpace ℝ (Fin 3)) 0
  set y := (P : EuclideanSpace ℝ (Fin 3)) 1
  set z := (P : EuclideanSpace ℝ (Fin 3)) 2
  set a := sphereIncl P u
  set b := sphereIncl P w
  set D := x * (a 1 * b 2 - a 2 * b 1) + y * (a 2 * b 0 - a 0 * b 2) +
    z * (a 0 * b 1 - a 1 * b 0) with hD
  have k0 : a 1 * b 2 - a 2 * b 1 = x * D := by
    linear_combination (y * b 2 - z * b 1) * hu - (y * a 2 - z * a 1) * hw +
      (-(a 1 * b 2 - a 2 * b 1)) * hP
  have k1 : a 2 * b 0 - a 0 * b 2 = y * D := by
    linear_combination (z * b 0 - x * b 2) * hu - (z * a 0 - x * a 2) * hw +
      (-(a 2 * b 0 - a 0 * b 2)) * hP
  have k2 : a 0 * b 1 - a 1 * b 0 = z * D := by
    linear_combination (x * b 1 - y * b 0) * hu - (x * a 1 - y * a 0) * hw +
      (-(a 0 * b 1 - a 1 * b 0)) * hP
  linear_combination (4 * z * x * (2 * z ^ 2 + 1) - 4 * z * x) * k0 +
    (4 * z * y * (2 * z ^ 2 + 1) - 4 * z * y) * k1 +
    (4 * z ^ 2 * (2 * z ^ 2 - 1) - 4 * z ^ 2) * k2 +
    (8 * z ^ 3 * D) * hP

/-- The folding map preserves orientation on the northern hemisphere. -/
theorem preservesOrientation_fold {P : UnitSphere 2} (h : 0 < zCoord P) :
    PreservesOrientation (differential (𝓡 2) (𝓡 2) fold P).toLinearMap
      ((ManifoldOrientation.sphere 2).orient P)
      ((ManifoldOrientation.sphere 2).orient (fold P)) := by
  refine ⟨rfl, fun v => ?_⟩
  rw [show (ManifoldOrientation.sphere 2).orient P = sphereTangentOrientation P from rfl,
    show (ManifoldOrientation.sphere 2).orient (fold P) = sphereTangentOrientation (fold P)
      from rfl,
    isPositiveFrame_sphereTangentOrientation_two, isPositiveFrame_sphereTangentOrientation_two]
  simp only [frameMap, ContinuousLinearMap.coe_coe, Fin.cast_eq_self,
    sphereIncl_differential_fold, det_foldMap]
  exact (mul_pos_iff_of_pos_left (by linarith)).symm

/-- The folding map followed by the antipodal map preserves orientation on the southern
hemisphere. -/
theorem preservesOrientation_neg_fold {P : UnitSphere 2} (h : zCoord P < 0) :
    PreservesOrientation (differential (𝓡 2) (𝓡 2) (fun Q => -fold Q) P).toLinearMap
      ((ManifoldOrientation.sphere 2).orient P)
      ((ManifoldOrientation.sphere 2).orient (-fold P)) := by
  refine ⟨rfl, fun v => ?_⟩
  rw [show (ManifoldOrientation.sphere 2).orient P = sphereTangentOrientation P from rfl,
    show (ManifoldOrientation.sphere 2).orient (-fold P) = sphereTangentOrientation (-fold P)
      from rfl,
    isPositiveFrame_sphereTangentOrientation_two, isPositiveFrame_sphereTangentOrientation_two]
  have hdet := det_foldMap P (v (Fin.cast finrank_euclideanSpace_fin.symm 0))
    (v (Fin.cast finrank_euclideanSpace_fin.symm 1))
  simp only [frameMap, ContinuousLinearMap.coe_coe, Fin.cast_eq_self,
    sphereIncl_differential_neg_fold]
  simp [Matrix.det_fin_three] at hdet ⊢
  constructor <;> intro hpos <;> nlinarith

/-- The south pole. -/
def southPole : UnitSphere 2 :=
  ⟨!₂[0, 0, -1], mem_sphere_of_sum_sq (by simp)⟩

theorem eq_southPole_iff {P : UnitSphere 2} : P = southPole ↔ zCoord P = -1 := by
  refine ⟨fun h => by subst h; simp [zCoord, southPole], fun h => ?_⟩
  have := sum_sq P
  rw [show (P : EuclideanSpace ℝ (Fin 3)) 2 = -1 from h] at this
  have h0 : (P : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
    nlinarith [sq_nonneg ((P : EuclideanSpace ℝ (Fin 3)) 1)]
  have h1 : (P : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
    nlinarith [sq_nonneg ((P : EuclideanSpace ℝ (Fin 3)) 0)]
  refine Subtype.ext ?_
  ext j
  fin_cases j <;> simp [southPole, h0, h1, show (P : EuclideanSpace ℝ (Fin 3)) 2 = -1 from h]

theorem neg_one_le_zCoord (P : UnitSphere 2) : -1 ≤ zCoord P := by
  have := sum_sq P
  simp only [zCoord]
  nlinarith [sq_nonneg ((P : EuclideanSpace ℝ (Fin 3)) 0),
    sq_nonneg ((P : EuclideanSpace ℝ (Fin 3)) 1)]

/-- The height of the preimage of a point in the northern hemisphere. -/
def unfoldHeight (v : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.sqrt ((1 + v 2) / 2)

/-- The inverse of the folding map on space. -/
def unfoldMap (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 0 / (2 * unfoldHeight v), v 1 / (2 * unfoldHeight v), unfoldHeight v]

theorem unfoldHeight_sq (Q : UnitSphere 2) :
    unfoldHeight Q ^ 2 = (1 + (Q : EuclideanSpace ℝ (Fin 3)) 2) / 2 :=
  Real.sq_sqrt (by
    have : -1 ≤ (Q : EuclideanSpace ℝ (Fin 3)) 2 := neg_one_le_zCoord Q
    linarith)

theorem unfoldHeight_pos {Q : UnitSphere 2} (h : Q ≠ southPole) : 0 < unfoldHeight Q := by
  refine Real.sqrt_pos.2 ?_
  rcases (neg_one_le_zCoord Q).lt_or_eq with h' | h'
  · simp only [zCoord] at h'; linarith
  · exact absurd (eq_southPole_iff.2 h'.symm) h

open scoped Classical in
/-- The inverse of the folding map on the northern hemisphere; at the south pole it is the south
pole. -/
def unfold (Q : UnitSphere 2) : UnitSphere 2 :=
  if h : Q = southPole then southPole else ⟨unfoldMap Q, mem_sphere_of_sum_sq (by
    have hr := unfoldHeight_pos h
    have h2 := unfoldHeight_sq Q
    have hs := sum_sq Q
    simp [unfoldMap]
    field_simp
    linear_combination hs + (4 * unfoldHeight Q ^ 2 +
      2 * (Q : EuclideanSpace ℝ (Fin 3)) 2 - 2) * h2)⟩

theorem coe_unfold {Q : UnitSphere 2} (h : Q ≠ southPole) :
    (unfold Q : EuclideanSpace ℝ (Fin 3)) = unfoldMap Q := by
  rw [unfold, dif_neg h]

theorem zCoord_unfold {Q : UnitSphere 2} (h : Q ≠ southPole) : 0 < zCoord (unfold Q) := by
  rw [zCoord, coe_unfold h]
  simpa [unfoldMap] using unfoldHeight_pos h

theorem fold_unfold {Q : UnitSphere 2} (h : Q ≠ southPole) : fold (unfold Q) = Q := by
  refine Subtype.ext ?_
  have hr := unfoldHeight_pos h
  have h2 := unfoldHeight_sq Q
  ext j
  fin_cases j <;> simp [fold, foldMap, coe_unfold h, unfoldMap] <;> field_simp
  linear_combination 2 * h2

theorem fold_eq_southPole_iff {P : UnitSphere 2} : fold P = southPole ↔ zCoord P = 0 := by
  rw [eq_southPole_iff]
  simp [zCoord, fold, foldMap]

theorem fold_neg (P : UnitSphere 2) : fold (-P) = fold P := by
  refine Subtype.ext ?_
  ext j
  fin_cases j <;> simp [fold, foldMap]

theorem unfold_fold {P : UnitSphere 2} (h : 0 < zCoord P) : unfold (fold P) = P := by
  refine Subtype.ext ?_
  have hne : fold P ≠ southPole := fun e => h.ne' (fold_eq_southPole_iff.1 e)
  have hz : 0 < (P : EuclideanSpace ℝ (Fin 3)) 2 := h
  rw [coe_unfold hne]
  have hu : unfoldHeight (fold P : EuclideanSpace ℝ (Fin 3)) = (P : EuclideanSpace ℝ (Fin 3)) 2 := by
    rw [unfoldHeight, show (1 + (fold P : EuclideanSpace ℝ (Fin 3)) 2) / 2 =
      (P : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 by simp [fold, foldMap], Real.sqrt_sq hz.le]
  ext j
  fin_cases j <;> simp [unfoldMap, hu] <;> simp [fold, foldMap, hz.ne']

theorem contMDiffOn_unfold : ContMDiffOn (𝓡 2) (𝓡 2) ∞ unfold {southPole}ᶜ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro Q hQ
  let U : TopologicalSpace.Opens (UnitSphere 2) := ⟨{southPole}ᶜ, isOpen_compl_singleton⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨Q, hQ⟩)).1 ?_
  have hval : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun x : U => unfoldMap (x : UnitSphere 2) := by
    intro x
    have hr : 0 < (1 + ((x : UnitSphere 2) : EuclideanSpace ℝ (Fin 3)) 2) / 2 :=
      Real.sqrt_pos.1 (unfoldHeight_pos x.2)
    have hd : ContDiffAt ℝ ∞ unfoldMap ((x : UnitSphere 2) : EuclideanSpace ℝ (Fin 3)) := by
      refine contDiffAt_euclidean.2 fun j => ?_
      have h0 : ContDiffAt ℝ ∞ unfoldHeight ((x : UnitSphere 2) : EuclideanSpace ℝ (Fin 3)) :=
        ContDiffAt.sqrt (by fun_prop) hr.ne'
      have hne : 2 * unfoldHeight ((x : UnitSphere 2) : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Real.sqrt_pos.2 hr).ne'
      fin_cases j
      · exact (show ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v 0) _ by fun_prop).div
          (contDiffAt_const.mul h0) hne
      · exact (show ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v 1) _ by fun_prop).div
          (contDiffAt_const.mul h0) hne
      · exact h0
    have hv : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        fun x : U => ((x : UnitSphere 2) : EuclideanSpace ℝ (Fin 3)) :=
      (contMDiff_coe_sphere (n := 2)).comp contMDiff_subtype_val
    exact hd.contMDiffAt.comp (f := fun x : U => ((x : UnitSphere 2) : EuclideanSpace ℝ (Fin 3))) x (hv x)
  have hco : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun x : U => (unfold (x : UnitSphere 2) : EuclideanSpace ℝ (Fin 3)) := by
    simpa only [funext fun x : U => coe_unfold x.2] using hval
  exact hco.codRestrict_sphere (n := 2) (fun x : U => (unfold (x : UnitSphere 2)).2) ⟨Q, hQ⟩

/-- The circle of radius `r` at height `z` on the sphere, run eastwards. -/
def latitude (r z t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r * Real.cos (2 * Real.pi * t), r * Real.sin (2 * Real.pi * t), z]

theorem latitude_mem {r z : ℝ} (h : r ^ 2 + z ^ 2 = 1) (t : ℝ) :
    latitude r z t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  mem_sphere_of_sum_sq (by
    simp [latitude]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t) + h)

theorem contDiff_latitude (r z : ℝ) : ContDiff ℝ ∞ (latitude r z) :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp [latitude] <;> fun_prop

theorem periodic_latitude (r z : ℝ) : Function.Periodic (latitude r z) 1 := fun t => by
  ext j; fin_cases j <;> simp [latitude, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem deriv_latitude_ne {r z : ℝ} (hr : r ≠ 0) (t : ℝ) : deriv (latitude r z) t ≠ 0 :=
  fun h0 => by
  have hc : ∀ j, deriv (fun u => latitude r z u j) t = 0 := fun j => by
    rw [← deriv_coord (contDiff_latitude r z) t j, h0]
    rfl
  have e0 := hc 0
  have e1 := hc 1
  simp [latitude, (hasDerivAt_two_pi_mul t).cos.deriv, (hasDerivAt_two_pi_mul t).sin.deriv, hr,
    Real.pi_ne_zero] at e0 e1
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  simp [e0, e1] at this

theorem latitude_injective_mod {r z a b : ℝ} (hr : r ≠ 0) (e : latitude r z a = latitude r z b) :
    ∃ k : ℤ, b = a + k :=
  exists_int_of_cos_sin
    (mul_left_cancel₀ hr
      (by simpa [latitude] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e))
    (mul_left_cancel₀ hr
      (by simpa [latitude] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e))

end Canon.SphereCurves

end
