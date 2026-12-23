/-
Complex frames of the planes of the lines in ℂ³ near the line at infinity.
-/
import Canon.Lemmas.ComplementaryLemmas.Clutching.Hopf
import Canon.Lemmas.Manifold.P1Lift.MatrixSpheres
import Canon.Lemmas.Manifold.P1Lift.ProjectiveLines

/-!
# Complex frames over a cone on the Hopf map

The complex projective plane is the cone of the Hopf map.  The planes of the complex lines have a
complex frame over the cone on the three-sphere: it is given by the unit quaternions.  At the base
of the cone it depends only on the image under the Hopf map.

## Main definitions

* `Manifold.P1Fibre.hopfQuaternion`: the Hopf map on the unit quaternions.
* `Manifold.P1Fibre.coneFrame`: the frames over the cone.
* `Manifold.P1Fibre.equatorLine`, `Manifold.P1Fibre.equatorFrame`: the lines at the base of the cone
  and their frames.

## Main results

* `Manifold.P1Fibre.coneFrame_zero`, `Manifold.P1Fibre.coneFrame_one`: the frames at the apex and at
  the base of the cone.
-/

open Kirby Matrix Metric Topology TopCat
open scoped ComplexConjugate Quaternion unitInterval

noncomputable section

namespace Manifold.P1Fibre

open P1Lift ComplementaryLemmas.Clutching

/-- The first column of the matrix of a unit quaternion has length one. -/
theorem norm_column (q : sphere (0 : ℍ[ℝ]) 1) :
    ‖(WithLp.toLp 2 fun i => Quaternion.toMatrix q i 0 : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (q : ℍ[ℝ])
  rw [norm_eq_of_mem_sphere, mul_one, Quaternion.normSq_def'] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Quaternion.toMatrix_apply]
  refine Eq.trans ?_ h
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The first column of the matrix of a unit quaternion. -/
def firstColumn (q : sphere (0 : ℍ[ℝ]) 1) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 fun i => Quaternion.toMatrix q i 0, mem_sphere_zero_iff_norm.2 (norm_column q)⟩

theorem continuous_firstColumn : Continuous firstColumn :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (Quaternion.toMatrixCLM.continuous.comp continuous_subtype_val).matrix_elem i 0)).subtype_mk _

/-- Every point of the sphere is a first column. -/
theorem surjective_firstColumn : Function.Surjective firstColumn := fun p => by
  have h := EuclideanSpace.norm_sq_eq p.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply] at h
  refine ⟨⟨⟨(p.1 0).re, (p.1 0).im, -(p.1 1).re, (p.1 1).im⟩, ?_⟩, Subtype.ext ?_⟩
  · refine mem_sphere_zero_iff_norm.2 ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_)
    refine (sq _).trans ((Quaternion.normSq_eq_norm_mul_self _).symm.trans
      ((Quaternion.normSq_def' _).trans ?_))
    linear_combination -h
  · ext i
    change Quaternion.toMatrix _ i 0 = p.1 i
    rw [Quaternion.toMatrix_apply]
    fin_cases i <;> apply Complex.ext <;> simp

/-- **The Hopf map** on the unit quaternions. -/
def hopfQuaternion : C(sphere (0 : ℍ[ℝ]) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun q => hopf (firstColumn q), by
    have h : Continuous Published3.hopfMap := by
      unfold Published3.hopfMap
      fun_prop
    exact (h.comp (continuous_subtype_val.comp continuous_firstColumn)).subtype_mk _⟩

/-- The Hopf map is a quotient map. -/
theorem isQuotientMap_hopfQuaternion : IsQuotientMap hopfQuaternion := by
  refine hopfQuaternion.continuous.isClosedMap.isQuotientMap hopfQuaternion.continuous fun x => ?_
  obtain ⟨j, hj⟩ : ∃ j, column j x.1 ≠ 0 := by
    by_contra! h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) (h 0)
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) (h 1)
    simp only [column, cons_val, PiLp.zero_apply] at h0 h1
    exact two_ne_zero (α := ℂ) (by linear_combination h0 + h1)
  obtain ⟨q, hq⟩ := surjective_firstColumn (hopfSection j x)
  exact ⟨q, (congrArg hopf hq).trans (hopf_hopfSection hj)⟩

/-- Quaternions with the same image under the Hopf map differ by a complex number. -/
theorem exists_toMatrix_eq {q q' : sphere (0 : ℍ[ℝ]) 1} (h : hopfQuaternion q = hopfQuaternion q') :
    ∃ a : ℂ, a ≠ 0 ∧ Quaternion.toMatrix (q' : ℍ[ℝ]) =
      Quaternion.toMatrix (q : ℍ[ℝ]) * diagonal ![a, conj a] := by
  set p := firstColumn q with hp
  set p' := firstColumn q' with hp'
  have hc (j : Fin 2) : (2 * conj (p.1 j)) • p.1 = (2 * conj (p'.1 j)) • p'.1 := by
    rw [← column_hopf, ← column_hopf]
    exact congrArg (fun x => column j x.1) h
  obtain ⟨j, hj⟩ : ∃ j, p.1 j ≠ 0 := by
    by_contra! h0
    exact ne_zero_of_mem_unit_sphere p (PiLp.ext h0)
  have hj' : p'.1 j ≠ 0 := fun h0 => by
    have h1 := hc j
    rw [h0, map_zero, mul_zero, zero_smul] at h1
    exact smul_ne_zero (mul_ne_zero two_ne_zero ((map_ne_zero _).2 hj))
      (ne_zero_of_mem_unit_sphere p) h1
  have hj2 := (map_ne_zero (starRingEnd ℂ)).2 hj'
  refine ⟨conj (p.1 j) / conj (p'.1 j), div_ne_zero ((map_ne_zero _).2 hj) hj2, ?_⟩
  have ha (i : Fin 2) : Quaternion.toMatrix (q' : ℍ[ℝ]) i 0 =
      Quaternion.toMatrix (q : ℍ[ℝ]) i 0 * (conj (p.1 j) / conj (p'.1 j)) := by
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v i) (hc j)
    have h2 : 2 * conj (p.1 j) * Quaternion.toMatrix (q : ℍ[ℝ]) i 0 =
      2 * conj (p'.1 j) * Quaternion.toMatrix (q' : ℍ[ℝ]) i 0 := h1
    field_simp
    linear_combination -h2 / 2
  have hs (r : ℍ[ℝ]) : Quaternion.toMatrix r 0 1 = -conj (Quaternion.toMatrix r 1 0) ∧
      Quaternion.toMatrix r 1 1 = conj (Quaternion.toMatrix r 0 0) := by
    rw [Quaternion.toMatrix_apply]
    constructor <;> apply Complex.ext <;> simp
  ext i k
  rw [mul_diagonal]
  fin_cases k
  · exact ha i
  · fin_cases i
    · change Quaternion.toMatrix (q' : ℍ[ℝ]) 0 1 = Quaternion.toMatrix (q : ℍ[ℝ]) 0 1 * conj _
      rw [(hs _).1, (hs _).1, ha, map_mul, neg_mul]
    · change Quaternion.toMatrix (q' : ℍ[ℝ]) 1 1 = Quaternion.toMatrix (q : ℍ[ℝ]) 1 1 * conj _
      rw [(hs _).2, (hs _).2, ha, map_mul]

/-- The points of the cone on the three-sphere: a multiple of the first column of the matrix of a
unit quaternion, and the height. -/
def coneVector : C(I × sphere (0 : ℍ[ℝ]) 1, {v : Fin 3 → ℂ // v ≠ 0}) where
  toFun p := ⟨![(p.1 : ℝ) * Quaternion.toMatrix p.2 0 0, (p.1 : ℝ) * Quaternion.toMatrix p.2 1 0,
    (1 - (p.1 : ℝ) : ℝ)], fun h => by
      have h2 : (1 - (p.1 : ℝ) : ℝ) = 0 := Complex.ofReal_injective (congrFun h 2)
      have h1 : ((p.1 : ℝ) : ℂ) = 1 := by rw [← sub_eq_zero.1 h2, Complex.ofReal_one]
      refine ne_zero_of_mem_unit_sphere (firstColumn p.2) (PiLp.ext fun i => ?_)
      fin_cases i
      · exact (one_mul _).symm.trans (h1 ▸ congrFun h 0)
      · exact (one_mul _).symm.trans (h1 ▸ congrFun h 1)⟩
  continuous_toFun := by
    have h (i : Fin 2) : Continuous fun p : I × sphere (0 : ℍ[ℝ]) 1 =>
        Quaternion.toMatrix p.2 i 0 :=
      ((Quaternion.toMatrixCLM.continuous.comp continuous_subtype_val).matrix_elem i 0).comp
        continuous_snd
    have ht : Continuous fun p : I × sphere (0 : ℍ[ℝ]) 1 => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    refine (continuous_pi fun i => ?_).subtype_mk _
    fin_cases i
    · exact (Complex.continuous_ofReal.comp ht).mul (h 0)
    · exact (Complex.continuous_ofReal.comp ht).mul (h 1)
    · exact Complex.continuous_ofReal.comp (continuous_const.sub ht)

/-- **The complex frames over the cone.** -/
def coneFrame : C(I × sphere (0 : ℍ[ℝ]) 1, FramedPlane) :=
  ⟨fun p => lineFramed (coneVector p) (coneVector p).2 (quaternionOrbit twist p.2),
    continuous_lineFramed (continuous_subtype_val.comp coneVector.continuous) _
      ((quaternionOrbit twist).continuous.comp continuous_snd)⟩

/-- The frame at a point of the cone is one of the plane of the line of this point. -/
theorem plane_coneFrame (p : I × sphere (0 : ℍ[ℝ]) 1) :
    (coneFrame p).plane = lines (ProjectivePlane.mk (coneVector p)) := rfl

/-- The third basis vector is not zero. -/
theorem apex_ne_zero : (![0, 0, 1] : Fin 3 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 2)

/-- At the apex of the cone all frames are frames of one plane. -/
theorem coneFrame_zero (q : sphere (0 : ℍ[ℝ]) 1) :
    coneFrame (0, q) = lineFramed ![0, 0, 1] apex_ne_zero (quaternionOrbit twist q) := by
  have hv (v : Fin 3 → ℂ) (hv : v ≠ 0) (h : v = ![0, 0, 1]) :
      lineFramed v hv (quaternionOrbit twist q) =
        lineFramed ![0, 0, 1] apex_ne_zero (quaternionOrbit twist q) := by
    subst h
    rfl
  exact hv _ (coneVector (0, q)).2 (by simp [coneVector])

/-- At the base of the cone quaternions with the same image under the Hopf map have proportional
vectors, and their frames change accordingly. -/
theorem exists_coneVector_eq {q q' : sphere (0 : ℍ[ℝ]) 1}
    (h : hopfQuaternion q = hopfQuaternion q') :
    ∃ a : ℂ, a • (coneVector (1, q)).1 = coneVector (1, q') ∧ (quaternionOrbit twist q').1 =
      (quaternionOrbit twist q).1 * (scaleMatrix a).map (↑) := by
  obtain ⟨a, -, ha⟩ := exists_toMatrix_eq h
  refine ⟨a, funext fun i => ?_, ?_⟩
  · have h1 (i : Fin 2) : Quaternion.toMatrix (q' : ℍ[ℝ]) i 0 =
        a * Quaternion.toMatrix (q : ℍ[ℝ]) i 0 := by
      rw [ha, mul_diagonal]
      exact mul_comm _ _
    fin_cases i <;> simp [coneVector, h1]
  · have h1 : (quaternionBlock q').1 = (quaternionBlock q).1 * diagonal ![1, a, conj a] := by
      rw [coe_quaternionBlock, coe_quaternionBlock, ha]
      ext i k
      rw [mul_diagonal]
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k
      · simp [Gauge.firstRowBlock]
      · simp [Gauge.firstRowBlock]
      · simp [Gauge.firstRowBlock]
      · exact mul_diagonal ![a, conj a] _ i k
    change (quaternionBlock q').1 * twist.1 = (quaternionBlock q).1 * twist.1 * _
    rw [h1, mul_assoc, diagonal_mul_twist, mul_assoc]

/-- The line of a unit quaternion at the base of the cone. -/
def baseLine : C(sphere (0 : ℍ[ℝ]) 1, ProjectivePlane) :=
  ⟨fun q => ProjectivePlane.mk (coneVector (1, q)),
    ProjectivePlane.continuous_mk.comp (coneVector.continuous.comp (Continuous.prodMk_right 1))⟩

/-- It depends only on the image under the Hopf map. -/
theorem factorsThrough_baseLine : Function.FactorsThrough baseLine hopfQuaternion :=
  fun q q' h => by
    obtain ⟨a, ha, -⟩ := exists_coneVector_eq h.symm
    exact ProjectivePlane.mk_eq_mk_iff.2 ⟨a, ha⟩

/-- The frame of a unit quaternion at the base of the cone. -/
def baseFrame : C(sphere (0 : ℍ[ℝ]) 1, FramedPlane) :=
  ⟨fun q => coneFrame (1, q), coneFrame.continuous.comp (Continuous.prodMk_right 1)⟩

/-- It depends only on the image under the Hopf map. -/
theorem factorsThrough_baseFrame : Function.FactorsThrough baseFrame hopfQuaternion :=
  fun q q' h => by
    obtain ⟨a, ha, hA⟩ := exists_coneVector_eq h
    have hv (v : Fin 3 → ℂ) (hv : v ≠ 0) (hav : a • (coneVector (1, q)).1 = v) :
        lineFramed _ (coneVector (1, q)).2 (quaternionOrbit twist q) =
          lineFramed v hv (quaternionOrbit twist q') := by
      subst hav
      exact lineFramed_smul _ hv hA
    exact hv _ (coneVector (1, q')).2 ha

/-- The lines at the base of the cone. -/
def equatorLine : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ProjectivePlane) :=
  isQuotientMap_hopfQuaternion.lift baseLine factorsThrough_baseLine

/-- **The frames at the base of the cone.** -/
def equatorFrame : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, FramedPlane) :=
  isQuotientMap_hopfQuaternion.lift baseFrame factorsThrough_baseFrame

/-- The line at a point of the base of the cone. -/
theorem equatorLine_hopfQuaternion (q : sphere (0 : ℍ[ℝ]) 1) :
    equatorLine (hopfQuaternion q) = ProjectivePlane.mk (coneVector (1, q)) :=
  DFunLike.congr_fun (isQuotientMap_hopfQuaternion.lift_comp baseLine factorsThrough_baseLine) q

/-- **At the base of the cone** the frame depends only on the image under the Hopf map. -/
theorem coneFrame_one (q : sphere (0 : ℍ[ℝ]) 1) :
    coneFrame (1, q) = equatorFrame (hopfQuaternion q) :=
  (DFunLike.congr_fun
    (isQuotientMap_hopfQuaternion.lift_comp baseFrame factorsThrough_baseFrame) q).symm

/-- The lines at the base of the cone lie in the line at infinity. -/
theorem equatorLine_notMem_affine (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    equatorLine x ∉ ProjectivePlane.affine 2 := by
  obtain ⟨q, rfl⟩ := isQuotientMap_hopfQuaternion.surjective x
  rw [equatorLine_hopfQuaternion, ProjectivePlane.mk_mem_affine, not_not]
  simp [coneVector]

/-- The frames at the base of the cone are those of these lines. -/
theorem plane_equatorFrame (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (equatorFrame x).plane = lines (equatorLine x) := by
  obtain ⟨q, rfl⟩ := isQuotientMap_hopfQuaternion.surjective x
  rw [← coneFrame_one, equatorLine_hopfQuaternion, plane_coneFrame]

end Manifold.P1Fibre
