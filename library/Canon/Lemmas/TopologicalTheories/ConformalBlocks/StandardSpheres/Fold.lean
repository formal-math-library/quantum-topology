/-
The two foldings of a hemisphere onto a sphere without a pole.
-/
import Canon.Lemmas.Bordism.SphereTorus.MarkedSphere
import Canon.Lemmas.Manifold3.FlatCrossing

/-!
# Folding a hemisphere onto the sphere

For `e = ±1` the map `x ↦ e (2 z x₀, 2 z x₁, 2 z² - 1)`, `z` the height of `x`, doubles the
colatitude measured from a pole: it takes the open hemisphere `0 < e z` diffeomorphically and
preserving the orientation onto the sphere without one pole, and the equator to that pole.  The
two foldings are the two halves of the collapse of a sphere onto two spheres glued at a point.

## Main definitions and results

* `FarTopology.ConformalBlocks.StandardSpheres.fold`: the foldings.
* `FarTopology.ConformalBlocks.StandardSpheres.preservesAt_fold`: their orientation.
* `FarTopology.ConformalBlocks.StandardSpheres.exists_fold_eq`: their image.
-/

open scoped Manifold ContDiff Topology
open Manifold Filter BordismB BordismB.SphereTorus

noncomputable section

namespace FarTopology.ConformalBlocks.StandardSpheres

/-- Three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of three-space. -/
abbrev Sphere2 : Type := Metric.sphere (0 : E3) 1

/-- The height of a point of the sphere. -/
def height (x : Sphere2) : ℝ := (x : E3) 2

/-- The height is continuous. -/
theorem continuous_height : Continuous height :=
  (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val

/-- The height of the point of spherical coordinates `z`. -/
theorem height_sphPt (z : EuclideanSpace ℝ (Fin 2)) :
    height (sphPt z) = Real.cos (Real.pi * z 0) :=
  rfl

/-- The coordinates of a point of the sphere. -/
theorem sum_sq_eq_one (x : Sphere2) : (x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2 = 1 := by
  have h : ‖(x : E3)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- A vector with coordinates of square sum one lies on the sphere. -/
theorem mem_sphere_of_sum_sq {v : E3} (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    v ∈ Metric.sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, h, Real.sqrt_one]

/-- The formula of a folding in space. -/
def foldVec (e : ℝ) (x : E3) : E3 :=
  !₂[e * (2 * x 2 * x 0), e * (2 * x 2 * x 1), e * (2 * x 2 ^ 2 - 1)]

/-- The formula of the inverse of a folding in space. -/
def unfoldVec (e : ℝ) (y : E3) : E3 :=
  !₂[y 0 / (2 * Real.sqrt ((1 + e * y 2) / 2)), y 1 / (2 * Real.sqrt ((1 + e * y 2) / 2)),
    e * Real.sqrt ((1 + e * y 2) / 2)]

variable {e : ℝ} (he : e = 1 ∨ e = -1)

include he in
/-- The square of a sign. -/
theorem sign_sq : e ^ 2 = 1 := by
  rcases he with rfl | rfl <;> norm_num

include he in
/-- The formula of a folding takes the sphere to itself. -/
theorem foldVec_mem (x : Sphere2) : foldVec e x ∈ Metric.sphere (0 : E3) 1 := by
  refine mem_sphere_of_sum_sq ?_
  have h := sum_sq_eq_one x
  simp only [foldVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (4 * (x : E3) 2 ^ 2 * e ^ 2) * h + sign_sq he

/-- **The folding** of sign `e` of the sphere. -/
def fold (x : Sphere2) : Sphere2 :=
  ⟨foldVec e x, foldVec_mem he x⟩

/-- The vector of a folded point. -/
theorem coe_fold (x : Sphere2) : (fold he x : E3) = foldVec e x :=
  rfl

/-- The foldings are smooth. -/
theorem contMDiff_fold : ContMDiff (𝓡 2) (𝓡 2) ∞ (fold he) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : ContDiff ℝ ∞ (foldVec e) := by
    have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : E3 => v i := fun i =>
      contDiff_euclidean.1 contDiff_id i
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_const.mul ((contDiff_const.mul (hp 2)).mul (hp 0))
    · exact contDiff_const.mul ((contDiff_const.mul (hp 2)).mul (hp 1))
    · exact contDiff_const.mul ((contDiff_const.mul ((hp 2).pow 2)).sub contDiff_const)
  exact ContMDiff.codRestrict_sphere (h.contMDiff.comp contMDiff_coe_sphere)
    fun x => (fold he x).2

include he in
/-- The inverse formula undoes the folding on its hemisphere. -/
theorem unfoldVec_foldVec {x : Sphere2} (hx : 0 < e * height x) :
    unfoldVec e (foldVec e x) = x := by
  unfold height at hx
  have hs : Real.sqrt ((1 + e * (e * (2 * (x : E3) 2 ^ 2 - 1))) / 2) = e * (x : E3) 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hx]
    linear_combination (1 / 2 : ℝ) * sign_sq he
  have hz : (x : E3) 2 ≠ 0 := fun h => by simp [h] at hx
  have he0 : e ≠ 0 := fun h => by simp [h] at hx
  ext i
  fin_cases i <;> simp only [unfoldVec, foldVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs]
  · field_simp
  · field_simp
  · linear_combination (x : E3) 2 * sign_sq he

/-- A folding is injective on its hemisphere. -/
theorem injOn_fold : Set.InjOn (fold he) {x | 0 < e * height x} := fun _ hx _ hy h =>
  Subtype.ext ((unfoldVec_foldVec he hx).symm.trans
    ((congrArg (fun v : Sphere2 => unfoldVec e v) h).trans (unfoldVec_foldVec he hy)))

/-- **The image of a hemisphere**: every point of the sphere except the pole of height `-e` is
folded from the hemisphere. -/
theorem exists_fold_eq {y : Sphere2} (hy : height y ≠ -e) :
    ∃ x, 0 < e * height x ∧ fold he x = y := by
  have h := sum_sq_eq_one y
  have he2 := sign_sq he
  unfold height at hy
  have hpos : 0 < (1 + e * (y : E3) 2) / 2 := by
    refine div_pos ?_ two_pos
    have hle : -1 ≤ e * (y : E3) 2 := by
      nlinarith [sq_nonneg ((y : E3) 0), sq_nonneg ((y : E3) 1), sq_nonneg (e * (y : E3) 2 + 1)]
    have hne : e * (y : E3) 2 ≠ -1 := fun hc =>
      hy (by linear_combination e * hc - (y : E3) 2 * he2)
    have := lt_of_le_of_ne hle hne.symm
    linarith
  set s := Real.sqrt ((1 + e * (y : E3) 2) / 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  have hs2 : s ^ 2 = (1 + e * (y : E3) 2) / 2 := Real.sq_sqrt hpos.le
  have hmem : unfoldVec e y ∈ Metric.sphere (0 : E3) 1 := by
    refine mem_sphere_of_sum_sq ?_
    simp only [unfoldVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hs]
    field_simp
    linear_combination h + (4 * s ^ 2) * (s ^ 2) * he2 +
      (4 * s ^ 2 - 2 * (1 - e * (y : E3) 2)) * hs2 + (y : E3) 2 ^ 2 * he2
  refine ⟨⟨unfoldVec e y, hmem⟩, ?_, Subtype.ext ?_⟩
  · simp only [height, unfoldVec, Matrix.cons_val, ← hs]
    rw [← mul_assoc, ← sq, he2, one_mul]
    exact hs0
  · rw [coe_fold]
    ext i
    fin_cases i <;> simp only [unfoldVec, foldVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hs]
    · field_simp
      linear_combination (y : E3) 0 * he2
    · field_simp
      linear_combination (y : E3) 1 * he2
    · linear_combination (2 * e * e ^ 2) * hs2 + (y : E3) 2 * he2 + e * he2 +
        (e ^ 2 * (y : E3) 2) * he2

/-- A folded point of height `-e` lies on the equator. -/
theorem height_fold_ne {x : Sphere2} (hx : height x ≠ 0) : height (fold he x) ≠ -e := by
  intro h
  simp only [height, coe_fold, foldVec, Matrix.cons_val] at h
  refine hx ?_
  have h2 : (x : E3) 2 ^ 2 = 0 := by
    linear_combination (e / 2) * h + (-(x : E3) 2 ^ 2) * sign_sq he
  exact sq_eq_zero_iff.1 h2

/-- In spherical coordinates a folding doubles the colatitude from a pole. -/
theorem fold_sphPt (z : EuclideanSpace ℝ (Fin 2)) :
    fold he (sphPt z) = sphPt !₂[2 * z 0 + (e - 1) / 2, z 1] := by
  have hc := Real.cos_two_mul (Real.pi * z 0)
  have hs := Real.sin_two_mul (Real.pi * z 0)
  have hθ : Real.pi * (2 * z 0 + (e - 1) / 2) = 2 * (Real.pi * z 0) + Real.pi * ((e - 1) / 2) := by
    ring
  have hcos : Real.cos (2 * (Real.pi * z 0) + Real.pi * ((e - 1) / 2)) =
      e * Real.cos (2 * (Real.pi * z 0)) := by
    rcases he with rfl | rfl
    · simp
    · rw [show Real.pi * ((-1 - 1) / 2) = -Real.pi by ring, ← sub_eq_add_neg, Real.cos_sub_pi]
      ring
  have hsin : Real.sin (2 * (Real.pi * z 0) + Real.pi * ((e - 1) / 2)) =
      e * Real.sin (2 * (Real.pi * z 0)) := by
    rcases he with rfl | rfl
    · simp
    · rw [show Real.pi * ((-1 - 1) / 2) = -Real.pi by ring, ← sub_eq_add_neg, Real.sin_sub_pi]
      ring
  apply Subtype.ext
  rw [coe_fold, coe_sphPt, coe_sphPt]
  ext i
  fin_cases i <;> simp only [foldVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hθ, hcos, hsin, hc, hs] <;> ring

/-- The differential of a folding is bijective on its hemisphere. -/
theorem bijective_mfderiv_fold {x : Sphere2} (hx : 0 < e * height x) :
    Function.Bijective (mfderiv (𝓡 2) (𝓡 2) (fold he) x) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hy : (1 + e * (fold he x : E3) 2) / 2 ≠ 0 := fun h => height_fold_ne he
    (fun h0 => by simp [h0] at hx) (show (fold he x : E3) 2 = -e by
      linear_combination (2 * e) * h - (fold he x : E3) 2 * sign_sq he)
  have hp : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun v : E3 => v i) (fold he x : E3) := fun i =>
    (contDiff_euclidean.1 contDiff_id i).contDiffAt
  have hsq := ((contDiffAt_const.add (contDiffAt_const.mul (hp 2))).div_const 2).sqrt hy
    (n := ∞) (f := fun v : E3 => (1 + e * v 2) / 2)
  have hs0 : 2 * Real.sqrt ((1 + e * (fold he x : E3) 2) / 2) ≠ 0 := by
    refine mul_ne_zero two_ne_zero fun h => ?_
    have h3 : 0 < e * (x : E3) 2 := hx
    have := congrArg (fun v : E3 => v 2) (unfoldVec_foldVec he hx)
    simp only [unfoldVec, ← coe_fold he, Matrix.cons_val, h, mul_zero] at this
    simp [← this] at h3
  have hu : ContDiffAt ℝ ∞ (unfoldVec e) (fold he x : E3) := by
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact (hp 0).div (contDiffAt_const.mul hsq) hs0
    · exact (hp 1).div (contDiffAt_const.mul hsq) hs0
    · exact contDiffAt_const.mul hsq
  have hev : (fun y : Sphere2 => (y : E3)) =ᶠ[𝓝 x] fun y => unfoldVec e (fold he y) := by
    filter_upwards [(isOpen_lt continuous_const
      (continuous_const.mul continuous_height)).mem_nhds hx] with y hy
    exact (unfoldVec_foldVec he hy).symm
  have hd := (contMDiff_fold he x).mdifferentiableAt (by simp)
  have hw : ContMDiffAt (𝓡 2) 𝓘(ℝ, E3) ∞ (fun y : Sphere2 => unfoldVec e y) (fold he x) :=
    hu.contMDiffAt.comp (fold he x)
      ((contMDiff_coe_sphere (E := E3) (n := 2) (m := ∞)) (fold he x))
  have hinj : Function.Injective (mfderiv (𝓡 2) (𝓡 2) (fold he) x) := fun v w hvw => by
    refine injective_mvfderiv_subtypeVal_sphere x ?_
    change mfderiv (𝓡 2) 𝓘(ℝ, E3) (fun y : Sphere2 => (y : E3)) x v =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) (fun y : Sphere2 => (y : E3)) x w
    rw [hev.mfderiv_eq]
    exact (mfderiv_comp_apply x (hw.mdifferentiableAt (by simp)) hd v).trans
      ((congrArg _ hvw).trans (mfderiv_comp_apply x (hw.mdifferentiableAt (by simp)) hd w).symm)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) (fold he) x
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩

/-- Off the poles a folding preserves the orientation on its hemisphere. -/
theorem preservesAt_fold_sphPt {z : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < z 0) (h1 : z 0 < 1)
    (h : 0 < e * height (sphPt z)) :
    (sphereOrientation 2).PreservesAt (sphereOrientation 2) (fold he) (sphPt z) := by
  rw [height_sphPt] at h
  have hrange : 0 < 2 * z 0 + (e - 1) / 2 ∧ 2 * z 0 + (e - 1) / 2 < 1 := by
    rcases he with rfl | rfl
    · refine ⟨by linarith, ?_⟩
      by_contra hc
      have : Real.cos (Real.pi * z 0) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      linarith
    · refine ⟨?_, by linarith⟩
      by_contra hc
      have : 0 ≤ Real.cos (Real.pi * z 0) := Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      linarith
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w =>
    !₂[2 * w 0 + (e - 1) / 2, w 1]
  have hF : ContDiff ℝ ∞ F := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact (contDiff_const.mul (contDiff_euclidean.1 contDiff_id 0)).add contDiff_const
    · exact contDiff_euclidean.1 contDiff_id 1
  have hFz : (Orientation.euclidean 2).PreservesAt (Orientation.euclidean 2) F z := by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        (LinearEquiv.ofPlaneMatrix 2 0 0 1 (by norm_num)).toLinearMap
    have hd : fderiv ℝ F z = L := by
      have hFL : F = fun w => L w + !₂[(e - 1) / 2, 0] := by
        funext w
        ext i
        fin_cases i <;> simp [F, L, LinearEquiv.ofPlaneMatrix_apply]
      rw [hFL]
      exact (L.hasFDerivAt.add_const _).fderiv
    rw [Orientation.euclidean_preservesAt_iff_det_pos, hd, Module.Basis.det_apply,
      Matrix.det_fin_two]
    simp [L, Module.Basis.toMatrix_apply, LinearEquiv.ofPlaneMatrix_apply]
  have hcomp : fold he ∘ sphPt = sphPt ∘ F := funext fun w => fold_sphPt he w
  have hd1 := (contMDiff_sphPt (F z)).mdifferentiableAt (by simp)
  refine Orientation.PreservesAt.of_comp_right (preservesAt_sphPt h0 h1) ?_
    ((contMDiff_fold he _).mdifferentiableAt (by simp))
    ((contMDiff_sphPt z).mdifferentiableAt (by simp))
  rw [hcomp]
  exact (preservesAt_sphPt (z := F z) (by simpa [F] using hrange.1)
    (by simpa [F] using hrange.2)).comp hFz hd1 (hF.contMDiff.mdifferentiableAt (by simp))

/-- **A folding preserves the orientation** on its hemisphere. -/
theorem preservesAt_fold {x : Sphere2} (hx : 0 < e * height x) :
    (sphereOrientation 2).PreservesAt (sphereOrientation 2) (fold he) x := by
  by_cases hp : x ≠ north ∧ x ≠ south
  · obtain ⟨z, h0, h1, rfl⟩ := exists_sphPt_eq x hp.1 hp.2
    exact preservesAt_fold_sphPt he h0 h1 hx
  obtain ⟨c, hc, hxc⟩ : ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ sphPt !₂[c, 0] = x := by
    rcases not_and_or.1 hp with h | h <;> rw [not_not] at h
    · exact ⟨0, Or.inl rfl, (sphPt_of_fst_eq_zero (by simp)).trans h.symm⟩
    · exact ⟨1, Or.inr rfl, (sphPt_of_fst_eq_one (by simp)).trans h.symm⟩
  refine Orientation.preservesAt_of_mem_closure ((contMDiff_fold he x).of_le (by simp))
    (bijective_mfderiv_fold he hx) ?_
  have hcont : Continuous fun t : ℝ => sphPt !₂[t, 0] :=
    contMDiff_sphPt.continuous.comp (continuous_vecTwo continuous_id continuous_const)
  have hev : ∀ᶠ t in 𝓝 c, 0 < e * height (sphPt !₂[t, 0]) :=
    ((continuous_const.mul (continuous_height.comp hcont)).tendsto c).eventually
      (lt_mem_nhds (show 0 < e * height (sphPt !₂[c, 0]) by rw [hxc]; exact hx))
  have hcl : c ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    rcases hc with rfl | rfl <;> simp
  rw [← hxc]
  refine mem_closure_iff_frequently.2 ((hcont.tendsto c).frequently ?_)
  refine ((mem_closure_iff_frequently.1 hcl).and_eventually hev).mono fun t ht => ?_
  exact preservesAt_fold_sphPt he (by simpa using ht.1.1) (by simpa using ht.1.2) ht.2

end FarTopology.ConformalBlocks.StandardSpheres

end
