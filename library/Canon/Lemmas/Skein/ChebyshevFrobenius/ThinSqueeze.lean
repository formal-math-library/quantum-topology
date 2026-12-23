/-
A squeeze of the normal plane of the first axis which is the identity near the axis.
-/
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.BallCompress

/-!
# A squeeze of the normal plane which is the identity near the axis

The tube along the core of a band is obtained from an extension `Ψ` of the band to `ℝ³` by a
squeeze of the two coordinates normal to the first axis.  Here the squeeze is the identity on the
tube of radius `a` about the axis and takes its values in the tube of radius `2 a`, so that the
squeezed map is still `Ψ` near the axis.

## Main definitions and results

* `Skein.KCF.thinLine a`: a smooth increasing function of the line, the identity on `[-a, a]`,
  with values in `(-2 a, 2 a)`.
* `Skein.KCF.thinSqueeze a`: the map of `ℝ³` keeping the first coordinate and applying
  `thinLine a` to the two others; `Skein.KCF.thinSqueeze_of_abs_le`,
  `Skein.KCF.abs_thinSqueeze_le`.
* `Skein.KCF.isLatticeCover_comp_thinSqueeze`: a periodic map which preserves orientation and is
  injective modulo the period on a box about the axis becomes, after the squeeze into the box, an
  orientation-preserving map whose fibres are the classes modulo the period.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

open Skein.CoreTube

/-- A smooth increasing function of `t` with values in `(-2 a, 2 a)`, the identity on
`[-a, a]`. -/
def thinLine (a t : ℝ) : ℝ :=
  a / 3 * compressLine 3 (3 * t / a)

/-- The function `thinLine a` is smooth. -/
theorem contDiff_thinLine (a : ℝ) : ContDiff ℝ ∞ (thinLine a) := by
  unfold thinLine
  exact contDiff_const.mul
    ((contDiff_compressLine 3).comp ((contDiff_const.mul contDiff_id).div_const a))

/-- The function `thinLine a` is the identity on `[-a, a]`. -/
theorem thinLine_of_abs_le {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : |t| ≤ a) : thinLine a t = t := by
  have h : |3 * t / a| ≤ 3 := by
    rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      div_le_iff₀ ha]
    linarith
  rw [thinLine, compressLine_of_abs_le (by norm_num) h]
  field_simp

/-- The function `thinLine a` takes its values in `(-2 a, 2 a)`. -/
theorem abs_thinLine_lt {a : ℝ} (ha : 0 < a) (t : ℝ) : |thinLine a t| < 2 * a := by
  have h := abs_compressLine_lt (ε := 3) (by norm_num) (3 * t / a)
  rw [thinLine, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < a / 3)]
  nlinarith

/-- The function `thinLine a` has positive derivative. -/
theorem deriv_thinLine_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < deriv (thinLine a) t := by
  have h1 : HasDerivAt (fun t : ℝ => 3 * t / a) (3 / a) t := by
    simpa using ((hasDerivAt_id t).const_mul (3 : ℝ)).div_const a
  have h2 : HasDerivAt (compressLine 3) (deriv (compressLine 3) (3 * t / a)) (3 * t / a) :=
    ((contDiff_compressLine 3).differentiable (by simp) _).hasDerivAt
  have h3 : HasDerivAt (thinLine a) (a / 3 * (deriv (compressLine 3) (3 * t / a) * (3 / a))) t :=
    (h2.comp t h1).const_mul (a / 3)
  rw [h3.deriv]
  have h4 := deriv_compressLine_pos (ε := 3) (by norm_num) (3 * t / a)
  positivity

/-- The squeeze of `ℝ³` onto the tube of radius `2 a` about the first axis which is the identity
on the tube of radius `a`: the first coordinate is kept, `thinLine a` is applied to the two
others. -/
def thinSqueeze (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, thinLine a (q 1), thinLine a (q 2)]

/-- The coordinates of the image of a point under the squeeze. -/
theorem thinSqueeze_apply (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    thinSqueeze a q k = ![q 0, thinLine a (q 1), thinLine a (q 2)] k := by
  fin_cases k <;> simp [thinSqueeze]

/-- The squeeze fixes the points of the tube of radius `a` about the first axis. -/
theorem thinSqueeze_of_abs_le {a : ℝ} (ha : 0 < a) {q : EuclideanSpace ℝ (Fin 3)}
    (h1 : |q 1| ≤ a) (h2 : |q 2| ≤ a) : thinSqueeze a q = q := by
  ext j
  rw [thinSqueeze_apply]
  fin_cases j <;> simp [thinLine_of_abs_le ha h1, thinLine_of_abs_le ha h2]

/-- The squeeze keeps the first coordinate. -/
theorem thinSqueeze_apply_zero (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    thinSqueeze a q 0 = q 0 := by
  simp [thinSqueeze]

/-- The squeeze takes its values in the tube of radius `2 a` about the first axis. -/
theorem abs_thinSqueeze_le {a : ℝ} (ha : 0 < a) (q : EuclideanSpace ℝ (Fin 3)) :
    |thinSqueeze a q 1| ≤ 2 * a ∧ |thinSqueeze a q 2| ≤ 2 * a := by
  constructor
  · simpa [thinSqueeze] using (abs_thinLine_lt ha (q 1)).le
  · simpa [thinSqueeze] using (abs_thinLine_lt ha (q 2)).le

/-- The squeeze is smooth. -/
theorem contDiff_thinSqueeze (a : ℝ) : ContDiff ℝ ∞ (thinSqueeze a) := by
  have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa [thinSqueeze] using h 0
  · simpa [thinSqueeze, Function.comp_def] using (contDiff_thinLine a).comp (h 1)
  · simpa [thinSqueeze, Function.comp_def] using (contDiff_thinLine a).comp (h 2)

/-- The derivative of the squeeze is diagonal. -/
theorem fderiv_thinSqueeze_apply (a : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    fderiv ℝ (thinSqueeze a) x v k =
      ![1, deriv (thinLine a) (x 1), deriv (thinLine a) (x 2)] k * v k := by
  have hd : DifferentiableAt ℝ (thinSqueeze a) x :=
    (contDiff_thinSqueeze a).differentiable (by simp) x
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
  have hp : ∀ j : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    fun j => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hσd : ∀ t, HasDerivAt (thinLine a) (deriv (thinLine a) t) t := fun t =>
    ((contDiff_thinLine a).differentiable (by simp) t).hasDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => thinSqueeze a y k)
      ((![1, deriv (thinLine a) (x 1), deriv (thinLine a) (x 2)] k : ℝ) •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
    fin_cases k
    · simpa [thinSqueeze] using hp 0
    · simpa [thinSqueeze, Function.comp_def] using (hσd (x 1)).comp_hasFDerivAt x (hp 1)
    · simpa [thinSqueeze, Function.comp_def] using (hσd (x 2)).comp_hasFDerivAt x (hp 2)
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h3
  simpa using h4

/-- The squeeze preserves the orientation of `ℝ³`. -/
theorem preservesAt_thinSqueeze {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (thinSqueeze a) x := by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ (thinSqueeze a) x (EuclideanSpace.single j (1 : ℝ))) =
      Matrix.diagonal ![1, deriv (thinLine a) (x 1), deriv (thinLine a) (x 2)] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [fderiv_thinSqueeze_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [Module.Basis.det_apply, hM, Matrix.det_diagonal]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, one_mul]
  exact mul_pos (deriv_thinLine_pos ha _) (deriv_thinLine_pos ha _)

/-- The squeeze commutes with the translations along the first axis by integers. -/
theorem thinSqueeze_add_zsmul (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (k : ℤ) :
    thinSqueeze a (q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) =
      thinSqueeze a q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
  ext j
  rw [add_zsmul_single_apply, thinSqueeze_apply, thinSqueeze_apply]
  fin_cases j <;> simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A smooth map `Ψ` of `ℝ³` with period the first basis vector which, on the
box of radius `r` about the first axis, preserves orientation and is injective modulo the
period, gives after the squeeze onto a tube of radius `2 a ≤ r` an orientation-preserving map
whose fibres are the classes modulo the period. -/
theorem isLatticeCover_comp_thinSqueeze {o : Manifold.Orientation I M}
    {Ψ : EuclideanSpace ℝ (Fin 3) → M} (hΨ : ContMDiff (𝓡 3) I ∞ Ψ)
    (hΨper : ∀ q, Ψ (q + EuclideanSpace.single 0 1) = Ψ q) {r : ℝ}
    (hbox : ∀ q : EuclideanSpace ℝ (Fin 3), |q 1| ≤ r → |q 2| ≤ r →
      (Manifold.Orientation.euclidean 3).PreservesAt o Ψ q)
    (hinj : ∀ q q' : EuclideanSpace ℝ (Fin 3), |q 1| ≤ r → |q 2| ≤ r → |q' 1| ≤ r → |q' 2| ≤ r →
      Ψ q = Ψ q' →
      ∃ k : ℤ, q' = q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    {a : ℝ} (ha : 0 < a) (har : 2 * a ≤ r) :
    IsLatticeCover I (Ψ ∘ thinSqueeze a)
        (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) ∧
      (Manifold.Orientation.euclidean 3).Preserves o (Ψ ∘ thinSqueeze a) := by
  have hσinj : Function.Injective (thinLine a) :=
    (strictMono_of_deriv_pos (deriv_thinLine_pos ha)).injective
  have hsq1 : ∀ q : EuclideanSpace ℝ (Fin 3), |thinSqueeze a q 1| ≤ r := fun q =>
    (abs_thinSqueeze_le ha q).1.trans har
  have hsq2 : ∀ q : EuclideanSpace ℝ (Fin 3), |thinSqueeze a q 2| ≤ r := fun q =>
    (abs_thinSqueeze_le ha q).2.trans har
  have hsm : ContMDiff (𝓡 3) I ∞ (Ψ ∘ thinSqueeze a) :=
    hΨ.comp (contDiff_thinSqueeze a).contMDiff
  have hpr : (Manifold.Orientation.euclidean 3).Preserves o (Ψ ∘ thinSqueeze a) := fun q =>
    Manifold.Orientation.PreservesAt.comp (hbox _ (hsq1 q) (hsq2 q)) (preservesAt_thinSqueeze ha q)
      (hΨ.mdifferentiableAt (by simp))
      ((contDiff_thinSqueeze a).differentiable (by simp) q).mdifferentiableAt
  refine ⟨⟨hsm, fun q => injective_mfderiv_of_preserves hpr q,
    fun q => isInteriorPoint_of_preserves hsm hpr BoundarylessManifold.isInteriorPoint,
    fun x y => ?_⟩, hpr⟩
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hxy
    obtain ⟨k, hk⟩ := hinj _ _ (hsq1 x) (hsq2 x) (hsq1 y) (hsq2 y) hxy
    refine ⟨-k, ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
    simp only [add_zsmul_single_apply, thinSqueeze_apply] at h0 h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, if_true, Fin.reduceEq, if_false, add_zero,
      one_ne_zero] at h0 h1 h2
    have h1' : y 1 = x 1 := hσinj h1
    have h2' : y 2 = x 2 := hσinj h2
    have e : x = y + (-k) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
      ext j
      rw [add_zsmul_single_apply]
      fin_cases j
      · simp [h0]
      · simp [h1']
      · simp [h2']
    rw [e]
    abel
  · rintro ⟨k, hk⟩
    have e : x = y + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
      rw [hk]
      abel
    rw [Function.comp_apply, Function.comp_apply, e, thinSqueeze_add_zsmul,
      apply_add_int_smul hΨper]

end Skein.KCF
