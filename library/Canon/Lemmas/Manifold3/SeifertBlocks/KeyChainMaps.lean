/-
Coordinates on the 3-sphere for the key chain link with three components.
-/
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SphereIsometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Coordinates for the key chain link

The map `(φ, z) ↦ (z/4, √(1 - |z|²/16) exp (iφ))` of `ℝ × ℂ`, for `|z| < 4`, into the 3-sphere
preserves orientation and is injective up to periods.  So does the same map followed by the
exchange of the two complex coordinates.  The squashing maps `w ↦ k w / √(1 + m |w|²)` shrink the
planes of the solid tori into discs.

## Main definitions and results

* `Manifold3.KeyChain.sphereCoord`, `Manifold3.KeyChain.coSphereCoord`: the coordinates.
* `Manifold3.KeyChain.preservesAt_sphereCoord`, `Manifold3.KeyChain.preservesAt_coSphereCoord`.
* `Manifold3.KeyChain.squash`: the squashing maps.
-/

open Set Metric Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KeyChain

/-- The coordinates, as a map into `ℝ⁴`. -/
def coordFun (y : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[y.2.re / 4, y.2.im / 4, √(1 - (y.2.re ^ 2 + y.2.im ^ 2) / 16) * Real.cos y.1,
    √(1 - (y.2.re ^ 2 + y.2.im ^ 2) / 16) * Real.sin y.1]

open Classical in
/-- A point of `ℝ⁴` seen in the sphere, where it lies there. -/
def toSphere (x : EuclideanSpace ℝ (Fin 4)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if h : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 then ⟨x, h⟩
  else ⟨EuclideanSpace.single 0 1, by simp⟩

/-- A point of the sphere seen in the sphere. -/
theorem coe_toSphere {x : EuclideanSpace ℝ (Fin 4)}
    (h : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (toSphere x : EuclideanSpace ℝ (Fin 4)) = x := by
  rw [toSphere, dif_pos h]

/-- The coordinates `(φ, z) ↦ (z/4, √(1 - |z|²/16) exp (iφ))`, for `|z| < 4`. -/
def sphereCoord (y : ℝ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  toSphere (coordFun y)

/-- The coordinates followed by the exchange of the two complex coordinates. -/
def coSphereCoord (y : ℝ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  toSphere (Manifold.swapPairs (coordFun y))

/-- The points of the sphere are described by `|z| < 4`. -/
theorem radicand_pos {z : ℂ} (hz : ‖z‖ < 4) : 0 < 1 - (z.re ^ 2 + z.im ^ 2) / 16 := by
  have h : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [h]
  nlinarith [norm_nonneg z]

/-- The coordinates take their values in the sphere. -/
theorem coordFun_mem {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) :
    coordFun y ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  simp only [coordFun, Matrix.cons_val]
  rw [mul_pow, mul_pow, Real.sq_sqrt (radicand_pos hy).le]
  linear_combination (1 - (y.2.re ^ 2 + y.2.im ^ 2) / 16) * Real.cos_sq_add_sin_sq y.1

/-- The exchanged coordinates take their values in the sphere. -/
theorem swap_coordFun_mem {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) :
    Manifold.swapPairs (coordFun y) ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  exact mem_sphere_zero_iff_norm.1 (coordFun_mem hy)

/-- The coordinates in `ℝ⁴`. -/
theorem coe_sphereCoord {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) :
    (sphereCoord y : EuclideanSpace ℝ (Fin 4)) = coordFun y :=
  coe_toSphere (coordFun_mem hy)

/-- The exchanged coordinates in `ℝ⁴`. -/
theorem coe_coSphereCoord {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) :
    (coSphereCoord y : EuclideanSpace ℝ (Fin 4)) = Manifold.swapPairs (coordFun y) :=
  coe_toSphere (swap_coordFun_mem hy)

/-- The coordinates are smooth where they describe points of the sphere. -/
theorem contDiffAt_coordFun {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) : ContDiffAt ℝ ∞ coordFun y := by
  have hre : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => y.2.re) y :=
    (Complex.reCLM.contDiff.comp contDiff_snd).contDiffAt
  have him : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => y.2.im) y :=
    (Complex.imCLM.contDiff.comp contDiff_snd).contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => √(1 - (y.2.re ^ 2 + y.2.im ^ 2) / 16)) y :=
    (contDiffAt_const.sub (((hre.pow 2).add (him.pow 2)).div_const 16)).sqrt (radicand_pos hy).ne'
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact hre.div_const 4
  · exact him.div_const 4
  · exact hr.mul (Real.contDiff_cos.contDiffAt.comp y contDiffAt_fst)
  · exact hr.mul (Real.contDiff_sin.contDiffAt.comp y contDiffAt_fst)

/-- A map into the sphere that is smooth into `ℝ⁴` is smooth. -/
theorem contMDiffAt_toSphere {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)}
    (hm : ∀ y : ℝ × ℂ, ‖y.2‖ < 4 → F y ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hF : ∀ y : ℝ × ℂ, ‖y.2‖ < 4 → ContDiffAt ℝ ∞ F y) {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun x => toSphere (F x)) y := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let U : TopologicalSpace.Opens (ℝ × ℂ) :=
    ⟨{x | ‖x.2‖ < 4}, isOpen_lt (continuous_norm.comp continuous_snd) continuous_const⟩
  have h : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun x : U => F x :=
    fun x => contMDiffAt_subtype_iff.2 (hF x x.2).contMDiffAt
  have he : (fun x : U => toSphere (F x)) = Set.codRestrict _ _ fun x : U => hm x x.2 :=
    funext fun x => Subtype.ext (coe_toSphere (hm x x.2))
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨y, hy⟩)).1 ?_
  rw [he]
  exact (h.codRestrict_sphere _).contMDiffAt

/-- The coordinates are smooth. -/
theorem contMDiffAt_sphereCoord {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ sphereCoord y :=
  contMDiffAt_toSphere (fun _ => coordFun_mem) (fun _ => contDiffAt_coordFun) hy

/-- The exchanged coordinates are smooth. -/
theorem contMDiffAt_coSphereCoord {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ coSphereCoord y :=
  contMDiffAt_toSphere (fun _ => swap_coordFun_mem)
    (fun _ h => Manifold.swapPairs.contDiff.contDiffAt.comp _ (contDiffAt_coordFun h)) hy

/-- The derivative of the coordinates. -/
theorem fderiv_coordFun {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) (v : ℝ × ℂ) :
    fderiv ℝ coordFun y v =
      !₂[v.2.re / 4, v.2.im / 4,
        -(y.2.re * v.2.re + y.2.im * v.2.im) / (16 * √(1 - (y.2.re ^ 2 + y.2.im ^ 2) / 16)) *
          Real.cos y.1 - √(1 - (y.2.re ^ 2 + y.2.im ^ 2) / 16) * (Real.sin y.1 * v.1),
        -(y.2.re * v.2.re + y.2.im * v.2.im) / (16 * √(1 - (y.2.re ^ 2 + y.2.im ^ 2) / 16)) *
          Real.sin y.1 + √(1 - (y.2.re ^ 2 + y.2.im ^ 2) / 16) * (Real.cos y.1 * v.1)] := by
  have hre : HasFDerivAt (fun y : ℝ × ℂ => y.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) y :=
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  have him : HasFDerivAt (fun y : ℝ × ℂ => y.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) y :=
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  have hr := ((((hre.pow 2).add (him.pow 2)).mul_const (16 : ℝ)⁻¹).const_sub 1).sqrt
      (radicand_pos hy).ne'
  have hc := (hasFDerivAt_fst (p := y) (𝕜 := ℝ) (E := ℝ) (F := ℂ)).cos
  have hs := (hasFDerivAt_fst (p := y) (𝕜 := ℝ) (E := ℝ) (F := ℂ)).sin
  have hd := (contDiffAt_coordFun hy).differentiableAt (by simp)
  have hp : ∀ i : Fin 4, fderiv ℝ coordFun y v i = fderiv ℝ (fun x => coordFun x i) y v :=
    fun i => by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
    exact (congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ => L v) h).symm
  ext i
  rw [hp]
  fin_cases i
  · show fderiv ℝ (fun x : ℝ × ℂ => x.2.re * (4 : ℝ)⁻¹) y v = _
    rw [(hre.mul_const (4 : ℝ)⁻¹).fderiv]
    simp; ring
  · show fderiv ℝ (fun x : ℝ × ℂ => x.2.im * (4 : ℝ)⁻¹) y v = _
    rw [(him.mul_const (4 : ℝ)⁻¹).fderiv]
    simp; ring
  · show fderiv ℝ (fun x : ℝ × ℂ =>
      √(1 - (x.2.re ^ 2 + x.2.im ^ 2) / 16) * Real.cos x.1) y v = _
    rw [(show HasFDerivAt (fun x : ℝ × ℂ =>
      √(1 - (x.2.re ^ 2 + x.2.im ^ 2) / 16) * Real.cos x.1) _ y from hr.fun_mul hc).fderiv]
    simp; ring_nf
  · show fderiv ℝ (fun x : ℝ × ℂ =>
      √(1 - (x.2.re ^ 2 + x.2.im ^ 2) / 16) * Real.sin x.1) y v = _
    rw [(show HasFDerivAt (fun x : ℝ × ℂ =>
      √(1 - (x.2.re ^ 2 + x.2.im ^ 2) / 16) * Real.sin x.1) _ y from hr.fun_mul hs).fderiv]
    simp; ring_nf

/-- The coordinates preserve orientation. -/
theorem preservesAt_sphereCoord {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.sphereOrientation 3) sphereCoord y := by
  rw [Manifold.preservesAt_stdOrientationRealComplex_sphereOrientation_iff
    ((contMDiffAt_sphereCoord hy).mdifferentiableAt (by simp))]
  have he : (fun x => (sphereCoord x : EuclideanSpace ℝ (Fin 4))) =ᶠ[nhds y] coordFun := by
    filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hy]
      with x hx using coe_sphereCoord hx
  rw [coe_sphereCoord hy, he.fderiv_eq, fderiv_coordFun hy, fderiv_coordFun hy, fderiv_coordFun hy]
  have h := radicand_pos hy
  have hsq := Real.sq_sqrt h.le
  have hr := Real.sqrt_pos.2 h
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Fin.sum_univ_four, coordFun, Matrix.submatrix_apply,
    Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
    Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Fin.reduceLT, ↓reduceIte, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two,
    Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num
  have hcs := Real.cos_sq_add_sin_sq y.1
  set r := √(1 - (y.2.re ^ 2 + y.2.im ^ 2) / 16) with hrdef
  field_simp
  nlinarith

/-- The exchanged coordinates preserve orientation. -/
theorem preservesAt_coSphereCoord {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.sphereOrientation 3) coSphereCoord y := by
  have h0 := (Manifold.preservesAt_stdOrientationRealComplex_sphereOrientation_iff
    ((contMDiffAt_sphereCoord hy).mdifferentiableAt (by simp))).1 (preservesAt_sphereCoord hy)
  rw [Manifold.preservesAt_stdOrientationRealComplex_sphereOrientation_iff
    ((contMDiffAt_coSphereCoord hy).mdifferentiableAt (by simp))]
  have hn := (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hy
  have he : (fun x => (coSphereCoord x : EuclideanSpace ℝ (Fin 4))) =ᶠ[nhds y]
      Manifold.swapPairs ∘ coordFun := by
    filter_upwards [hn] with x hx using coe_coSphereCoord hx
  have he' : (fun x => (sphereCoord x : EuclideanSpace ℝ (Fin 4))) =ᶠ[nhds y] coordFun := by
    filter_upwards [hn] with x hx using coe_sphereCoord hx
  have hd : fderiv ℝ (Manifold.swapPairs ∘ coordFun) y =
      (Manifold.swapPairs.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp (fderiv ℝ coordFun y) :=
    Manifold.swapPairs.toContinuousLinearEquiv.comp_fderiv
  rw [coe_sphereCoord hy, he'.fderiv_eq] at h0
  rw [coe_coSphereCoord hy, he.fderiv_eq, hd]
  convert h0 using 1
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_four, Fin.succAbove, Manifold.swapPairs_apply]
  ring

/-- The squashing map `w ↦ k w / √(1 + m |w|²)`. -/
def squash (k m : ℝ) (w : ℂ) : ℂ := (k / √(1 + m * (w.re ^ 2 + w.im ^ 2))) • w

/-- The squashing map is smooth. -/
theorem contDiff_squash {k m : ℝ} (hm : 0 ≤ m) : ContDiff ℝ ∞ (squash k m) :=
  (contDiff_const.div ((contDiff_const.add (contDiff_const.mul
    ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)))).sqrt
      fun w => (by positivity : (1 + m * (w.re ^ 2 + w.im ^ 2)) ≠ 0))
    fun w => (by positivity : √(1 + m * (w.re ^ 2 + w.im ^ 2)) ≠ 0)).smul contDiff_id

/-- The squashing map keeps `0`. -/
theorem squash_zero (k m : ℝ) : squash k m 0 = 0 := smul_zero _

/-- The squashing map in polar coordinates. -/
theorem squash_exp (k m u θ : ℝ) :
    squash k m (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      ((k * Real.exp u / √(1 + m * Real.exp u ^ 2) : ℝ) : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I) := by
  have h : (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)).re ^ 2 +
      (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)).im ^ 2 = Real.exp u ^ 2 := by
    rw [Complex.exp_re, Complex.exp_im]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, mul_one, zero_add]
    linear_combination Real.exp u ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [squash, h, Complex.exp_add, ← Complex.ofReal_exp, Complex.real_smul]
  push_cast
  ring

/-- The squashing map lands in the disc of radius `|k|/√m`. -/
theorem norm_squash_sq_lt {k m : ℝ} (hk : k ≠ 0) (hm : 0 < m) (w : ℂ) :
    m * ‖squash k m w‖ ^ 2 < k ^ 2 := by
  rw [squash, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, Real.sq_sqrt (by positivity),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, div_mul_eq_mul_div, mul_div_assoc',
    div_lt_iff₀ (by positivity)]
  nlinarith [sq_pos_of_ne_zero hk]

/-- The squashing map is injective. -/
theorem squash_injective {k m : ℝ} (hk : k ≠ 0) (hm : 0 ≤ m) : Injective (squash k m) := by
  intro w w' h
  have hD : 0 < 1 + m * (w.re ^ 2 + w.im ^ 2) := by positivity
  have hD' : 0 < 1 + m * (w'.re ^ 2 + w'.im ^ 2) := by positivity
  have hn := congrArg Complex.normSq h
  simp only [squash, Complex.real_smul, map_mul, Complex.normSq_ofReal] at hn
  simp only [Complex.normSq_apply, div_mul_div_comm, Real.mul_self_sqrt hD.le,
    Real.mul_self_sqrt hD'.le] at hn
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hD.ne' hD'.ne'] at hn
  have he : w.re ^ 2 + w.im ^ 2 = w'.re ^ 2 + w'.im ^ 2 := by
    refine mul_left_cancel₀ (mul_ne_zero hk hk) ?_
    linear_combination hn
  rw [squash, squash, he] at h
  exact smul_right_injective ℂ (by positivity) h

/-- A squashing map, with the real coordinate and a translation, preserves orientation. -/
theorem preservesAt_squash {k m : ℝ} (hk : 0 < k) (hm : 0 ≤ m) (c : ℂ) (y : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (fun x => (x.1, c + squash k m x.2)) y := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have hre : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM y.2 := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM y.2 := Complex.imCLM.hasFDerivAt
  have hD : 0 < 1 + m * (y.2.re ^ 2 + y.2.im ^ 2) := by positivity
  have hsq := ((((hre.pow 2).add (him.pow 2)).const_mul m).const_add 1).sqrt hD.ne'
  have hinv := (hasDerivAt_inv (Real.sqrt_pos.2 hD).ne').comp_hasFDerivAt y.2 hsq
  have hs := (hinv.const_mul k).fun_smul (hasFDerivAt_id y.2)
  have hF := (hasFDerivAt_fst (p := y) (𝕜 := ℝ) (E := ℝ) (F := ℂ)).prodMk
    ((hs.comp y hasFDerivAt_snd).const_add c)
  rw [show (fun x : ℝ × ℂ => (x.1, c + squash k m x.2)) =
    fun x => (x.1, c + (fun w : ℂ => (k * (√(1 + m * (w.re ^ 2 + w.im ^ 2)))⁻¹) • id w) x.2) from
      rfl] at *
  refine (congrArg ContinuousLinearMap.det hF.fderiv).symm ▸ ?_
  change 0 < LinearMap.det (_ : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ))
  rw [det_eq_det_matrix, Matrix.det_fin_three]
  simp [realComplexBasis_repr_zero, realComplexBasis_repr_one, realComplexBasis_repr_two,
    realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two, sq]
  set r := √(1 + m * (y.2.re ^ 2 + y.2.im ^ 2)) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hD
  have hr2 : r ^ 2 = 1 + m * (y.2.re ^ 2 + y.2.im ^ 2) := Real.sq_sqrt hD.le
  field_simp
  nlinarith

end Manifold3.KeyChain
