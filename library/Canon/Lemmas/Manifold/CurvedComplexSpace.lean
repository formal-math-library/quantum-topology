/-
A curved Kähler metric of `ℂⁿ`.
-/
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# A curved Kähler metric of `ℂⁿ`

The metric `∑ exp |z_j|² |dz_j|²` of `ℂⁿ` is Kähler: the form `∑ exp |z_j|² dx_j ∧ dy_j` is
symplectic, and the connection that adds `conj z_j dz_j` to the derivative of the coordinate `j` is
torsion-free and keeps the metric and the multiplication by `√-1`.  Its curvature has constant
coordinates.

## Main definitions

* `Manifold.CurvedComplexSpace.symplectic`: the symplectic form.
* `Manifold.CurvedComplexSpace.cov`, `Manifold.CurvedComplexSpace.curvature`: the connection and its
  curvature.
-/

open VectorField Complex
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate

noncomputable section

namespace Manifold.CurvedComplexSpace

attribute [local instance] Complex.finrank_real_complex_fact

/-- The complex space `ℂⁿ`. -/
abbrev V (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

variable {n : ℕ}

/-- The coordinate `j`. -/
def coord (j : Fin n) : V n →L[ℝ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ

theorem coord_apply (j : Fin n) (v : V n) : coord j v = v j := rfl

/-- The coordinatewise product of two vectors. -/
def prod : V n →L[ℝ] V n →L[ℝ] V n :=
  (LinearMap.mk₂ ℝ (fun v w : V n => WithLp.toLp 2 fun j => v j * w j)
    (fun _ _ _ => by ext j; simp [add_mul]) (fun _ _ _ => by ext j; simp [mul_assoc])
    (fun _ _ _ => by ext j; simp [mul_add])
    (fun _ _ _ => by ext j; simp [mul_left_comm])).toContinuousBilinearMap

@[simp]
theorem prod_apply (v w : V n) (j : Fin n) : prod v w j = v j * w j := rfl

/-- The coordinatewise conjugate of a vector. -/
def conjugate : V n →L[ℝ] V n :=
  LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 fun j => conj (v j)
      map_add' _ _ := by ext j; simp
      map_smul' _ _ := by ext j; simp }

@[simp]
theorem conjugate_apply (v : V n) (j : Fin n) : conjugate v j = conj (v j) := rfl

/-- Multiplication by `√-1`. -/
def rotation : V n →L[ℝ] V n :=
  (Complex.I • ContinuousLinearMap.id ℂ (V n)).restrictScalars ℝ

@[simp]
theorem rotation_apply (v : V n) (j : Fin n) : rotation v j = Complex.I * v j := rfl

/-- The area form on a pair of vectors of the plane. -/
def areaPair : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (innerSL ℝ (E := ℂ)).comp (Complex.I • ContinuousLinearMap.id ℝ ℂ)

theorem areaPair_apply (v w : ℂ) : areaPair v w = v.re * w.im - v.im * w.re := by
  change ⟪Complex.I * v, w⟫_ℝ = _
  rw [Complex.inner]
  simp only [map_mul, conj_I, mul_re, mul_im, conj_re, conj_im, neg_re, neg_im, I_re, I_im]
  ring

/-- The area form of the plane as an alternating map. -/
def area : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  Complex.orientation.volumeForm.mkContinuous 1 fun m => by
    simpa only [Real.norm_eq_abs, one_mul] using Complex.orientation.abs_volumeForm_apply_le m

theorem area_apply (f : Fin 2 → ℂ) :
    area f = (f 0).re * (f 1).im - (f 0).im * (f 1).re := by
  have h : f = ![f 0, f 1] := by
    ext i
    fin_cases i <;> rfl
  rw [h]
  change Complex.orientation.volumeForm ![f 0, f 1] = _
  rw [← Complex.orientation.areaForm_to_volumeForm, Complex.areaForm]
  simp only [mul_im, conj_re, conj_im, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The form `∑ exp |z_j|² dx_j ∧ dy_j` on a pair of vectors. -/
def pairing (z : V n) : V n →L[ℝ] V n →L[ℝ] ℝ :=
  ∑ j, Real.exp (‖z j‖ ^ 2) • areaPair.bilinearComp (coord j) (coord j)

theorem pairing_apply (z v w : V n) :
    pairing z v w = ∑ j, Real.exp (‖z j‖ ^ 2) * ((v j).re * (w j).im - (v j).im * (w j).re) := by
  simp [pairing, areaPair_apply, coord_apply]

theorem pairing_rotation (z v w : V n) :
    pairing z v (rotation w) = ∑ j, Real.exp (‖z j‖ ^ 2) * ⟪v j, w j⟫_ℝ := by
  rw [pairing_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.inner, mul_comm]

theorem pairing_rotation_pos (z : V n) {v : V n} (hv : v ≠ 0) : 0 < pairing z v (rotation v) := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (PiLp.ext h)
  simp only [pairing_rotation, real_inner_self_eq_norm_sq]
  exact Finset.sum_pos' (fun i _ => by positivity) ⟨j, Finset.mem_univ j, by positivity⟩

/-- The form on the tangent spaces. -/
def form (z : V n) : TangentSpace 𝓘(ℝ, V n) z →L[ℝ] TangentSpace 𝓘(ℝ, V n) z →L[ℝ] ℝ :=
  pairing z

/-- The form as a field of alternating maps. -/
def alternating (z : V n) : V n [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ j, Real.exp (‖z j‖ ^ 2) • area.compContinuousLinearMap (coord j)

theorem alternating_apply (z : V n) (f : Fin 2 → V n) : alternating z f =
    ∑ j, Real.exp (‖z j‖ ^ 2) * ((f 0 j).re * (f 1 j).im - (f 0 j).im * (f 1 j).re) := by
  simp [alternating, ContinuousAlternatingMap.sum_apply, area_apply, coord_apply]

theorem alternating_pair (z v w : V n) : alternating z ![v, w] = pairing z v w := by
  rw [alternating_apply, pairing_apply]
  rfl

theorem contDiff_exp_normSq (j : Fin n) : ContDiff ℝ ∞ fun z : V n => Real.exp (‖z j‖ ^ 2) :=
  Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).comp (coord j).contDiff)

theorem hasFDerivAt_exp_normSq (j : Fin n) (z : V n) :
    HasFDerivAt (fun z : V n => Real.exp (‖z j‖ ^ 2))
      (Real.exp (‖z j‖ ^ 2) • 2 • (innerSL ℝ (z j)).comp (coord j)) z :=
  (coord j).hasFDerivAt.norm_sq.exp

theorem contDiff_alternating : ContDiff ℝ ∞ (alternating : V n → V n [⋀^Fin 2]→L[ℝ] ℝ) :=
  ContDiff.sum fun j _ => (contDiff_exp_normSq j).smul contDiff_const

theorem extDeriv_alternating (z : V n) : extDeriv alternating z = 0 := by
  have h : ∀ (w : Fin 2 → V n) (u : V n), fderiv ℝ (fun y => alternating y w) z u =
      ∑ j, Real.exp (‖z j‖ ^ 2) * (2 * ((z j).re * (u j).re + (z j).im * (u j).im)) *
        ((w 0 j).re * (w 1 j).im - (w 0 j).im * (w 1 j).re) := by
    intro w u
    have h1 : HasFDerivAt (fun y : V n => alternating y w)
        (∑ j, ((w 0 j).re * (w 1 j).im - (w 0 j).im * (w 1 j).re) •
          Real.exp (‖z j‖ ^ 2) • 2 • (innerSL ℝ (z j)).comp (coord j)) z := by
      simp only [alternating_apply]
      exact HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_exp_normSq j z).mul_const _
    rw [h1.fderiv, _root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.inner, coord_apply]
    ring
  ext v
  rw [extDeriv_apply (contDiff_alternating.differentiable (by simp) z), Fin.sum_univ_three, h, h, h]
  simp only [Fin.removeNth, Finset.smul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [Fin.succAbove]
  ring

theorem localTwoForm_alternating (x : V n) :
    Manifold.localTwoForm 𝓘(ℝ, V n) (V n) alternating x = alternating := by
  funext y
  have hm : mfderiv 𝓘(ℝ, V n) 𝓘(ℝ, V n) (extChartAt 𝓘(ℝ, V n) x).symm y =
      ContinuousLinearMap.id ℝ (V n) := by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
    exact mfderiv_id
  simp only [Manifold.localTwoForm, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ, hm]
  rfl

/-- The form `∑ exp |z_j|² dx_j ∧ dy_j` as a symplectic form. -/
def symplectic (n : ℕ) : SymplecticForm 𝓘(ℝ, V n) (V n) where
  toFun := alternating
  contDiffWithinAt x := by
    rw [localTwoForm_alternating]
    exact contDiff_alternating.contDiffWithinAt
  closed x := by
    rw [localTwoForm_alternating, modelWithCornersSelf_coe, Set.range_id, extDerivWithin_univ]
    exact extDeriv_alternating _
  nondegenerate x (v : V n) hv := by
    by_contra h
    exact (pairing_rotation_pos x h).ne' ((alternating_pair x v (rotation v)).symm.trans
      (hv (rotation v)))

theorem lieBracketWithin_univ_apply (X Y : V n → V n) (x : V n) :
    lieBracketWithin ℝ X Y .univ x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  simp only [lieBracketWithin_univ, lieBracket_eq]

theorem mlieBracket_apply (X Y : Π z : V n, TangentSpace 𝓘(ℝ, V n) z) (x : V n) :
    mlieBracket 𝓘(ℝ, V n) X Y x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  simp only [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  exact lieBracketWithin_univ_apply X Y x

theorem fderiv_rotation_comp {Y : V n → V n} {x : V n} (hY : DifferentiableAt ℝ Y x) (v : V n) :
    fderiv ℝ (fun y => rotation (Y y)) x v = rotation (fderiv ℝ Y x v) := by
  rw [show (fun y => rotation (Y y)) = rotation ∘ Y from rfl,
    (rotation.hasFDerivAt.comp x hY.hasFDerivAt).fderiv]
  rfl

theorem rotation_rotation (v : V n) : rotation (rotation v) = -v := by
  ext j
  simp [← mul_assoc]

theorem nijenhuis_rotation {X Y : V n → V n} {x : V n} (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) :
    fderiv ℝ (fun y => rotation (Y y)) x (rotation (X x)) -
        fderiv ℝ (fun y => rotation (X y)) x (rotation (Y x)) -
      rotation (fderiv ℝ Y x (rotation (X x)) - fderiv ℝ (fun y => rotation (X y)) x (Y x)) -
      rotation (fderiv ℝ (fun y => rotation (Y y)) x (X x) - fderiv ℝ X x (rotation (Y x))) -
      (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) = 0 := by
  simp only [fderiv_rotation_comp hX, fderiv_rotation_comp hY, map_sub, rotation_rotation]
  abel

theorem pairing_rotation_rotation (z v w : V n) :
    pairing z (rotation v) (rotation w) = pairing z v w := by
  rw [pairing_apply, pairing_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [rotation_apply, mul_re, mul_im, I_re, I_im]
  ring

theorem differentiableAt_of_mdifferentiableAt {σ : Π z : V n, TangentSpace 𝓘(ℝ, V n) z} {x : V n}
    (h : MDifferentiableAt 𝓘(ℝ, V n) 𝓘(ℝ, V n).tangent
      (fun z => (⟨z, σ z⟩ : TangentBundle 𝓘(ℝ, V n) (V n))) x) : DifferentiableAt ℝ σ x := by
  have h' : MDifferentiableAt 𝓘(ℝ, V n) 𝓘(ℝ, V n) (fun z => σ z) x :=
    ((contMDiff_snd_tangentBundle_modelSpace (V n) 𝓘(ℝ, V n) (n := 1)).mdifferentiableAt
      (by norm_num)).comp x h
  exact mdifferentiableAt_iff_differentiableAt.mp h'

/-- The derivative of a vector field plus `conj z_j dz_j` in the coordinate `j`. -/
def covFun (σ : V n → V n) (z : V n) : V n →L[ℝ] V n :=
  fderiv ℝ σ z + (prod (conjugate z)).comp (prod (σ z))

theorem covFun_apply (σ : V n → V n) (z v : V n) :
    covFun σ z v = fderiv ℝ σ z v + prod (conjugate z) (prod (σ z) v) := rfl

theorem covFun_add {σ σ' : V n → V n} {x : V n} (hσ : DifferentiableAt ℝ σ x)
    (hσ' : DifferentiableAt ℝ σ' x) : covFun (σ + σ') x = covFun σ x + covFun σ' x := by
  ext v : 1
  rw [add_apply, covFun_apply, covFun_apply, covFun_apply, fderiv_add hσ hσ', Pi.add_apply]
  simp only [add_apply, map_add]
  abel

theorem covFun_rotation {Y : V n → V n} {x : V n} (hY : DifferentiableAt ℝ Y x) (v : V n) :
    covFun (fun y => rotation (Y y)) x v = rotation (covFun Y x v) := by
  rw [covFun_apply, covFun_apply, fderiv_rotation_comp hY]
  ext j
  simp
  ring

theorem covFun_sub_covFun (X Y : V n → V n) (x : V n) :
    covFun Y x (X x) - covFun X x (Y x) = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  rw [covFun_apply, covFun_apply]
  ext j
  simp
  ring

theorem mvfderiv_eq_fderiv (g : V n → ℝ) (x : V n) :
    (mvfderiv 𝓘(ℝ, V n) g x : V n →L[ℝ] ℝ) = fderiv ℝ g x := by
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  rfl

theorem covFun_smul {σ : V n → V n} {g : V n → ℝ} {x : V n} (hσ : DifferentiableAt ℝ σ x)
    (hg : DifferentiableAt ℝ g x) :
    let dg : V n →L[ℝ] ℝ := mvfderiv 𝓘(ℝ, V n) g x
    covFun (g • σ) x = g x • covFun σ x + dg.smulRight (σ x) := by
  intro dg
  ext v : 1
  rw [show dg = fderiv ℝ g x from mvfderiv_eq_fderiv g x, add_apply, covFun_apply,
    smul_apply, covFun_apply, fderiv_smul hg hσ]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.smul_apply', map_smul,
    smul_add]
  abel

/-- The derivative plus `conj z_j dz_j` in the coordinate `j`, as a connection of the tangent
bundle. -/
def cov (n : ℕ) : CovariantDerivative 𝓘(ℝ, V n) (V n) (TangentSpace 𝓘(ℝ, V n) : V n → Type _) where
  toFun := covFun
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ => covFun_add (differentiableAt_of_mdifferentiableAt hσ)
        (differentiableAt_of_mdifferentiableAt hσ')
      leibniz := fun hσ hg _ => covFun_smul (differentiableAt_of_mdifferentiableAt hσ)
        (mdifferentiableAt_iff_differentiableAt.mp hg) }

theorem torsion_cov (n : ℕ) : (cov n).torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y x _ _
  rw [mlieBracket_apply]
  exact covFun_sub_covFun X Y x

theorem fderiv_metric {Y Z : V n → V n} {x : V n} (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableAt ℝ Z x) (v : V n) :
    fderiv ℝ (fun y => pairing y (Y y) (rotation (Z y))) x v =
      pairing x (covFun Y x v) (rotation (Z x)) + pairing x (Y x) (rotation (covFun Z x v)) := by
  simp only [pairing_rotation]
  have h : HasFDerivAt (fun y => ∑ j, Real.exp (‖y j‖ ^ 2) * ⟪Y y j, Z y j⟫_ℝ) _ x :=
    HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_exp_normSq j x).mul
      (((coord j).hasFDerivAt.comp x hY.hasFDerivAt).inner ℝ
        ((coord j).hasFDerivAt.comp x hZ.hasFDerivAt))
  rw [h.fderiv, _root_.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.inner, coord_apply, covFun_apply]
  ring

theorem fderiv_covFun_apply {Y Z : V n → V n} (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (x v : V n) :
    fderiv ℝ (fun y => covFun Z y (Y y)) x v =
      fderiv ℝ (fderiv ℝ Z) x v (Y x) + fderiv ℝ Z x (fderiv ℝ Y x v) +
      (prod (conjugate v) (prod (Z x) (Y x)) + prod (conjugate x) (prod (fderiv ℝ Z x v) (Y x)) +
        prod (conjugate x) (prod (Z x) (fderiv ℝ Y x v))) := by
  have hZ' : DifferentiableAt ℝ (fderiv ℝ Z) x :=
    (contDiff_infty_iff_fderiv.mp hZ).2.differentiable (by simp) x
  have hY1 := (hY.differentiable (by simp) x).hasFDerivAt
  have hZ1 := (hZ.differentiable (by simp) x).hasFDerivAt
  have h := (hZ'.hasFDerivAt.clm_apply hY1).add
    (prod.hasFDerivAt_of_bilinear conjugate.hasFDerivAt (prod.hasFDerivAt_of_bilinear hZ1 hY1))
  rw [show (fun y => covFun Z y (Y y)) = (fun y => fderiv ℝ Z y (Y y)) +
    fun y => prod (conjugate y) (prod (Z y) (Y y)) from rfl, h.fderiv]
  simp
  abel

theorem contDiff_covFun {X Y : V n → V n} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ fun y => covFun Y y (X y) :=
  ((contDiff_infty_iff_fderiv.mp hY).2.clm_apply hX).add
    ((prod.contDiff.comp conjugate.contDiff).clm_apply ((prod.contDiff.comp hY).clm_apply hX))

/-- The curvature of the connection. -/
def curvature (n : ℕ) : V n →L[ℝ] V n →L[ℝ] V n →L[ℝ] V n :=
  let B := prod.comp conjugate
  (ContinuousLinearMap.compL ℝ (V n) (V n) (V n →L[ℝ] V n) prod).comp (B - B.flip)

theorem curvature_apply (u v : V n) :
    curvature n u v = prod (prod (conjugate u) v - prod (conjugate v) u) := rfl

theorem curvature_eq {X Y Z : V n → V n} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z) (x : V n) :
    curvature n (X x) (Y x) (Z x) = covFun (fun y => covFun Z y (Y y)) x (X x) -
      covFun (fun y => covFun Z y (X y)) x (Y x) -
      covFun Z x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) := by
  have hs := (hZ.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) (X x) (Y x)
  rw [curvature_apply, covFun_apply, covFun_apply, covFun_apply, fderiv_covFun_apply hY hZ,
    fderiv_covFun_apply hX hZ, map_sub, hs]
  ext j
  simp [covFun_apply]
  ring

theorem trace_prod (c : V n) :
    LinearMap.trace ℝ (V n) (prod c : V n →L[ℝ] V n) = 2 * ∑ j, (c j).re := by
  let ι (j : Fin n) : ℂ →ₗ[ℝ] V n :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℂ)).symm.toLinearMap ∘ₗ LinearMap.single ℝ (fun _ => ℂ) j
  have h : ((prod c : V n →L[ℝ] V n) : V n →ₗ[ℝ] V n) =
      ∑ j, ι j ∘ₗ (Algebra.lmul ℝ ℂ (c j)) ∘ₗ (coord j).toLinearMap := by
    ext v j
    simp [ι, coord_apply, Pi.single_apply]
  have h' (j : Fin n) : (Algebra.lmul ℝ ℂ (c j) ∘ₗ (coord j).toLinearMap) ∘ₗ ι j =
      Algebra.lmul ℝ ℂ (c j) := by
    ext z
    simp [ι, coord_apply]
  rw [h, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.trace_comp_comm', h', ← Algebra.trace_apply, Algebra.trace_complex_apply]

theorem trace_rotation_curvature (v w : V n) :
    LinearMap.trace ℝ (V n) (rotation.comp (curvature n v w) : V n →L[ℝ] V n) =
      -4 * ∑ j, ((v j).re * (w j).im - (v j).im * (w j).re) := by
  rw [show rotation.comp (curvature n v w) =
    prod (rotation (prod (conjugate v) w - prod (conjugate w) v)) from by
      ext u j
      simp [curvature_apply, mul_assoc], trace_prod, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp
  ring

end Manifold.CurvedComplexSpace

end
