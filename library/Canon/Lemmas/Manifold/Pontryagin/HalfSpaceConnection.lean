/-
A complex connection of the half space of dimension four with a curvature that is easy to compute.
-/
import Canon.Lemmas.Manifold.Pontryagin.ChartForm
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A connection of the half space

On the half space with the coordinates `x₀ ≥ 0`, `x₁`, `x₂`, `x₃` let `I`, `J`, `K` be the matrices
of the left multiplications by the quaternions `i`, `j`, `k`.  The connection

`d + I dx₀ + J dx₁ + x₂ K dx₃ + √-1 (x₂ dx₃ - x₁ dx₀) K`

has at the origin the curvature `(2 + √-1) K dx₀ dx₁ + (1 + √-1) K dx₂ dx₃`.

## Main results

* `Manifold.HalfSpace.connection`: the connection `d + A` for a field `A` of bilinear maps.
* `Manifold.HalfSpace.curvature_oneForm`: the curvature, with any number `κ` in place of `√-1`.
* `Manifold.HalfSpace.sum_trace`: the alternating sum of `Re tr (F F)`.
-/

open Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.HalfSpace

/-- The half space of dimension four. -/
abbrev Half : Type := ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))

theorem tangentCoordChange_half (x y z : Half) (v : BoundingModel) :
    tangentCoordChange boundingCorners x y z v = v :=
  tangentCoordChange_self (x := z) (mem_extChartAt_source z)

theorem mdifferentiableAt_half {s : (x : Half) → TangentSpace boundingCorners x} {x : Half}
    (h : MDifferentiableAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel))
      (fun y => Bundle.TotalSpace.mk' BoundingModel y (s y)) x) :
    MDifferentiableAt boundingCorners 𝓘(ℝ, BoundingModel) (fun y => (s y : BoundingModel)) x := by
  rw [mdifferentiableAt_section] at h
  exact h.congr_of_eventuallyEq (.of_forall fun y => (tangentCoordChange_half y x y (s y)).symm)

/-- The connection `d + A` of the half space. -/
def connection (A : Half → BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel) :
    CovariantDerivative boundingCorners BoundingModel
      (fun x : Half => TangentSpace boundingCorners x) where
  toFun s x :=
    show BoundingModel →L[ℝ] BoundingModel from
      (show BoundingModel →L[ℝ] BoundingModel from
        mvfderiv boundingCorners (fun y => (s y : BoundingModel)) x) + A x (s x)
  isCovariantDerivativeOnUniv := by
    refine IsCovariantDerivativeOn.mk (fun {s s' x} hs hs' _ => ?_) (fun {s g x} hs hg _ => ?_)
    · ext v : 1
      have h := mvfderiv_add (mdifferentiableAt_half hs) (mdifferentiableAt_half hs')
      have hq := map_add (A x) (s x) (s' x)
      exact (congrArg₂ (· + ·) (DFunLike.congr_fun h v) (DFunLike.congr_fun hq v)).trans
        (add_add_add_comm _ _ _ _)
    · ext v : 1
      have h := mvfderiv_smul hg (mdifferentiableAt_half hs)
      have hq := map_smul (A x) (g x) (s x)
      have haux (r : ℝ) (a b c : BoundingModel) : r • a + c + r • b = r • (a + b) + c := by
        module
      exact (congrArg₂ (· + ·) (DFunLike.congr_fun h v) (DFunLike.congr_fun hq v)).trans
        (haux _ _ _ _)

/-- The connection one-form of `d + A`. -/
theorem christoffelOneForm_connection
    (A : Half → BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel) (x : Half)
    (z w v : BoundingModel) :
    christoffelOneForm (connection A) x z w v = A (boundingCorners.symm z) v w := by
  refine congrFun (congrArg DFunLike.coe (boundingBasis.ext (f₂ :=
    { toFun := fun v => A (boundingCorners.symm z) v w
      map_add' := by simp
      map_smul' := by simp }) fun j => ?_)) v
  rw [christoffelOneForm, Basis.constr_basis]
  show tangentCoordChange boundingCorners _ x _
    (connection A (fun y => tangentCoordChange boundingCorners x y y _) _
      (tangentCoordChange boundingCorners x _ _ w)) = A (boundingCorners.symm z) (boundingBasis j) w
  simp only [tangentCoordChange_half]
  refine (tangentCoordChange_half _ _ _ _).trans ?_
  show mvfderiv boundingCorners (fun _ : Half => boundingBasis j)
    (boundingCorners.symm z) w + A (boundingCorners.symm z) (boundingBasis j) w = _
  rw [mvfderiv_const]
  exact zero_add _

/-- The matrices of the left multiplications by `i`, `j` and `k`. -/
def quat : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
  | 1 => !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0]
  | 2 => !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

/-- The left multiplications by `i`, `j` and `k`. -/
def quatEnd (k : Fin 3) : BoundingModel →ₗ[ℝ] BoundingModel :=
  Matrix.toLin boundingBasis boundingBasis (quat k)

theorem repr_quatEnd (k : Fin 3) (i j : Fin 4) :
    boundingBasis.repr (quatEnd k (boundingBasis j)) i = quat k i j := by
  rw [quatEnd, Matrix.toLin_self, map_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- The field `I dx₀ + J dx₁ + x₂ K dx₃`. -/
def realField (x : Half) : BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel :=
  LinearMap.toContinuousBilinearMap <|
    (LinearMap.lsmul ℝ BoundingModel ∘ₗ boundingBasis.coord 0).flip ∘ₗ quatEnd 0 +
    (LinearMap.lsmul ℝ BoundingModel ∘ₗ boundingBasis.coord 1).flip ∘ₗ quatEnd 1 +
    x.2 1 • ((LinearMap.lsmul ℝ BoundingModel ∘ₗ boundingBasis.coord 3).flip ∘ₗ quatEnd 2)

theorem realField_apply (x : Half) (v w : BoundingModel) :
    realField x v w = boundingBasis.coord 0 w • quatEnd 0 v +
      boundingBasis.coord 1 w • quatEnd 1 v + x.2 1 • boundingBasis.coord 3 w • quatEnd 2 v :=
  rfl

/-- The field `(x₂ dx₃ - x₁ dx₀) K`. -/
def imaginaryField (x : Half) : BoundingModel →ₗ[ℝ] BoundingModel →ₗ[ℝ] BoundingModel :=
  x.2 1 • ((boundingBasis.coord 3).smulRight (quatEnd 2)) -
    x.2 0 • ((boundingBasis.coord 0).smulRight (quatEnd 2))

theorem imaginaryField_apply (x : Half) (w v : BoundingModel) :
    imaginaryField x w v = x.2 1 • boundingBasis.coord 3 w • quatEnd 2 v -
      x.2 0 • boundingBasis.coord 0 w • quatEnd 2 v :=
  rfl

/-- The one-form `I dx₀ + J dx₁ + (x₂ dx₃ + κ (x₂ dx₃ - x₁ dx₀)) K`. -/
def oneForm (κ : ℂ) (z w : BoundingModel) : Matrix (Fin 4) (Fin 4) ℂ :=
  (boundingBasis.coord 0 w : ℂ) • (quat 0).map Complex.ofReal +
    (boundingBasis.coord 1 w : ℂ) • (quat 1).map Complex.ofReal +
    ((z.2 1 * boundingBasis.coord 3 w : ℝ) +
      κ * (z.2 1 * boundingBasis.coord 3 w - z.2 0 * boundingBasis.coord 0 w : ℝ)) •
        (quat 2).map Complex.ofReal

theorem oneForm_apply (κ : ℂ) (z w : BoundingModel) (i j : Fin 4) :
    oneForm κ z w i j =
      (boundingBasis.repr (realField (boundingCorners.symm z) (boundingBasis j) w) i : ℂ) +
      κ * boundingBasis.repr (imaginaryField (boundingCorners.symm z) w (boundingBasis j)) i := by
  have h : (boundingCorners.symm z).2 = z.2 := rfl
  simp only [realField_apply, imaginaryField_apply, map_add, map_sub, map_smul, Finsupp.add_apply,
    Finsupp.sub_apply, Finsupp.smul_apply, repr_quatEnd, h, oneForm, Matrix.add_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  push_cast
  ring

/-- The derivative of the entries of the one-form. -/
theorem fderivWithin_oneForm (κ : ℂ) {z : BoundingModel} (hz : z ∈ range boundingCorners)
    (a w : BoundingModel) (i j : Fin 4) :
    fderivWithin ℝ (fun z => oneForm κ z w i j) (range boundingCorners) z a =
      ((boundingBasis.coord 2 a * boundingBasis.coord 3 w : ℝ) +
        κ * (boundingBasis.coord 2 a * boundingBasis.coord 3 w -
          boundingBasis.coord 1 a * boundingBasis.coord 0 w : ℝ)) * quat 2 i j := by
  let F : BoundingModel →L[ℝ] ℂ :=
    (boundingBasis.coord 2).toContinuousLinearMap.smulRight
        ((1 + κ) * boundingBasis.coord 3 w * quat 2 i j) -
      (boundingBasis.coord 1).toContinuousLinearMap.smulRight
        (κ * boundingBasis.coord 0 w * quat 2 i j)
  have hF (z : BoundingModel) : oneForm κ z w i j =
      (boundingBasis.coord 0 w * quat 0 i j + boundingBasis.coord 1 w * quat 1 i j) + F z := by
    have h₁ : boundingBasis.coord 1 z = z.2 0 := rfl
    have h₂ : boundingBasis.coord 2 z = z.2 1 := rfl
    simp only [F, oneForm, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      sub_apply, ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      Complex.real_smul, h₁, h₂]
    push_cast
    ring
  rw [funext hF, ((F.hasFDerivAt).const_add _).hasFDerivWithinAt.fderivWithin
    (boundingCorners.uniqueDiffOn _ hz)]
  simp only [F, sub_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', Complex.real_smul]
  push_cast
  ring

theorem quat_relations : quat 0 * quat 1 - quat 1 * quat 0 = (2 : ℝ) • quat 2 ∧
    quat 2 * quat 2 = -1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [quat, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The curvature of the one-form where `x₁ = x₂ = 0`. -/
theorem curvature_oneForm (κ : ℂ) {z : BoundingModel} (hz : z ∈ range boundingCorners)
    (h₁ : z.2 0 = 0) (h₂ : z.2 1 = 0) (a b : BoundingModel) :
    Matrix.of (fun i j => fderivWithin ℝ (fun z => oneForm κ z b i j) (range boundingCorners) z a -
        fderivWithin ℝ (fun z => oneForm κ z a i j) (range boundingCorners) z b) +
      (oneForm κ z a * oneForm κ z b - oneForm κ z b * oneForm κ z a) =
    ((2 + κ) * (boundingBasis.coord 0 a * boundingBasis.coord 1 b -
        boundingBasis.coord 0 b * boundingBasis.coord 1 a : ℝ) +
      (1 + κ) * (boundingBasis.coord 2 a * boundingBasis.coord 3 b -
        boundingBasis.coord 2 b * boundingBasis.coord 3 a : ℝ)) • (quat 2).map Complex.ofReal := by
  have hA (w : BoundingModel) : oneForm κ z w =
      (boundingBasis.coord 0 w • quat 0 + boundingBasis.coord 1 w • quat 1).map Complex.ofReal := by
    ext i j
    simp [oneForm, h₁, h₂]
  have hm : oneForm κ z a * oneForm κ z b - oneForm κ z b * oneForm κ z a =
      (((boundingBasis.coord 0 a * boundingBasis.coord 1 b -
        boundingBasis.coord 0 b * boundingBasis.coord 1 a) * 2) • quat 2).map Complex.ofReal := by
    have h : (boundingBasis.coord 0 a • quat 0 + boundingBasis.coord 1 a • quat 1) *
          (boundingBasis.coord 0 b • quat 0 + boundingBasis.coord 1 b • quat 1) -
        (boundingBasis.coord 0 b • quat 0 + boundingBasis.coord 1 b • quat 1) *
          (boundingBasis.coord 0 a • quat 0 + boundingBasis.coord 1 a • quat 1) =
        ((boundingBasis.coord 0 a * boundingBasis.coord 1 b -
          boundingBasis.coord 0 b * boundingBasis.coord 1 a) * 2) • quat 2 := by
      rw [mul_smul, ← quat_relations.1]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
      module
    rw [hA, hA, ← h]
    ext i j
    simp [Matrix.mul_apply, Matrix.map_apply]
  ext i j
  rw [hm, Matrix.add_apply, Matrix.of_apply, fderivWithin_oneForm κ hz, fderivWithin_oneForm κ hz]
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The alternating sum of `tr (F F)` for a matrix of two-forms `F = (c dx₀ dx₁ + d dx₂ dx₃) K`. -/
theorem sum_trace (c d : ℂ) {F : BoundingModel → BoundingModel → Matrix (Fin 4) (Fin 4) ℂ}
    (hF : ∀ a b, F a b =
      (c * (boundingBasis.coord 0 a * boundingBasis.coord 1 b -
          boundingBasis.coord 0 b * boundingBasis.coord 1 a : ℝ) +
        d * (boundingBasis.coord 2 a * boundingBasis.coord 3 b -
          boundingBasis.coord 2 b * boundingBasis.coord 3 a : ℝ)) • (quat 2).map Complex.ofReal) :
    ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (F (boundingBasis (σ 0)) (boundingBasis (σ 1)) *
        F (boundingBasis (σ 2)) (boundingBasis (σ 3))).trace.re = -32 * (c * d).re := by
  let f : Fin 4 → Fin 4 → ℤ := fun i j =>
    (if i = 0 ∧ j = 1 then 1 else 0) - (if i = 1 ∧ j = 0 then 1 else 0)
  let g : Fin 4 → Fin 4 → ℤ := fun i j =>
    (if i = 2 ∧ j = 3 then 1 else 0) - (if i = 3 ∧ j = 2 then 1 else 0)
  have hK : ((quat 2).map Complex.ofReal * (quat 2).map Complex.ofReal).trace = -4 := by
    have h : (quat 2).map Complex.ofReal * (quat 2).map Complex.ofReal =
        (quat 2 * quat 2).map Complex.ofReal := by
      ext i j
      simp [Matrix.mul_apply]
    rw [h, quat_relations.2]
    simp [Matrix.trace]
  have hR (i j : Fin 4) : F (boundingBasis i) (boundingBasis j) =
      (c * (f i j : ℝ) + d * (g i j : ℝ)) • (quat 2).map Complex.ofReal := by
    rw [hF]
    congr 2
    all_goals fin_cases i <;> fin_cases j <;> simp [f, g]
  have hcc : (∑ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℤ) * (f (σ 0) (σ 1) * f (σ 2) (σ 3))) = 0 := by
    decide +kernel
  have hdd : (∑ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℤ) * (g (σ 0) (σ 1) * g (σ 2) (σ 3))) = 0 := by
    decide +kernel
  have hcd : (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) *
      (f (σ 0) (σ 1) * g (σ 2) (σ 3) + g (σ 0) (σ 1) * f (σ 2) (σ 3))) = 8 := by
    decide +kernel
  have h (σ : Equiv.Perm (Fin 4)) : (((Equiv.Perm.sign σ : ℤ) : ℝ) : ℂ) *
      (F (boundingBasis (σ 0)) (boundingBasis (σ 1)) *
        F (boundingBasis (σ 2)) (boundingBasis (σ 3))).trace =
      -4 * (c * c * ((Equiv.Perm.sign σ : ℤ) * (f (σ 0) (σ 1) * f (σ 2) (σ 3)) : ℤ) +
        c * d * ((Equiv.Perm.sign σ : ℤ) *
          (f (σ 0) (σ 1) * g (σ 2) (σ 3) + g (σ 0) (σ 1) * f (σ 2) (σ 3)) : ℤ) +
        d * d * ((Equiv.Perm.sign σ : ℤ) * (g (σ 0) (σ 1) * g (σ 2) (σ 3)) : ℤ)) := by
    rw [hR, hR, smul_mul_smul_comm, Matrix.trace_smul, hK, smul_eq_mul]
    push_cast
    ring
  simp_rw [← Complex.re_ofReal_mul, h]
  rw [← Complex.re_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum,
    ← Int.cast_sum, hcc, hcd, hdd]
  simp
  ring

end Manifold.HalfSpace
