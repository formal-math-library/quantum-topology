/-
The index densities of the spinors and of the spinors twisted by their dual, and their combination.
-/
import Canon.Lemmas.Clifford.DimensionFour.TwistSupertrace
import Canon.Lemmas.Manifold.SpincFour.ChernDensity
import Canon.Lemmas.Manifold.SpincFour.DiracBundleChart
import Canon.Lemmas.Manifold.SpincFour.TwistedSpinors
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.ConstantGauge
import Canon.Lemmas.Riemannian.Weitzenbock.GaugeCurvature

/-!
# The combination of the two densities

In a positive orthonormal chart the twisting curvature of the spinor bundle is `i θ / 2` and that
of the spinors twisted by their dual is minus the transpose of the Riemannian curvature on
spinors.  Eight times the first index density plus the second is the density of `c₁(L)²`.

## Main results

* `OrthonormalChart.twist_twistedSpinorBundle`: the twisting curvature of `S ⊗ S*`.
* `OrthonormalChart.eight_mul_frameDensity_add`: the combination of the densities.
-/

open Matrix Module Set Filter CliffordFour
open scoped Manifold ContDiff Topology Kronecker Bundle

noncomputable section

set_option synthInstance.maxHeartbeats 80000

namespace CliffordFour

open Manifold.SpincFour

variable {c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}

/-- The supertrace of the volume element times a scalar, on the spinors as a real space. -/
theorem IsSpinFrame.opSupertrace_volume_smul (hc : IsSpinFrame c) (z : ℂ) :
    opSupertrace (matrixOp grading)
      (volume (fun a => matrixOp (spinGamma c a)) * matrixOp (z • (1 : Matrix Spinor Spinor ℂ)))
      = -4 * z.re := by
  have hv : volume (fun a => matrixOp (spinGamma c a)) = matrixOp (volume (spinGamma c)) := by
    simp only [volume, map_mul]
  rw [hv, opSupertrace_apply, ← map_mul, ← map_mul, trace_matrixOp, hc.volume_eq,
    Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_neg, grading_mul_grading,
    Matrix.trace_smul, Matrix.trace_neg, Matrix.trace_one]
  simp [Spinor]
  ring

/-- The Clifford sum of a skew tensor is the curvature it gives on spinors. -/
theorem IsSpinFrame.quarter_sum_eq (hc : IsSpinFrame c) {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ i j a b, R i j b a = -R i j a b) (i j : Fin 4) :
    (1 / 4 : ℝ) • ∑ a, ∑ b, R i j a b • (spinGamma c a * spinGamma c b) =
      spinCurvature (spinGamma c) R i j := by
  rw [spinCurvature, hc.isCliffordFamily.twoForm_eq_sum fun a b => by rw [hR, map_neg],
    smul_smul]
  simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  norm_num

/-- The matrix of a real operator that comes from a complex matrix. -/
def opMatrix {κ : Type*} [Fintype κ] [DecidableEq κ] :
    (EuclideanSpace ℂ κ →L[ℝ] EuclideanSpace ℂ κ) →ₗ[ℝ] Matrix κ κ ℂ where
  toFun T := Matrix.of fun r q => WithLp.ofLp (T (EuclideanSpace.single q 1)) r
  map_add' T U := by ext; simp
  map_smul' t T := by ext; simp

/-- The matrix of the operator of a matrix is the matrix. -/
theorem opMatrix_matrixOp {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℂ) :
    opMatrix (matrixOp X) = X := by
  ext r q
  simp [opMatrix, ofLp_matrixOp_apply, Matrix.mulVec_single]

/-- An operator of spinors acting on spinors tensored with their dual, as a derivation. -/
def dualPairOp : (EuclideanSpace ℂ Spinor →L[ℝ] EuclideanSpace ℂ Spinor) →L[ℝ]
    (EuclideanSpace ℂ (Spinor × Spinor) →L[ℝ] EuclideanSpace ℂ (Spinor × Spinor)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => matrixOp (opMatrix T ⊗ₖ (1 : Matrix Spinor Spinor ℂ)
        + (1 : Matrix Spinor Spinor ℂ) ⊗ₖ (-(opMatrix T)ᵀ))
      map_add' := fun T U => by
        rw [← map_add, map_add opMatrix, add_kronecker, transpose_add, neg_add, kronecker_add]
        abel_nf
      map_smul' := fun t T => by
        rw [RingHom.id_apply, ← map_smul, map_smul opMatrix, smul_kronecker, transpose_smul,
          ← smul_neg, kronecker_smul, smul_add] }

/-- The derivation of the operator of a matrix. -/
theorem dualPairOp_matrixOp (X : Matrix Spinor Spinor ℂ) :
    dualPairOp (matrixOp X) =
      matrixOp (X ⊗ₖ (1 : Matrix Spinor Spinor ℂ) + (1 : Matrix Spinor Spinor ℂ) ⊗ₖ (-Xᵀ)) := by
  simp [dualPairOp, opMatrix_matrixOp]

/-- The derivation respects commutators. -/
theorem dualPairOp_commutator (X Y : Matrix Spinor Spinor ℂ) :
    dualPairOp (matrixOp X) * dualPairOp (matrixOp Y) -
        dualPairOp (matrixOp Y) * dualPairOp (matrixOp X) =
      dualPairOp (matrixOp X * matrixOp Y - matrixOp Y * matrixOp X) := by
  rw [← map_mul matrixOp X Y, ← map_mul matrixOp Y X, ← map_sub matrixOp (X * Y) (Y * X),
    dualPairOp_matrixOp, dualPairOp_matrixOp, dualPairOp_matrixOp, ← map_mul, ← map_mul, ← map_sub]
  refine congrArg matrixOp ?_
  simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    neg_mul_neg, transpose_sub, transpose_mul, neg_sub]
  ext ⟨r, r'⟩ ⟨q, q'⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, kronecker_apply]
  ring

end CliffordFour

namespace Manifold.SpincStructureFour.OrthonormalChart

open Manifold.SpincFour Riemannian.Weitzenbock

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (C : OrthonormalChart S)
  (A : DeterminantConnection S) {z : EuclideanSpace ℝ (Fin 4)}

/-- The data of the spinor bundle are those of the spinors in the chart. -/
theorem bundleFrame_spinorBundle : C.bundleFrame A.spinorBundle = C.diracFrame A := rfl

/-- Clifford multiplication of the twisted spinors is that of the first factor. -/
theorem cliff_twistedSpinorBundle (a : Fin 4) (w : EuclideanSpace ℝ (Fin 4)) :
    (C.bundleFrame A.twistedSpinorBundle).cliff a w =
      twistOp Spinor (fun b => C.cliffMatrix b w) a := rfl

/-- The connection of the twisted spinors is the derivation of that of the spinors. -/
theorem conn_twistedSpinorBundle (hz : z ∈ C.domain) (a : Fin 4) :
    (C.bundleFrame A.twistedSpinorBundle).conn a z = dualPairOp ((C.diracFrame A).conn a z) := by
  rw [← bundleFrame_spinorBundle C A]
  simp only [bundleFrame, DeterminantConnection.twistedSpinorBundle, dualPairOp_matrixOp]
  refine congrArg matrixOp (Eq.trans (b := _ ⊗ₖ (1 : Matrix Spinor Spinor ℂ) +
    (1 : Matrix Spinor Spinor ℂ) ⊗ₖ
      (A.spinorBundle.form C.index (C.point z) (C.tangent a z))ᴴᵀ) rfl ?_)
  rw [A.spinorBundle.conjTranspose_form C.index (C.point z) (point_mem_baseSet hz), transpose_neg]

variable (hz : z ∈ C.domain) (hc : IsSpinFrame fun a => C.cliffMatrix a z)
include hz hc

/-- The index density of the spinors. -/
theorem frameDensity_spinorBundle :
    frameDensity (matrixOp grading) (fun a => (C.bundleFrame A.spinorBundle).cliff a z)
        (C.bundleFrame A.spinorBundle) z =
      (16 * Real.pi ^ 2)⁻¹ *
        (2⁻¹ * CliffordFour.wedge (fun a b => C.lineCurvature A a b z) (fun a b => C.lineCurvature A a b z)
          - 12⁻¹ * curvatureWedge fun a b d e => (C.diracFrame A).riemann a b d e z) := by
  set θ := fun a b => C.lineCurvature A a b z
  rw [bundleFrame_spinorBundle, frameDensity,
    show (fun a => (C.diracFrame A).cliff a z) =
      fun a => matrixOp (spinGamma (fun b => C.cliffMatrix b z) a) from rfl]
  simp only [twist_eq A hz]
  have hw : CliffordFour.wedge (fun a b => matrixOp ((Complex.I / 2 * (θ a b : ℂ)) • (1 : Matrix Spinor Spinor ℂ)))
      (fun a b => matrixOp ((Complex.I / 2 * (θ a b : ℂ)) • (1 : Matrix Spinor Spinor ℂ))) =
      matrixOp (((-(CliffordFour.wedge θ θ / 4) : ℝ) : ℂ) • (1 : Matrix Spinor Spinor ℂ)) := by
    simp only [CliffordFour.wedge, ← map_mul, ← map_sub, ← map_add, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      ← sub_smul, ← add_smul]
    refine congrArg (fun t : ℂ => matrixOp (t • (1 : Matrix Spinor Spinor ℂ))) ?_
    push_cast
    linear_combination ((θ 0 1 * θ 2 3 - θ 0 2 * θ 1 3 + θ 0 3 * θ 1 2 + θ 1 2 * θ 0 3
      - θ 1 3 * θ 0 2 + θ 2 3 * θ 0 1 : ℂ) / 4) * Complex.I_sq
  have h1 : volume (fun a => matrixOp (spinGamma (fun b => C.cliffMatrix b z) a)) =
      volume (fun a => matrixOp (spinGamma (fun b => C.cliffMatrix b z) a)) *
        matrixOp ((1 : ℂ) • (1 : Matrix Spinor Spinor ℂ)) := by
    rw [one_smul, map_one, mul_one]
  rw [hw, hc.opSupertrace_volume_smul, h1, hc.opSupertrace_volume_smul, Complex.ofReal_re,
    Complex.one_re]
  ring

/-- **The twisting curvature of the spinors twisted by their dual.** -/
theorem twist_twistedSpinorBundle (a b : Fin 4) :
    (C.bundleFrame A.twistedSpinorBundle).twist a b z =
      matrixOp ((1 : Matrix Spinor Spinor ℂ) ⊗ₖ (-(CliffordFour.spinCurvature
        (spinGamma fun d => C.cliffMatrix d z)
        (fun i j d e => (C.diracFrame A).riemann i j d e z) a b)ᵀ)) := by
  set F := C.diracFrame A
  set F' := C.bundleFrame A.twistedSpinorBundle
  set P : Fin 4 → Matrix Spinor Spinor ℂ := spinGamma fun d => C.cliffMatrix d z
  set R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j d e => F.riemann i j d e z
  set K : Matrix Spinor Spinor ℂ :=
    (Complex.I / 2 * (C.lineCurvature A a b z : ℂ)) • 1 + CliffordFour.spinCurvature P R a b
  set X : Fin 4 → Matrix Spinor Spinor ℂ := fun d =>
    A.spinorBundle.form C.index (C.point z) (C.tangent d z)
  have hconn : ∀ d, ∀ w ∈ C.domain, F'.conn d w = dualPairOp (F.conn d w) :=
    fun d _ hw => conn_twistedSpinorBundle C A hw d
  have hd : ∀ p q, F'.dv p (F'.conn q) z = dualPairOp (F.dv p (F.conn q) z) := fun p q => by
    have hev : F'.conn q =ᶠ[𝓝 z] dualPairOp ∘ F.conn q :=
      eventually_of_mem (C.isOpen.mem_nhds hz) fun w hw => hconn q w hw
    show fderiv ℝ (F'.conn q) z (C.frame p z) = dualPairOp (fderiv ℝ (F.conn q) z (C.frame p z))
    rw [hev.fderiv_eq, (dualPairOp.hasFDerivAt.comp z (((isDiracFrame A).differentiableAt
      one_ne_zero ((isDiracFrame A).contDiffOn_conn q) hz).hasFDerivAt)).fderiv]
    rfl
  have hsum : ∀ (T : Fin 4 → EuclideanSpace ℂ Spinor →L[ℝ] EuclideanSpace ℂ Spinor),
      dualPairOp (∑ d, F.structFun a b d z • T d) =
        ∑ d, F.structFun a b d z • dualPairOp (T d) := fun T => by
    rw [map_sum]
    simp only [map_smul]
  have hK : F.spinCurvature a b z = matrixOp K := by
    have h := twist_eq A hz a b
    rw [DiracFrame.twist, sub_eq_iff_eq_add] at h
    rw [h, map_add, ← (hc.quarter_sum_eq (R := R)
      (fun i j d e => (isDiracFrame A).riemann_swap_right hz i j e d) a b)]
    simp only [map_smul, map_sum, map_mul]
    rfl
  have hK' : F'.spinCurvature a b z = dualPairOp (F.spinCurvature a b z) := by
    have hm : ∀ d, F.conn d z = matrixOp (X d) := fun d => rfl
    simp only [DiracFrame.spinCurvature, hd, hconn _ z hz]
    rw [add_sub_assoc (F.dv a (F.conn b) z - F.dv b (F.conn a) z), map_sub, hsum, map_add,
      map_sub, hm a, hm b, ← dualPairOp_commutator, ← add_sub_assoc]
    rfl
  have hR : ∀ i j d e, F'.riemann i j d e z = R i j d e := fun _ _ _ _ => rfl
  have hP : ∀ d, F'.cliff d z = matrixOp (P d ⊗ₖ (1 : Matrix Spinor Spinor ℂ)) := fun _ => rfl
  rw [DiracFrame.twist, hK', hK, dualPairOp_matrixOp]
  simp only [hR, hP, ← map_mul, ← mul_kronecker_mul, Matrix.one_mul, ← map_smul, ← map_sum,
    ← map_sub]
  refine congrArg matrixOp ?_
  have hq := hc.quarter_sum_eq (R := R)
    (fun i j d e => (isDiracFrame A).riemann_swap_right hz i j e d) a b
  ext ⟨r, r'⟩ ⟨q, q'⟩
  have hq' : _ = CliffordFour.spinCurvature P R a b r q := congrFun (congrFun hq r) q
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    kronecker_apply, Matrix.neg_apply, transpose_apply, Complex.real_smul, K,
    Matrix.one_apply, smul_eq_mul] at hq' ⊢
  push_cast at hq' ⊢
  by_cases h1 : r = q <;> by_cases h2 : r' = q'
  · subst h1 h2
    simp only [if_true, mul_one, one_mul]
    linear_combination -hq'
  · subst h1
    simp [h2, Ne.symm h2]
  · subst h2
    simp only [h1, if_false, if_true, mul_zero, zero_mul, mul_one]
    linear_combination -hq'
  · simp [h1, h2, Ne.symm h2]

/-- The index density of the spinors twisted by their dual. -/
theorem frameDensity_twistedSpinorBundle :
    frameDensity (twistGrading Spinor)
        (fun a => (C.bundleFrame A.twistedSpinorBundle).cliff a z)
        (C.bundleFrame A.twistedSpinorBundle) z =
      (16 * Real.pi ^ 2)⁻¹ *
        (2 / 3 * curvatureWedge fun a b d e => (C.diracFrame A).riemann a b d e z) := by
  set R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b d e => (C.diracFrame A).riemann a b d e z
  set c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun d => C.cliffMatrix d z
  have hv : volume (fun a => (C.bundleFrame A.twistedSpinorBundle).cliff a z) =
      matrixOp (volume (twistGamma Spinor c)) := by
    simp only [cliff_twistedSpinorBundle, volume, twistOp, map_mul]
    rfl
  have hR' : ∀ i j a b, R j i a b = -R i j a b := fun i j a b =>
    IsDiracFrame.riemann_swap_left j i a b z
  have hp : ∀ i j a b, R i j a b = R a b i j := fun i j a b =>
    (isDiracFrame A).riemann_pair hz i j a b
  have hw : CliffordFour.wedge (fun a b => matrixOp ((1 : Matrix Spinor Spinor ℂ) ⊗ₖ
        (-(CliffordFour.spinCurvature (spinGamma c) R a b)ᵀ)))
      (fun a b => matrixOp ((1 : Matrix Spinor Spinor ℂ) ⊗ₖ
        (-(CliffordFour.spinCurvature (spinGamma c) R a b)ᵀ))) =
      matrixOp ((1 : Matrix Spinor Spinor ℂ) ⊗ₖ CliffordFour.wedge
        (fun a b => -(CliffordFour.spinCurvature (spinGamma c) R a b)ᵀ)
        (fun a b => -(CliffordFour.spinCurvature (spinGamma c) R a b)ᵀ)) := by
    rw [← wedge_one_kronecker]
    simp only [CliffordFour.wedge, map_add, map_sub, map_mul]
  have htw : (fun a b => (C.bundleFrame A.twistedSpinorBundle).twist a b z) =
      fun a b => matrixOp ((1 : Matrix Spinor Spinor ℂ) ⊗ₖ
        (-(CliffordFour.spinCurvature (spinGamma c) R a b)ᵀ)) :=
    funext fun a => funext fun b => twist_twistedSpinorBundle C A hz hc a b
  rw [frameDensity, htw, hv, hw, ← map_mul, opSupertrace_matrixOp, opSupertrace_matrixOp,
    hc.supertrace_volume_mul, hc.supertrace_volume, hc.trace_wedge_dual hR' hp,
    show (fun a b d e => (C.bundleFrame A.twistedSpinorBundle).riemann a b d e z) = R from rfl]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

omit hc

/-- The Clifford matrices of a positive orthonormal frame are a spin frame. -/
theorem isSpinFrame_cliffMatrix {B : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (C.point z))}
    (hB : ∀ a, B a = C.tangent a z)
    (hBo : (B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation =
      o.toFun (C.point z)) : IsSpinFrame fun a => C.cliffMatrix a z := by
  have h := S.clifford_orientation C.index (C.point z) (point_mem_baseSet hz) B
    (fun k l => by rw [hB, hB, inner_tangent hz]) hBo
  simp only [hB] at h
  exact (show IsCliffordFrameFour fun a => C.cliffMatrix a z from
    ⟨isUnitaryClifford hz, h⟩).isSpinFrame

/-- **Eight times the density of the spinors plus that of the spinors twisted by their dual is the
density of the square of the first Chern class.** -/
theorem eight_mul_frameDensity_add {B : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (C.point z))}
    (hB : ∀ a, B a = C.tangent a z)
    (hBo : (B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation =
      o.toFun (C.point z)) :
    8 * frameDensity (matrixOp grading) (fun a => (C.bundleFrame A.spinorBundle).cliff a z)
          (C.bundleFrame A.spinorBundle) z
      + frameDensity (twistGrading Spinor)
          (fun a => (C.bundleFrame A.twistedSpinorBundle).cliff a z)
          (C.bundleFrame A.twistedSpinorBundle) z
      = A.chernDensity (C.point z) := by
  have hc := isSpinFrame_cliffMatrix C hz hB hBo
  rw [frameDensity_spinorBundle C A hz hc, frameDensity_twistedSpinorBundle C A hz hc,
    C.chernDensity_point A hz hB hBo]
  field_simp
  ring

end Manifold.SpincStructureFour.OrthonormalChart
