/-
The twisting curvature of a spin connection: half the curvature of the determinant line.
-/
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Manifold.HermitianLineConnection.Curvature
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.ChartFrame
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.TwoForm

/-!
# The twisting curvature of a spin connection

In an orthonormal chart the curvature of the spin connection of `A` is `¼ ∑ R γ γ + ½ F_A`.  So
the twisting term of the Weitzenböck formula is `i F/2` and its Clifford contraction acts on
positive spinors as `(i/2) ρ(F)`.

## Main results

* `OrthonormalChart.lineCurvature_eq`: the curvature of the line through the connection form.
* `OrthonormalChart.twist_eq`: the twisting curvature is the scalar `i F/2`.
* `OrthonormalChart.sum_cliff_twist_apply`: its contraction on a positive spinor.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxSynthPendingDepth 3

namespace Manifold.SpincStructureFour.OrthonormalChart

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (C : OrthonormalChart S)
  (A : DeterminantConnection S) {z : EuclideanSpace ℝ (Fin 4)}

/-- The value of the curvature of the determinant line on two members of the frame. -/
def lineCurvature (a b : Fin 4) (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  A.curvature (C.point z) ![C.tangent a z, C.tangent b z]

variable {C}

/-- The curvature of the line through the connection form along the frame. -/
theorem lineCurvature_eq (hz : z ∈ C.domain) (a b : Fin 4) :
    C.lineCurvature A a b z =
      fderiv ℝ (C.lineForm A b) z (C.frame a z) - fderiv ℝ (C.lineForm A a) z (C.frame b z) -
        ∑ c, (C.coeff a b c z - C.coeff b a c z) * C.lineForm A c z := by
  set θ := formInChartB (𝓡 4) C.center (A.form C.index) with hθ
  let e := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 4)) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  have hl : ∀ w v, e.symm (θ w) v = θ w ![v] := fun w v => by
    conv_rhs => rw [← e.apply_symm_apply (θ w)]
    rfl
  have hmem : z ∈ (extChartAt (𝓡 4) C.center).target := by
    simpa using mem_target hz
  have hpt : (extChartAt (𝓡 4) C.center).symm z = C.point z := by simp [point]
  have hx : C.point z ∈ S.baseSet C.index := point_mem_baseSet hz
  have hd : DifferentiableAt ℝ θ z := by
    have h := (A.contDiffOn_form C.index C.center).mono (s := _) (t := C.domain) fun w hw => by
      simp only [mem_inter_iff, extChartAt_coe_symm, extChartAt_target, mem_preimage,
        modelWithCornersSelf_coe_symm, modelWithCornersSelf_coe, range_id, inter_univ,
        preimage_id_eq, id_eq, Function.comp_apply]
      exact C.subset hw
    exact (h.contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hdc : DifferentiableWithinAt ℝ
      (formInChartB (𝓡 4) (C.point z) (A.form C.index)) (range (𝓡 4))
      (extChartAt (𝓡 4) (C.point z) (C.point z)) := by
    refine ((((A.contDiffOn_form C.index (C.point z)).contDiffAt ?_).differentiableAt
      (by simp))).differentiableWithinAt
    refine ((continuousOn_extChartAt_symm (C.point z)).isOpen_inter_preimage
      (isOpen_extChartAt_target _) (S.isOpen_baseSet _)).mem_nhds
      ⟨mem_extChartAt_target _, ?_⟩
    rw [mem_preimage, extChartAt_to_inv]
    exact hx
  have hder : ∀ p q, fderiv ℝ (C.lineForm A q) z (C.frame p z) =
      fderiv ℝ θ z (C.frame p z) ![C.frame q z] +
        θ z ![fderiv ℝ (C.frame q) z (C.frame p z)] := by
    intro p q
    have hev : C.lineForm A q = fun w => e.symm (θ w) (C.frame q w) :=
      funext fun w => (hl w _).symm
    have hq := ((C.contDiffOn_frame q).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt
      (by simp)
    have hθd : HasFDerivAt (fun w => e.symm (θ w))
        ((e.symm : (EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ]
          (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)).comp (fderiv ℝ θ z)) z :=
      e.symm.hasFDerivAt.comp z hd.hasFDerivAt
    rw [hev, fderiv_clm_apply hθd.differentiableAt hq, hθd.fderiv]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearEquiv.coe_coe, hl]
    rw [add_comm]
    congr 1
    conv_rhs => rw [← e.apply_symm_apply (fderiv ℝ θ z (C.frame p z))]
    rfl
  have hsum : ∑ c, (C.coeff a b c z - C.coeff b a c z) * C.lineForm A c z =
      θ z ![fderiv ℝ (C.frame b) z (C.frame a z)] -
        θ z ![fderiv ℝ (C.frame a) z (C.frame b z)] := by
    rw [← hl, ← hl, ← map_sub, torsion_free hz a b, map_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [map_smul, smul_eq_mul, hl]
      rfl
  have hF : C.lineCurvature A a b z =
      fderiv ℝ θ z (C.frame a z) ![C.frame b z] - fderiv ℝ θ z (C.frame b z) ![C.frame a z] := by
    have h1 : C.lineCurvature A a b z =
        formInChartB (𝓡 4) C.center (extDeriv (𝓡 4) (A.form C.index)) z
          ![C.frame a z, C.frame b z] := by
      show extDeriv (𝓡 4) (A.lineConnection.form (S.indexAt (C.point z))) (C.point z)
        ![C.tangent a z, C.tangent b z] = _
      rw [A.lineConnection.extDeriv_form_eq (S.indexAt (C.point z)) C.index
        (S.mem_baseSet_at _) hx]
      exact congrArg (extDeriv (𝓡 4) (A.form C.index) (C.point z))
        (funext fun t => by fin_cases t <;> rfl)
    rw [h1, formInChart_extDeriv_of_differentiableWithinAt C.center hmem (hpt.symm ▸ hdc),
      extDerivWithin_apply_pair, (𝓡 4).range_eq_univ, fderivWithin_univ]
  rw [hF, hder, hder, hsum]
  ring

/-- A diagonal pair of matrices as an operator, linearly in the entries. -/
private def diagOp : ((Fin 2 → Fin 2 → ℂ) × (Fin 2 → Fin 2 → ℂ)) →L[ℝ]
    (EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => SpincFour.matrixOp (fromBlocks (Matrix.of p.1) 0 0 (Matrix.of p.2))
      map_add' := fun p q => by
        rw [← map_add, fromBlocks_add]
        simp [← Matrix.of_add_of]
      map_smul' := fun c p => by
        rw [RingHom.id_apply, ← map_smul, fromBlocks_smul]
        simp [← Matrix.smul_of] }

/-- **The twisting curvature is half the curvature of the determinant line.** -/
theorem twist_eq (hz : z ∈ C.domain) (a b : Fin 4) :
    (C.diracFrame A).twist a b z =
      SpincFour.matrixOp ((Complex.I / 2 * (C.lineCurvature A a b z : ℂ)) • 1) := by
  let pair : Fin 4 → EuclideanSpace ℝ (Fin 4) → (Fin 2 → Fin 2 → ℂ) × (Fin 2 → Fin 2 → ℂ) :=
    fun c w => ((fun r s => (C.spinPair A c w).1 r s), (fun r s => (C.spinPair A c w).2 r s))
  let P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun c => C.cliffMatrix c z
  let X : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun c => (C.spinPair A c z).1
  let Y : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun c => (C.spinPair A c z).2
  have hpd : ∀ c, DifferentiableAt ℝ (pair c) z := fun c =>
    ((contDiffOn_spinPair A c).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  let d : Fin 4 → Fin 4 → (Fin 2 → Fin 2 → ℂ) × (Fin 2 → Fin 2 → ℂ) :=
    fun p q => fderiv ℝ (pair q) z (C.frame p z)
  have hdv : ∀ p q, (C.diracFrame A).dv p ((C.diracFrame A).conn q) z =
      SpincFour.matrixOp (fromBlocks (Matrix.of (d p q).1) 0 0 (Matrix.of (d p q).2)) :=
    fun p q => congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] _ => L (C.frame p z))
      ((diagOp.hasFDerivAt.comp z (hpd q).hasFDerivAt).fderiv)
  have htr : ∀ p q, (Matrix.of (d p q).1).trace =
      Complex.I * ((fderiv ℝ (C.lineForm A q) z (C.frame p z) : ℝ) : ℂ) := by
    intro p q
    let τ : ((Fin 2 → Fin 2 → ℂ) × (Fin 2 → Fin 2 → ℂ)) →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        ((Matrix.traceLinearMap (Fin 2) ℝ ℂ) ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap ∘ₗ
          LinearMap.fst ℝ _ _)
    let ι : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
    have hev : τ ∘ pair q =ᶠ[𝓝 z] ι ∘ C.lineForm A q :=
      eventually_of_mem (C.isOpen.mem_nhds hz) fun w hw => trace_spinPair A hw q
    have hl := ((contDiffOn_lineForm (C := C) A q).contDiffAt
      (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
    have h1 := (τ.hasFDerivAt.comp z (hpd q).hasFDerivAt).fderiv
    rw [hev.fderiv_eq, (ι.hasFDerivAt.comp z hl.hasFDerivAt).fderiv] at h1
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ => L (C.frame p z)) h1).symm
  let R : Fin 4 → Fin 4 → ℝ := fun c e => (C.diracFrame A).riemann a b c e z
  let T1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (d a b).1 - Matrix.of (d b a).1 + X a * X b -
    X b * X a - ∑ c, (C.coeff a b c z - C.coeff b a c z) • X c -
      (1 / 4 : ℝ) • ∑ c, ∑ e, R c e • -((P c)ᴴ * P e)
  let T2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (d a b).2 - Matrix.of (d b a).2 + Y a * Y b -
    Y b * Y a - ∑ c, (C.coeff a b c z - C.coeff b a c z) • Y c -
      (1 / 4 : ℝ) • ∑ c, ∑ e, R c e • -(P c * (P e)ᴴ)
  have hT : (C.diracFrame A).twist a b z = SpincFour.matrixOp (fromBlocks T1 0 0 T2) := by
    rw [Riemannian.Weitzenbock.DiracFrame.twist, Riemannian.Weitzenbock.DiracFrame.spinCurvature,
      hdv, hdv]
    simp only [diracFrame, ← map_mul, ← map_sub, ← map_add, ← map_smul, ← map_sum]
    refine congrArg SpincFour.matrixOp ?_
    ext r s
    rcases r with r | r <;> rcases s with s | s <;>
      simp [T1, T2, X, Y, P, R, diracFrame, cliffordBlock, fromBlocks_multiply, Matrix.sum_apply,
        Riemannian.Weitzenbock.DiracFrame.structFun]
  have hcomm : ∀ e, T2 * P e = P e * T1 := fun e => by
    have h := ((isDiracFrame A).twist_commute hz a b e).eq
    rw [hT] at h
    simp only [diracFrame, ← map_mul] at h
    have h2 := SpincFour.matrixOp_injective h
    simp only [cliffordBlock, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add] at h2
    exact (fromBlocks_inj.1 h2).2.2.1
  obtain ⟨c, hc1, hc2⟩ := (isUnitaryClifford hz).exists_eq_smul_one hcomm
  have hzero : (∑ c, ∑ e, R c e • -((P c)ᴴ * P e)).trace = 0 := by
    rw [Matrix.trace_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Matrix.trace_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hpq : p = q
    · have h0 := (isDiracFrame A).riemann_swap_right hz a b p p
      rw [← hpq, show R p p = 0 by simp only [R]; linarith, zero_smul, Matrix.trace_zero]
    · rw [Matrix.trace_smul, Matrix.trace_neg, (isUnitaryClifford hz).trace_eq_zero hpq,
        neg_zero, smul_zero]
  have htrace : T1.trace = Complex.I * (C.lineCurvature A a b z : ℂ) := by
    simp only [T1, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum,
      htr, Matrix.trace_mul_comm (X b) (X a), X, trace_spinPair A hz]
    simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_neg] at hzero ⊢
    rw [hzero, smul_zero, lineCurvature_eq A hz]
    simp only [Complex.real_smul]
    push_cast [Finset.mul_sum, mul_sub]
    rw [add_sub_assoc, sub_self, add_zero, sub_zero]
    exact congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun c _ => by ring)
  have hval : c = Complex.I / 2 * (C.lineCurvature A a b z : ℂ) := by
    rw [hc1, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htrace
    push_cast at htrace
    linear_combination (1 / 2 : ℂ) * htrace
  rw [hT, hc1, hc2, ← hval]
  refine congrArg SpincFour.matrixOp ?_
  rw [← fromBlocks_one, fromBlocks_smul]
  simp

/-- The tangent vectors of the frame as a basis. -/
def tangentBasis (hz : z ∈ C.domain) : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (C.point z)) :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := fun a => C.tangent a z)
    (Fintype.linearIndependent_iff.2 fun k hk b => by
      have h := congrArg (fun w => g.inner (C.point z) w (C.tangent b z)) hk
      simpa [map_sum, inner_tangent hz] using h)
    (by rw [Fintype.card_fin]; exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)

/-- The basis consists of the tangent vectors of the frame. -/
theorem tangentBasis_apply (hz : z ∈ C.domain) (a : Fin 4) :
    tangentBasis hz a = C.tangent a z := by
  rw [tangentBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The basis is orthonormal. -/
theorem inner_tangentBasis (hz : z ∈ C.domain) (a b : Fin 4) :
    g.inner (C.point z) (tangentBasis hz a) (tangentBasis hz b) = if a = b then 1 else 0 := by
  rw [tangentBasis_apply, tangentBasis_apply, inner_tangent hz]

/-- **The twisting term on a positive spinor** is `(i/2) ρ(F)`. -/
theorem sum_cliff_twist_apply (hz : z ∈ C.domain) (φ : Fin 2 → ℂ) :
    (1 / 2 : ℝ) • ∑ a, ∑ b, (C.diracFrame A).cliff a z ((C.diracFrame A).cliff b z
        ((C.diracFrame A).twist a b z (WithLp.toLp 2 (Sum.elim φ 0)))) =
      WithLp.toLp 2 (Sum.elim
        ((Complex.I / 2) • (S.cliffordTwoForm C.index (C.point z) (A.curvature (C.point z)) *ᵥ φ))
        0) := by
  rw [cliffordTwoForm_eq_sum _ (inner_tangentBasis hz)]
  simp only [twist_eq A hz, tangentBasis_apply]
  refine WithLp.ofLp_injective 2 (funext fun r => ?_)
  simp only [diracFrame, WithLp.ofLp_smul, WithLp.ofLp_sum, SpincFour.ofLp_matrixOp_apply,
    smul_mulVec, one_mulVec, mulVec_smul, cliffordBlock, fromBlocks_mulVec, zero_mulVec,
    neg_mulVec, mulVec_zero, add_zero, zero_add, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr, Finset.sum_apply, Pi.smul_apply]
  rcases r with r | r
  · simp only [Sum.elim_inl, Matrix.sum_mulVec, smul_mulVec, neg_mulVec, ← mulVec_mulVec,
      Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, lineCurvature, cliffMatrix,
      Finset.smul_sum, Complex.real_smul, smul_eq_mul]
    push_cast
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · simp

end Manifold.SpincStructureFour.OrthonormalChart
