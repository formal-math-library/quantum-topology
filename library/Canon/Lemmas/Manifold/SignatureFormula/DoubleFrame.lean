/-
Dirac frame data acting on two copies of the spinors.
-/
import Canon.Lemmas.Analysis.DiracSystem.SystemSum
import Canon.Lemmas.Riemannian.Weitzenbock.CentreFamily

/-!
# Doubled Dirac frame data

An operator on a space acts on both factors of the sum of two copies.  Dirac frame data acting in
this way satisfy the same conditions, and their index density is twice the density of the data.

## Main definitions

* `Supplements.RealIndex.double`: an operator on two copies.
* `Supplements.RealIndex.doubleFrame`: the data on two copies.

## Main results

* `Supplements.RealIndex.isDiracFrame_doubleFrame`.
* `Supplements.RealIndex.frameDensity_doubleFrame`.
-/

open Finset Set CliffordFour Riemannian.Weitzenbock
open scoped Topology RealInnerProductSpace

noncomputable section

namespace Supplements.RealIndex

section Operator

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- An operator acting on both copies of its space. -/
def double : (W →L[ℝ] W) →ₐ[ℝ] (WithLp 2 (W × W) →L[ℝ] WithLp 2 (W × W)) :=
  AlgHom.ofLinearMap
    { toFun := fun A => DiracSystem.blockDiagonal A A
      map_add' := fun A B => ContinuousLinearMap.ext fun p => by simp [← WithLp.toLp_add]
      map_smul' := fun r A => ContinuousLinearMap.ext fun p => by simp [← WithLp.toLp_smul] }
    (ContinuousLinearMap.ext fun p => DiracSystem.blockDiagonal_apply 1 1 p)
    fun A B => ContinuousLinearMap.ext fun p => by simp

/-- The value of a doubled operator. -/
@[simp]
theorem double_apply (A : W →L[ℝ] W) (p : WithLp 2 (W × W)) :
    double A p = WithLp.toLp 2 (A p.fst, A p.snd) :=
  DiracSystem.blockDiagonal_apply A A p

/-- Doubling is continuous. -/
theorem contDiff_double {n : WithTop ℕ∞} :
    ContDiff ℝ n (double : (W →L[ℝ] W) → WithLp 2 (W × W) →L[ℝ] WithLp 2 (W × W)) :=
  contDiffOn_univ.1 (DiracSystem.contDiffOn_blockDiagonal contDiffOn_id contDiffOn_id)

/-- The derivative of a doubled family of operators. -/
theorem fderiv_double {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → W →L[ℝ] W}
    {y : E} (hA : DifferentiableAt ℝ A y) (v : E) :
    fderiv ℝ (fun z => double (A z)) y v = double (fderiv ℝ A y v) := by
  let L : (W →L[ℝ] W) →L[ℝ] (WithLp 2 (W × W) →L[ℝ] WithLp 2 (W × W)) :=
    ⟨double.toLinearMap, (contDiff_double (n := 0)).continuous⟩
  have h : HasFDerivAt (fun z => double (A z)) (L.comp (fderiv ℝ A y)) y :=
    HasFDerivAt.comp (g := L) y L.hasFDerivAt hA.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The trace of a doubled operator. -/
theorem trace_double [FiniteDimensional ℝ W] (A : W →L[ℝ] W) :
    LinearMap.trace ℝ (WithLp 2 (W × W)) (double A).toLinearMap =
      2 * LinearMap.trace ℝ W A.toLinearMap := by
  rw [← LinearMap.trace_conj' (double A).toLinearMap (WithLp.linearEquiv 2 ℝ (W × W)), two_mul,
    ← LinearMap.trace_prodMap']
  congr 1
  exact LinearMap.ext fun p => by simp [LinearEquiv.conj_apply]

end Operator

section Frame

variable {ι E W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] (F : DiracFrame ι E W)

/-- The data acting on two copies of the spinors. -/
def doubleFrame : DiracFrame ι E (WithLp 2 (W × W)) where
  domain := F.domain
  vec := F.vec
  coeff := F.coeff
  cliff a y := double (F.cliff a y)
  conn a y := double (F.conn a y)

variable {F} (hF : IsDiracFrame F) {y : E} (hy : y ∈ F.domain)
include hF

/-- **Doubled data satisfy the conditions.** -/
theorem isDiracFrame_doubleFrame : IsDiracFrame (doubleFrame F) where
  isOpen := hF.isOpen
  contDiffOn_vec := hF.contDiffOn_vec
  contDiffOn_coeff := hF.contDiffOn_coeff
  contDiffOn_conn a := contDiff_double.comp_contDiffOn (hF.contDiffOn_conn a)
  contDiffOn_cliff a := contDiff_double.comp_contDiffOn (hF.contDiffOn_cliff a)
  independent := hF.independent
  coeff_skew := hF.coeff_skew
  torsion_free := hF.torsion_free
  clifford y hy a b := by
    show double (F.cliff a y) * double (F.cliff b y) +
      double (F.cliff b y) * double (F.cliff a y) = _
    rw [← map_mul, ← map_mul, ← map_add, hF.clifford y hy a b, map_smul, map_one]
  conn_skew a y hy u v := by
    simp [doubleFrame, hF.conn_skew a y hy]
    ring
  compatible a b y hy := by
    have h := congrArg double (hF.compatible a b y hy)
    simp only [map_add, map_sub, map_mul, map_sum, map_smul] at h
    exact (congrArg (· + _) (fderiv_double
      (hF.differentiableAt two_ne_zero (hF.contDiffOn_cliff b) hy) _)).trans h

include hy

/-- The curvature on doubled spinors. -/
theorem spinCurvature_doubleFrame (a b : ι) :
    (doubleFrame F).spinCurvature a b y = double (F.spinCurvature a b y) := by
  have h : ∀ p q, (doubleFrame F).dv p ((doubleFrame F).conn q) y = double (F.dv p (F.conn q) y) :=
    fun p q => fderiv_double (hF.differentiableAt one_ne_zero (hF.contDiffOn_conn q) hy) _
  simp only [DiracFrame.spinCurvature, h, map_add, map_sub, map_mul, map_sum, map_smul]
  rfl

/-- The twisting curvature of doubled data. -/
theorem twist_doubleFrame (a b : ι) :
    (doubleFrame F).twist a b y = double (F.twist a b y) := by
  simp only [DiracFrame.twist, spinCurvature_doubleFrame hF hy, map_sub, map_smul, map_sum, map_mul]
  rfl

omit [DecidableEq ι] hF hy in
/-- The Dirac operator of doubled data. -/
theorem dirac_doubleFrame {ψ : E → WithLp 2 (W × W)} (hψ : DifferentiableAt ℝ ψ y) :
    (doubleFrame F).dirac ψ y =
      WithLp.toLp 2 (F.dirac (fun z => (ψ z).fst) y, F.dirac (fun z => (ψ z).snd) y) := by
  have h1 := ((DiracSystem.sumFst W W).hasFDerivAt.comp y hψ.hasFDerivAt).fderiv
  have h2 := ((DiracSystem.sumSnd W W).hasFDerivAt.comp y hψ.hasFDerivAt).fderiv
  have h : ∀ a, (doubleFrame F).cliff a y ((doubleFrame F).nabla a ψ y) =
      WithLp.toLp 2 (F.cliff a y (F.nabla a (fun z => (ψ z).fst) y),
        F.cliff a y (F.nabla a (fun z => (ψ z).snd) y)) := fun a => by
    refine (double_apply _ _).trans (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_))
    · refine congrArg (F.cliff a y) (congrArg₂ (· + ·) ?_
        (congrArg WithLp.fst (double_apply (F.conn a y) (ψ y))))
      exact (congrArg (fun K : E →L[ℝ] W => K (F.vec a y)) h1).symm
    · refine congrArg (F.cliff a y) (congrArg₂ (· + ·) ?_
        (congrArg WithLp.snd (double_apply (F.conn a y) (ψ y))))
      exact (congrArg (fun K : E →L[ℝ] W => K (F.vec a y)) h2).symm
  simp only [DiracFrame.dirac, h]
  rw [← WithLp.toLp_sum]
  congr 1
  exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])

end Frame

section Density

variable {E : Type*} {W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : DiracFrame (Fin 4) E W}

/-- **The index density of doubled data is twice that of the data.** -/
theorem frameDensity_doubleFrame (hF : IsDiracFrame F) {y : E} (hy : y ∈ F.domain)
    (ε : W →L[ℝ] W) (γ : Fin 4 → W →L[ℝ] W) :
    frameDensity (double ε) (fun a => double (γ a)) (doubleFrame F) y =
      2 * frameDensity ε γ F y := by
  have hs : ∀ X : W →L[ℝ] W,
      opSupertrace (double ε) (double X) = 2 * opSupertrace ε X := fun X => by
    rw [opSupertrace_apply, opSupertrace_apply, ← map_mul, trace_double]
    ring
  have hv : volume (fun a => double (γ a)) = double (volume γ) := by
    simp only [volume, map_mul]
  have hw : wedge (fun a b => (doubleFrame F).twist a b y)
      (fun a b => (doubleFrame F).twist a b y) =
      double (wedge (fun a b => F.twist a b y) fun a b => F.twist a b y) := by
    simp only [wedge, twist_doubleFrame hF hy, map_add, map_sub, map_mul]
  rw [frameDensity, frameDensity, hv, hw, ← map_mul, hs, hs]
  show _ * (_ + 48⁻¹ * curvatureWedge (fun a b c d => F.riemann a b c d y) * _) = _
  ring

end Density

end Supplements.RealIndex
