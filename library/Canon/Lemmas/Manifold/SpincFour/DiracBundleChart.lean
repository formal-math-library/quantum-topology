/-
A Dirac bundle over the cover of a spin-c structure read in an orthonormal chart.
-/
import Canon.Lemmas.Manifold.DiracBundle.Dirac
import Canon.Lemmas.Manifold.SpincFour.SpinorBundle
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.ChartFrame

/-!
# Dirac bundles in orthonormal charts

A Dirac bundle over the cover of a spin-c structure gives, in an orthonormal chart, data for the
Weitzenböck formula on `ℂ^κ`; its Dirac operator there is that of the data.

## Main definitions

* `Manifold.SpincStructureFour.OrthonormalChart.bundleFrame C B`.

## Main results

* `OrthonormalChart.isDiracFrame_bundleFrame`, `OrthonormalChart.diracAt_point`.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold.SpincStructureFour.OrthonormalChart

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} {κ : Type} [Fintype κ] [DecidableEq κ]
  (C : OrthonormalChart S) (B : DiracBundle g S.frameCover κ)

/-- The data of a Dirac bundle in the chart. -/
def bundleFrame : Riemannian.Weitzenbock.DiracFrame (Fin 4) (EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℂ κ) where
  domain := C.domain
  vec := C.frame
  coeff := C.coeff
  cliff a z := SpincFour.matrixOp (B.clifford C.index (C.point z) (C.tangent a z))
  conn a z := SpincFour.matrixOp (B.form C.index (C.point z) (C.tangent a z))

variable {C} {z : EuclideanSpace ℝ (Fin 4)}

/-- A function smooth at the points of the chart has smooth reading there. -/
theorem contDiffAt_comp_point {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {h : M → G}
    (hz : z ∈ C.domain) (hh : ContMDiffAt (𝓡 4) 𝓘(ℝ, G) ∞ h (C.point z)) :
    ContDiffAt ℝ ∞ (h ∘ C.point) z :=
  contMDiffAt_iff_contDiffAt.1 (hh.comp z
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas C.center)).contMDiffAt
      ((chartAt (EuclideanSpace ℝ (Fin 4)) C.center).open_target.mem_nhds (mem_target hz))))

/-- A bundle map applied to the frame has smooth reading. -/
theorem contDiffOn_matrixOp_field (a : Fin 4)
    {L : S.Index → (x : M) → TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix κ κ ℂ}
    (hL : ∀ i, ∀ x ∈ S.baseSet i, ∀ Y : Π y : M, TangentSpace (𝓡 4) y,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 4) M)) x →
        ∀ r s, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => L i y (Y y) r s) x) :
    ContDiffOn ℝ ∞ (fun w => SpincFour.matrixOp (L C.index (C.point w) (C.tangent a w)))
      C.domain := by
  refine (SpincFour.entriesOp.contDiff.comp_contDiffOn
    (f := fun w r s => L C.index (C.point w) (C.tangent a w) r s) ?_).congr fun w _ => rfl
  refine contDiffOn_pi.2 fun r => contDiffOn_pi.2 fun s => fun w hw => ?_
  refine ((contDiffAt_comp_point hw (hL _ _ (point_mem_baseSet hw) _ (contMDiffAt_field hw a)
    r s)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [C.isOpen.mem_nhds hw] with u hu
  rw [Function.comp_apply, field_point hu]

/-- Clifford multiplications anticommute up to the metric. -/
theorem clifford_mul_add (hz : z ∈ C.domain) (u v : TangentSpace (𝓡 4) (C.point z)) :
    B.clifford C.index (C.point z) u * B.clifford C.index (C.point z) v +
        B.clifford C.index (C.point z) v * B.clifford C.index (C.point z) u =
      ((-2 * g.inner (C.point z) u v : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) := by
  have h := B.clifford_mul_self C.index (C.point z) (point_mem_baseSet hz)
  have e := h (u + v)
  have hcomm := g.symm (C.point z) v u
  simp only [map_add, Matrix.add_mul, Matrix.mul_add, h u, h v, _root_.add_apply, hcomm] at e
  push_cast [add_smul] at e ⊢
  linear_combination (norm := module) e

/-- **The data of a Dirac bundle satisfy the hypotheses of the Weitzenböck formula.** -/
theorem isDiracFrame_bundleFrame : Riemannian.Weitzenbock.IsDiracFrame (C.bundleFrame B) where
  isOpen := C.isOpen
  contDiffOn_vec a := (C.contDiffOn_frame a).of_le (WithTop.coe_le_coe.2 le_top)
  contDiffOn_coeff a b c := (contDiffOn_coeff a b c).of_le (WithTop.coe_le_coe.2 le_top)
  contDiffOn_conn a := (contDiffOn_matrixOp_field a B.contMDiffAt_form).of_le
    (WithTop.coe_le_coe.2 le_top)
  contDiffOn_cliff a := (contDiffOn_matrixOp_field a B.contMDiffAt_clifford).of_le
    (WithTop.coe_le_coe.2 le_top)
  independent z hz := eq_sum_frame.linearIndependent_frame hz
  coeff_skew a b c z hz := coeff_skew hz a b c
  torsion_free a b z hz := torsion_free hz a b
  clifford z hz a b := by
    simp only [bundleFrame, ← map_mul, ← map_add]
    rw [clifford_mul_add B hz, inner_tangent hz, ← map_one (SpincFour.matrixOp (n := κ)),
      ← map_smul, Complex.coe_smul]
    by_cases h : a = b <;> simp [h]
  conn_skew a z hz u v :=
    SpincFour.inner_matrixOp_of_skew
      (B.conjTranspose_form C.index (C.point z) (point_mem_baseSet hz) _) u v
  compatible a b z hz := by
    have hY := contMDiffAt_field hz b
    have hc := fun r s => B.contMDiffAt_clifford _ _ (point_mem_baseSet hz) _ hY r s
    have hev : (C.bundleFrame B).cliff b =ᶠ[𝓝 z] fun w => SpincFour.entriesOp
        fun r s => ((fun y => B.clifford C.index y (C.field b y) r s) ∘ C.point) w := by
      filter_upwards [C.isOpen.mem_nhds hz] with w hw
      simp only [Function.comp_apply, field_point hw]
      rfl
    have hd : DifferentiableAt ℝ
        (fun w r s => ((fun y => B.clifford C.index y (C.field b y) r s) ∘ C.point) w) z :=
      differentiableAt_pi.2 fun r => differentiableAt_pi.2 fun s =>
        (contDiffAt_comp_point hz (hc r s)).differentiableAt (by simp)
    rw [Riemannian.Weitzenbock.DiracFrame.dv, hev.fderiv_eq,
      show (fun w => SpincFour.entriesOp
        fun r s => ((fun y => B.clifford C.index y (C.field b y) r s) ∘ C.point) w) =
        SpincFour.entriesOp ∘
          fun w r s => ((fun y => B.clifford C.index y (C.field b y) r s) ∘ C.point) w from rfl,
      (SpincFour.entriesOp.hasFDerivAt.comp z hd.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, SpincFour.entriesOp_apply]
    simp only [bundleFrame, ← map_mul, ← map_sub, ← map_add, ← map_smul, ← map_sum]
    refine congrArg SpincFour.matrixOp (Matrix.ext fun r s => ?_)
    have h := B.parallel C.index (C.point z) (point_mem_baseSet hz) (C.field b) hY
      (C.tangent a z) r s
    rw [leviCivita_field hz, field_point hz] at h
    rw [← h, Matrix.add_apply, Matrix.of_apply]
    refine congrArg (· + _) (Eq.trans ?_ (mfderiv_tangent hz (hc r s) a).symm)
    rw [fderiv_apply (differentiableAt_pi.1 hd r) s, fderiv_apply hd r]
    rfl

/-- Clifford multiplication by the frame is skew. -/
theorem inner_cliff_bundleFrame (hz : z ∈ C.domain) (a : Fin 4) (p q : EuclideanSpace ℂ κ) :
    inner ℝ ((C.bundleFrame B).cliff a z p) q = -inner ℝ p ((C.bundleFrame B).cliff a z q) :=
  SpincFour.inner_matrixOp_of_skew
    (B.conjTranspose_clifford C.index (C.point z) (point_mem_baseSet hz) _) p q

/-- **The Dirac operator of the bundle in the chart is that of the data.** -/
theorem diracAt_point {ψ : M → κ → ℂ} (hψ : ψ ∈ B.sections) (hz : z ∈ C.domain) :
    WithLp.toLp 2 (B.diracAt C.index ψ (C.point z)) =
      (C.bundleFrame B).dirac
        (fun w => WithLp.toLp 2 (B.coordIn C.index ψ (C.point w))) z := by
  have hf := contMDiffAt_pi_space.1 <|
    (hψ C.index).contMDiffAt ((S.isOpen_baseSet C.index).mem_nhds (point_mem_baseSet hz))
  have hh : ContMDiffAt (𝓡 4) 𝓘(ℝ, κ → ℂ) ∞ (B.coordIn C.index ψ) (C.point z) :=
    contMDiffAt_pi_space.2 hf
  let L : (κ → ℂ) →L[ℝ] EuclideanSpace ℂ κ :=
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ => ℂ)).symm :
      (κ → ℂ) →L[ℂ] EuclideanSpace ℂ κ).restrictScalars ℝ
  have hd : HasFDerivAt (fun w => WithLp.toLp 2 (B.coordIn C.index ψ (C.point w)))
      (L.comp (fderiv ℝ (B.coordIn C.index ψ ∘ C.point) z)) z :=
    L.hasFDerivAt.comp z ((contDiffAt_comp_point hz hh).differentiableAt (by simp)).hasFDerivAt
  rw [B.diracAt_eq_sum C.index ψ (f := fun a => C.tangent a z) (inner_tangent hz)]
  refine WithLp.ofLp_injective 2 ?_
  simp only [Riemannian.Weitzenbock.DiracFrame.dirac, Riemannian.Weitzenbock.DiracFrame.nabla,
    Riemannian.Weitzenbock.DiracFrame.dv, bundleFrame, hd.fderiv, WithLp.ofLp_sum,
    WithLp.ofLp_add, SpincFour.ofLp_matrixOp_apply, ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  exact congrArg (· + _) (mfderiv_tangent hz hh a)

end Manifold.SpincStructureFour.OrthonormalChart
