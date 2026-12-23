/-
The pointwise bound on the spinor of a solution of the Seiberg-Witten equations.
-/
import Canon.Lemmas.Manifold.LeviCivita
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.Curvature
import Canon.Lemmas.Riemannian.Weitzenbock.Bound

/-!
# The spinor of a monopole is bounded

On a compact four-manifold the spinor `ψ` of a solution of the Seiberg-Witten equations perturbed
by `η` satisfies `|ψ|² ≤ B + 16 K`, where `B` depends only on the metric and `K` bounds the values
of `η` on unit vectors: the maximum principle applied to the Weitzenböck formula.

## Main results

* `OrthonormalChart.dirac_spinorReading`: the Dirac operator read in an orthonormal chart.
* `OrthonormalChart.norm_sq_le`: the bound at a local maximum of `|ψ|`.
* `Manifold.SpincStructureFour.exists_forall_isMonopole_norm_sq_le`: the bound.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxSynthPendingDepth 3

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- The squared norm of a vector as a Hermitian product. -/
theorem star_dotProduct_self (v : Fin 2 → ℂ) :
    star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

/-- The squared norm of a spinor does not depend on the frame. -/
theorem sum_norm_sq_plusCoord {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    (ψ : M → Fin 2 → ℂ) : ∑ a, ‖S.plusCoord i ψ x a‖ ^ 2 = ∑ a, ‖ψ x a‖ ^ 2 := by
  have h : star (S.plusCoord i ψ x) ⬝ᵥ S.plusCoord i ψ x = star (ψ x) ⬝ᵥ ψ x := by
    rw [plusCoord, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
      show (S.coordPlus i (S.indexAt x) x)ᴴ * S.coordPlus i (S.indexAt x) x = 1 from
        Matrix.mem_unitaryGroup_iff'.1
          (S.coordPlus_mem_unitaryGroup i _ x ⟨hx, S.mem_baseSet_at x⟩), one_mulVec]
  rw [star_dotProduct_self, star_dotProduct_self] at h
  exact_mod_cast h

/-- The squared norm of a smooth spinor is continuous. -/
theorem continuous_sum_norm_sq (ψ : S.plusSections) :
    Continuous fun x => ∑ a, ‖ψ.1 x a‖ ^ 2 := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hU := (S.isOpen_baseSet (S.indexAt x)).mem_nhds (S.mem_baseSet_at x)
  have h : ContinuousAt (S.plusCoord (S.indexAt x) ψ.1) x :=
    ((ψ.2 (S.indexAt x)).continuousOn).continuousAt hU
  have hf : Continuous fun v : Fin 2 → ℂ => ∑ a, ‖v a‖ ^ 2 := by fun_prop
  refine (hf.continuousAt.comp h).congr_of_eventuallyEq ?_
  exact eventually_of_mem hU fun y hy => (sum_norm_sq_plusCoord hy ψ.1).symm

namespace OrthonormalChart

variable {C : OrthonormalChart S} {z : EuclideanSpace ℝ (Fin 4)}

/-- A positive spinor as a spinor of both kinds. -/
private def positive : (Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (Sum.elim v 0)
      map_add' := fun u v => by
        refine WithLp.ofLp_injective 2 (funext fun r => ?_)
        rcases r with r | r <;> simp
      map_smul' := fun c v => by
        refine WithLp.ofLp_injective 2 (funext fun r => ?_)
        rcases r with r | r <;> simp }

/-- The squared norm of a positive spinor. -/
private theorem norm_positive_sq (v : Fin 2 → ℂ) : ‖positive v‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [positive, Fintype.sum_sum_type]

/-- The real product of positive spinors. -/
private theorem inner_positive (u v : Fin 2 → ℂ) :
    inner ℝ (positive u) (positive v) = (star u ⬝ᵥ v).re := by
  simp [positive, PiLp.inner_apply, Fintype.sum_sum_type, Complex.inner, dotProduct]
  ring

variable (C) in
/-- A positive spinor field read in the chart, with zero negative part. -/
def spinorReading (ψ : M → Fin 2 → ℂ) (w : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
  WithLp.toLp 2 (Sum.elim (S.plusCoord C.index ψ (C.point w)) 0)

/-- The coordinates of a smooth spinor are smooth in the chart. -/
private theorem contDiffAt_plusCoord (ψ : S.plusSections) (hz : z ∈ C.domain) :
    ContDiffAt ℝ ∞ (fun w => S.plusCoord C.index ψ.1 (C.point w)) z := by
  have hψ : ContMDiffAt (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ (S.plusCoord C.index ψ.1) (C.point z) :=
    (ψ.2 C.index).contMDiffAt ((S.isOpen_baseSet _).mem_nhds (point_mem_baseSet hz))
  have hsymm : ContMDiffAt (𝓡 4) (𝓡 4) ∞ C.point z :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas C.center)).contMDiffAt
      ((chartAt (EuclideanSpace ℝ (Fin 4)) C.center).open_target.mem_nhds (mem_target hz))
  exact contMDiffAt_iff_contDiffAt.1 (hψ.comp z hsymm)

/-- The reading of a smooth spinor is twice continuously differentiable. -/
theorem contDiffOn_spinorReading (ψ : S.plusSections) :
    ContDiffOn ℝ 2 (C.spinorReading ψ.1) C.domain := fun w hw =>
  (((positive.contDiff.contDiffAt).comp w (contDiffAt_plusCoord ψ hw)).of_le
    (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt

/-- The reading of a spinor has the norm of the spinor. -/
theorem norm_sq_spinorReading (ψ : M → Fin 2 → ℂ) (hz : z ∈ C.domain) :
    ‖C.spinorReading ψ z‖ ^ 2 = ∑ a, ‖ψ (C.point z) a‖ ^ 2 :=
  (norm_positive_sq _).trans (sum_norm_sq_plusCoord (point_mem_baseSet hz) _)

/-- The operator of the chart gives the reading of the Dirac operator. -/
theorem dirac_spinorReading {A : DeterminantConnection S}
    {D : S.plusSections →ₗ[ℂ] S.minusSections} (hD : A.IsDiracOperator D) (ψ : S.plusSections)
    (hz : z ∈ C.domain) :
    (C.diracFrame A).dirac (C.spinorReading ψ.1) z =
      WithLp.toLp 2 (Sum.elim (0 : Fin 2 → ℂ) (S.minusCoord C.index (D ψ).1 (C.point z))) := by
  have hx := point_mem_baseSet hz
  have h := hD ψ C.index (C.point z) hx _ _
    (A.isSpinConnectionAt_spinConnection hx) (tangentBasis hz) (inner_tangentBasis hz)
  simp only [tangentBasis_apply, mfderiv_tangent hz
    ((ψ.2 C.index).contMDiffAt ((S.isOpen_baseSet _).mem_nhds hx))] at h
  rw [h]
  have hd : ∀ a, (C.diracFrame A).dv a (C.spinorReading ψ.1) z =
      positive (fderiv ℝ (fun w => S.plusCoord C.index ψ.1 (C.point w)) z (C.frame a z)) :=
    fun a => congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] _ => L (C.frame a z))
      ((positive.hasFDerivAt.comp z
        ((contDiffAt_plusCoord ψ hz).differentiableAt (by simp)).hasFDerivAt).fderiv)
  refine WithLp.ofLp_injective 2 (funext fun r => ?_)
  simp only [Riemannian.Weitzenbock.DiracFrame.dirac, Riemannian.Weitzenbock.DiracFrame.nabla,
    hd, WithLp.ofLp_sum]
  simp only [diracFrame, SpincFour.ofLp_matrixOp_apply, WithLp.ofLp_add, Finset.sum_apply]
  rcases r with r | r
  · exact Finset.sum_eq_zero fun a _ => by
      simp [positive, spinorReading, cliffordBlock, fromBlocks_mulVec, mulVec_add]
  · simp [positive, spinorReading, cliffordBlock, fromBlocks_mulVec, mulVec_add, spinPair,
      cliffMatrix, Function.comp_def]

/-- **The twisting term of a monopole** is at least `¼|ψ|⁴ - 4K|ψ|²`. -/
theorem inner_sum_cliff_twist_ge {c : Configuration S}
    {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (heq : Complex.I • S.cliffordTwoForm (S.indexAt (C.point z)) (C.point z)
        ((selfDualPart g o c.connection.curvature - η) (C.point z)) =
      spinorQuadratic (c.spinor.1 (C.point z)))
    (hz : z ∈ C.domain) {K : ℝ}
    (hK : ∀ u v, g.inner (C.point z) u u = 1 → g.inner (C.point z) v v = 1 →
      |η (C.point z) ![u, v]| ≤ K) :
    1 / 4 * ‖C.spinorReading c.spinor.1 z‖ ^ 4 - 4 * K * ‖C.spinorReading c.spinor.1 z‖ ^ 2 ≤
      inner ℝ (C.spinorReading c.spinor.1 z)
        ((1 / 2 : ℝ) • ∑ a, ∑ b, (C.diracFrame c.connection).cliff a z
          ((C.diracFrame c.connection).cliff b z ((C.diracFrame c.connection).twist a b z
            (C.spinorReading c.spinor.1 z)))) := by
  set A := c.connection
  set x := C.point z with hxdef
  have hx : x ∈ S.baseSet C.index := point_mem_baseSet hz
  have hk := S.mem_baseSet_at x
  have hq := congrArg (fun T => star (c.spinor.1 x) ⬝ᵥ (T *ᵥ c.spinor.1 x)) heq
  simp only [spinorQuadratic, sub_mulVec, vecMulVec_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    cliffordTwoForm_selfDualPart hk, smul_eq_mul, star_dotProduct_self, mul_sub] at hq
  have hη := norm_dotProduct_cliffordTwoForm_le hk hK (c.spinor.1 x)
  rw [star_dotProduct_self, Complex.ofReal_re] at hη
  have hval : inner ℝ (C.spinorReading c.spinor.1 z)
      ((1 / 2 : ℝ) • ∑ a, ∑ b, (C.diracFrame A).cliff a z ((C.diracFrame A).cliff b z
        ((C.diracFrame A).twist a b z (C.spinorReading c.spinor.1 z)))) =
      (Complex.I / 2 * (star (c.spinor.1 x) ⬝ᵥ
        (S.cliffordTwoForm (S.indexAt x) x (A.curvature x) *ᵥ c.spinor.1 x))).re := by
    rw [spinorReading, sum_cliff_twist_apply A hz]
    refine (inner_positive _ _).trans ?_
    rw [dotProduct_smul, smul_eq_mul]
    simp only [plusCoord, ← hxdef]
    rw [mulVec_mulVec, cliffordTwoForm_mul_coordPlus hx hk, star_mulVec, ← dotProduct_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ (S.coordPlus C.index (S.indexAt x) x)ᴴ,
      show (S.coordPlus C.index (S.indexAt x) x)ᴴ * S.coordPlus C.index (S.indexAt x) x = 1 from
        Matrix.mem_unitaryGroup_iff'.1 (S.coordPlus_mem_unitaryGroup _ _ x ⟨hx, hk⟩), one_mulVec]
  rw [show ‖C.spinorReading c.spinor.1 z‖ ^ 4 = (‖C.spinorReading c.spinor.1 z‖ ^ 2) ^ 2 by ring,
    norm_sq_spinorReading _ hz, hval]
  have him := Complex.abs_im_le_norm
    (star (c.spinor.1 x) ⬝ᵥ (S.cliffordTwoForm (S.indexAt x) x (η x) *ᵥ c.spinor.1 x))
  have hre := congrArg Complex.re hq
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, zero_mul, one_mul, zero_sub,
    mul_zero, sub_zero, zero_div] at hre ⊢
  rw [abs_le] at him
  nlinarith

/-- The scalar curvature of an orthonormal chart is continuous on its domain. -/
theorem continuousOn_scalar (A : DeterminantConnection S) :
    ContinuousOn (C.diracFrame A).scalar C.domain := by
  have hF := isDiracFrame (C := C) A
  have hc := fun a b c => (hF.contDiffOn_coeff a b c).continuousOn
  have hd : ∀ p a b c, ContinuousOn ((C.diracFrame A).dv p ((C.diracFrame A).coeff a b c))
      C.domain := fun p a b c =>
    (hF.contDiffOn_dv (n := 1) (m := 0) (by norm_num) (by norm_num) p
      (hF.contDiffOn_coeff a b c)).continuousOn
  refine (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_).neg
  exact ((hd _ _ _ _).sub (hd _ _ _ _)).add (continuousOn_finsetSum _ fun e _ =>
    (((hc _ _ _).mul (hc _ _ _)).sub ((hc _ _ _).mul (hc _ _ _))).sub
      (((hc _ _ _).sub (hc _ _ _)).mul (hc _ _ _)))

/-- The scalar curvature of the chart does not depend on the connection on the line. -/
theorem scalar_diracFrame (A A' : DeterminantConnection S) :
    (C.diracFrame A).scalar = (C.diracFrame A').scalar := by
  funext w
  simp only [Riemannian.Weitzenbock.DiracFrame.scalar, Riemannian.Weitzenbock.DiracFrame.riemann,
    Riemannian.Weitzenbock.DiracFrame.dv, Riemannian.Weitzenbock.DiracFrame.structFun, diracFrame]

/-- The bound at a local maximum of the norm of the spinor, in an orthonormal chart. -/
theorem norm_sq_le {c : Configuration S} {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hc : c.IsMonopole η) (hz : z ∈ C.domain)
    (hmax : IsLocalMax (fun x => ∑ a, ‖c.spinor.1 x a‖ ^ 2) (C.point z)) {K : ℝ}
    (hK : ∀ u v, g.inner (C.point z) u u = 1 → g.inner (C.point z) v v = 1 →
      |η (C.point z) ![u, v]| ≤ K) :
    ∑ a, ‖c.spinor.1 (C.point z) a‖ ^ 2 ≤
      16 * K + |(C.diracFrame c.connection).scalar z| := by
  obtain ⟨⟨D, hD, hD0⟩, heq⟩ := hc
  set Ψ := C.spinorReading c.spinor.1
  have hN : ∀ w ∈ C.domain, ‖Ψ w‖ ^ 2 = ∑ a, ‖c.spinor.1 (C.point w) a‖ ^ 2 := fun w hw =>
    norm_sq_spinorReading _ hw
  have hmax' : IsLocalMax (fun w => ‖Ψ w‖ ^ 2) z := by
    have h : ∀ᶠ w in 𝓝 z, (∑ a, ‖c.spinor.1 (C.point w) a‖ ^ 2) ≤
        ∑ a, ‖c.spinor.1 (C.point z) a‖ ^ 2 :=
      ((chartAt (EuclideanSpace ℝ (Fin 4)) C.center).continuousAt_symm
        (mem_target hz)).tendsto.eventually hmax
    filter_upwards [h, C.isOpen.mem_nhds hz] with w hw hwd
    rw [hN w hwd, hN z hz]
    exact hw
  have hdirac : ∀ w ∈ (C.diracFrame c.connection).domain,
      (C.diracFrame c.connection).dirac Ψ w = 0 := fun w hw => by
    rw [dirac_spinorReading hD c.spinor hw, hD0]
    refine WithLp.ofLp_injective 2 (funext fun r => ?_)
    rcases r with r | r <;> simp [minusCoord]
  have h := (isDiracFrame (C := C) c.connection).mul_norm_sq_le
    (contDiffOn_spinorReading c.spinor) hz hmax' hdirac
    (inner_sum_cliff_twist_ge (heq _) hz hK)
  rw [hN z hz] at h
  have hK0 : 0 ≤ K := (abs_nonneg _).trans
    (hK (tangentBasis hz 0) (tangentBasis hz 0) ((inner_tangentBasis hz 0 0).trans (if_pos rfl))
      ((inner_tangentBasis hz 0 0).trans (if_pos rfl)))
  rcases max_choice 0 (4 * K - (C.diracFrame c.connection).scalar z / 4) with hm | hm <;>
    rw [hm] at h <;> nlinarith [abs_nonneg ((C.diracFrame c.connection).scalar z),
      neg_abs_le ((C.diracFrame c.connection).scalar z)]

end OrthonormalChart

/-- **The spinors of solutions of the Seiberg-Witten equations are bounded.**  On a compact
manifold there is a constant `B` such that for every solution perturbed by `η` whose values on
pairs of unit vectors are at most `K` the squared norm of the spinor is at most `B + 16 K`
everywhere. -/
theorem exists_forall_isMonopole_norm_sq_le [CompactSpace M] (S : SpincStructureFour g o) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : Configuration S)
      (η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ), c.IsMonopole η → ∀ K : ℝ,
        (∀ x, ∀ u v, g.inner x u u = 1 → g.inner x v v = 1 → |η x ![u, v]| ≤ K) →
          ∀ x, ∑ a, ‖c.spinor.1 x a‖ ^ 2 ≤ B + 16 * K := by
  rcases isEmpty_or_nonempty (Configuration S) with hE | ⟨⟨c₀⟩⟩
  · exact ⟨0, le_rfl, fun c => (hE.false c).elim⟩
  have hch : ∀ p : M, ∃ C : OrthonormalChart S, C.center = p ∧
      chartAt (EuclideanSpace ℝ (Fin 4)) p p ∈ C.domain := fun p => by
    obtain ⟨C, -, h1, h2⟩ := OrthonormalChart.exists_mem S (S.mem_baseSet_at p)
      (mem_chart_source (EuclideanSpace ℝ (Fin 4)) p)
    exact ⟨C, h1, h2⟩
  choose C hcen hmem using hch
  choose r hr hball using fun p =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((C p).isOpen.mem_nhds (hmem p))
  choose b hb using fun p =>
    (isCompact_closedBall (chartAt (EuclideanSpace ℝ (Fin 4)) p p) (r p)).exists_bound_of_continuousOn
      ((OrthonormalChart.continuousOn_scalar (C := C p) c₀.connection).mono (hball p))
  have hU : ∀ p : M, (chartAt (EuclideanSpace ℝ (Fin 4)) p).source ∩
      chartAt (EuclideanSpace ℝ (Fin 4)) p ⁻¹'
        Metric.ball (chartAt (EuclideanSpace ℝ (Fin 4)) p p) (r p) ∈ 𝓝 p := fun p =>
    ((chartAt (EuclideanSpace ℝ (Fin 4)) p).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨mem_chart_source _ p, Metric.mem_ball_self (hr p)⟩
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun p _ => hU p
  refine ⟨∑ p ∈ t, |b p|, Finset.sum_nonneg fun p _ => abs_nonneg _, fun c η hc K hK x => ?_⟩
  have : Nonempty M := ⟨x⟩
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_sum_norm_sq c.spinor).continuousOn
  obtain ⟨p, hpt, hys, hyb⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  set z := chartAt (EuclideanSpace ℝ (Fin 4)) p y
  have hz : z ∈ (C p).domain := hball p (Metric.ball_subset_closedBall hyb)
  have hpoint : (C p).point z = y := by
    rw [OrthonormalChart.point, hcen p]
    exact (chartAt (EuclideanSpace ℝ (Fin 4)) p).left_inv hys
  have hmax : IsLocalMax (fun x => ∑ a, ‖c.spinor.1 x a‖ ^ 2) ((C p).point z) := by
    rw [hpoint]
    exact hy.isLocalMax univ_mem
  have h := OrthonormalChart.norm_sq_le hc hz hmax fun u v => hK _ u v
  rw [hpoint] at h
  have hs : |((C p).diracFrame c.connection).scalar z| ≤ ∑ q ∈ t, |b q| := by
    rw [OrthonormalChart.scalar_diracFrame c.connection c₀.connection]
    exact ((hb p z (Metric.ball_subset_closedBall hyb)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun q _ => abs_nonneg (b q)) hpt)
  linarith [isMaxOn_iff.1 hy x (mem_univ x)]

end Manifold.SpincStructureFour
