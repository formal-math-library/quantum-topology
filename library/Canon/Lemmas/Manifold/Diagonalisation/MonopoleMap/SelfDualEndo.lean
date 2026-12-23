/-
The curvature field of a one-form with given self-dual part.
-/
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.FieldMul
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.Fields
import Canon.Lemmas.Manifold.SpincFour.QuadraticMap.Field
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.SpinorBound

/-!
# Self-dual forms and endomorphisms of spinors in the monopole map

For a positive spinor `ψ` the truncated quadratic map is the endomorphism of a smooth self-dual
two-form, namely `σ(λ ψ, ψ)` with `λ = 1 / (2 (1 + |ψ|²))`, and the curvature field of a one-form
has as pointwise norm the norm of the self-dual part of its exterior derivative.

## Main results

* `Manifold.SpincStructureFour.exists_selfDual_cliffordTwoForm_eq`: the form of a scaled quadratic
  map.
* `SpinorAtlas.exists_curvatureField_eq_truncationMap`: the consequence for the fields.
* `SpinorAtlas.norm_sq_curvatureField`: the norm.
-/

open Bundle Matrix Module Set Function SeibergWitten
open scoped Manifold ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- A smooth real function times a smooth positive spinor is a smooth positive spinor. -/
theorem smul_mem_plusSections {f : M → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (ψ : S.plusSections) : (fun x => f x • ψ.1 x) ∈ S.plusSections := fun i =>
  (hf.contMDiffOn.smul (ψ.2 i)).congr fun x _ => by simp [plusCoord, mulVec_smul]

/-- **A scaled quadratic map is the action of a smooth self-dual two-form.** -/
theorem exists_selfDual_cliffordTwoForm_eq {f : M → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (ψ : S.plusSections) :
    ∃ β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm (𝓡 4) β ∧
      IsSelfDual g o β ∧ ∀ i, ∀ x ∈ S.baseSet i, Complex.I • S.cliffordTwoForm i x (β x) =
        f x • spinorQuadratic (S.plusCoord i ψ.1 x) := by
  refine ⟨S.spinorTwoFormField (fun x => f x • ψ.1 x) ψ.1,
    isSmoothForm_spinorTwoFormField ⟨_, smul_mem_plusSections hf ψ⟩ ψ,
    isSelfDual_spinorTwoFormField _ _, fun i x hx => ?_⟩
  rw [spinorTwoFormField_eq hx,
    show S.plusCoord i (fun x => f x • ψ.1 x) x = f x • S.plusCoord i ψ.1 x by
      simp [plusCoord, mulVec_smul],
    map_smul, LinearMap.smul_apply, cliffordTwoForm_smul, smul_comm,
    I_smul_cliffordTwoForm_spinorTwoForm hx]

/-- The square of the norm of a smooth spinor is smooth. -/
theorem contMDiff_sum_norm_sq (ψ : S.plusSections) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun x => ∑ a, ‖ψ.1 x a‖ ^ 2 := fun x => by
  have hU := (S.isOpen_baseSet (S.indexAt x)).mem_nhds (S.mem_baseSet_at x)
  have hn : ContDiff ℝ ∞ fun v : Fin 2 → ℂ => ∑ a, ‖v a‖ ^ 2 :=
    ContDiff.sum fun a _ => (contDiff_apply ℝ ℂ a).norm_sq ℝ
  refine (hn.contMDiff.contMDiffAt.comp x
    ((ψ.2 (S.indexAt x)).contMDiffAt hU)).congr_of_eventuallyEq ?_
  exact Filter.eventually_of_mem hU fun y hy => (sum_norm_sq_plusCoord hy ψ.1).symm

/-- Only the self-dual part of a two-form acts, at a point. -/
theorem cliffordTwoForm_selfDualPart_apply {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    (β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    S.cliffordTwoForm i x (selfDualPart g o β x) = S.cliffordTwoForm i x (β x) := by
  have h := cliffordTwoForm_selfDualPart (S := S) hx β 0
  rw [sub_zero, Pi.zero_apply] at h
  rw [h, sub_eq_self]
  simp [cliffordTwoForm]

namespace SpinorAtlas

variable (𝔄 : S.SpinorAtlas)

/-- **The truncated quadratic map is the curvature field** of every one-form with a given
self-dual part. -/
theorem exists_curvatureField_eq_truncationMap (ψ : S.plusSections) :
    ∃ β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm (𝓡 4) β ∧
      IsSelfDual g o β ∧ ∀ a : smoothForms (𝓡 4) M 1,
        selfDualPart g o (extDeriv (𝓡 4) a.1) = β →
          𝔄.curvatureField a = truncationMap 𝔄.quadField (𝔄.plusField ψ) := by
  set N := fun x => ∑ a, ‖ψ.1 x a‖ ^ 2 with hN
  have hpos : ∀ x, 0 < 2 * (1 + N x) := fun x => by
    have : 0 ≤ N x := Finset.sum_nonneg fun a _ => sq_nonneg _
    linarith
  have hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun x => (2 * (1 + N x))⁻¹ := fun x => by
    have hg : ContDiffAt ℝ ∞ (fun r : ℝ => (2 * (1 + r))⁻¹) (N x) :=
      (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).inv (hpos x).ne'
    exact hg.contMDiffAt.comp x (contMDiff_sum_norm_sq ψ x)
  obtain ⟨β, hβs, hβd, hβ⟩ := exists_selfDual_cliffordTwoForm_eq hf ψ
  refine ⟨β, hβs, hβd, fun a ha => ?_⟩
  refine ContinuousMap.ext fun x => ?_
  ext1 k
  have hnorm : ‖𝔄.plusField ψ x‖ ^ 2 = N x := by
    rw [𝔄.norm_plusField, EuclideanSpace.norm_sq_eq]
  show _ = 𝔄.quadField x (contract (𝔄.plusField ψ x)) (contract (𝔄.plusField ψ x)) k
  simp only [contract, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul, PiLp.smul_apply]
  rw [← mul_inv, ← sq, Real.sq_sqrt (by positivity), hnorm, quadField_plusField,
    curvatureField_apply, quadCoords_self]
  by_cases hc : 𝔄.cut k x = 0
  · simp [hc]
  have hx := (𝔄.mem_domain_of_cut_ne_zero hc).2
  have he : 𝔄.curvatureEndo k a x =
      (2 * (1 + N x))⁻¹ • spinorQuadratic (S.plusCoord (𝔄.index k) ψ.1 x) := by
    rw [curvatureEndo, ← cliffordTwoForm_selfDualPart_apply hx (extDeriv (𝓡 4) a.1), ha,
      hβ _ x hx]
  rw [he, map_smul, plusReading, WithLp.ofLp_toLp]
  simp only [smul_smul]
  congr 1
  rw [mul_inv]
  ring

/-- The squared norm of the coordinates of a trace-free Hermitian matrix. -/
private theorem norm_sq_endoCoords {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.IsHermitian)
    (ht : h.trace = 0) : ‖endoCoords h‖ ^ 2 = ((hᴴ * h).trace).re / 2 := by
  have e00 := hh.apply 0 0
  have e10 := hh.apply 0 1
  have e11 : h 1 1 = -h 0 0 := eq_neg_of_add_eq_zero_right (by simpa [trace_fin_two] using ht)
  simp [Complex.ext_iff] at e00 e10
  rw [EuclideanSpace.norm_sq_eq]
  simp [endoCoords, Fin.sum_univ_three, Fin.sum_univ_two, trace_fin_two, Matrix.mul_apply,
    Complex.mul_re, e11, ← e10.1, ← e10.2]
  have h0 : (h 0 0).im = 0 := by linarith [e00]
  rw [h0]
  ring

/-- **The norm of the curvature field** is that of the self-dual part of the exterior
derivative. -/
theorem norm_sq_curvatureField (a : smoothForms (𝓡 4) M 1) (x : M)
    {b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)}
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) :
    ‖𝔄.curvatureField a x‖ ^ 2 =
      ∑ k, ∑ l, selfDualPart g o (extDeriv (𝓡 4) a.1) x ![b k, b l] ^ 2 := by
  set F := selfDualPart g o (extDeriv (𝓡 4) a.1) with hF
  have hsd : hodgeStar g o 2 F x = F x := by
    simp only [hF, selfDualPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      map_smul, map_add, hodgeStar_hodgeStar_two_form_four g o finrank_euclideanSpace_fin]
    rw [add_comm]
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ k, ‖𝔄.curvatureField a x k‖ ^ 2
      = ∑ k, 𝔄.cut k x ^ 2 * ∑ i, ∑ l, F x ![b i, b l] ^ 2 :=
        Finset.sum_congr rfl fun k _ => by
          rw [curvatureField_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          by_cases hc : 𝔄.cut k x = 0
          · simp [hc]
          have hx := (𝔄.mem_domain_of_cut_ne_zero hc).2
          congr 1
          rw [norm_sq_endoCoords (h := 𝔄.curvatureEndo k a x)
            (S.isHermitian_I_smul_cliffordTwoForm _)
            (by rw [curvatureEndo, trace_smul, trace_cliffordTwoForm hx, smul_zero]),
            curvatureEndo, ← cliffordTwoForm_selfDualPart_apply hx (extDeriv (𝓡 4) a.1),
            conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
            Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
            re_trace_conjTranspose_mul_cliffordTwoForm hx hb hsd]
          ring
    _ = _ := by rw [← Finset.sum_mul, 𝔄.sum_sq_cut, one_mul]

end SpinorAtlas

end Manifold.SpincStructureFour
