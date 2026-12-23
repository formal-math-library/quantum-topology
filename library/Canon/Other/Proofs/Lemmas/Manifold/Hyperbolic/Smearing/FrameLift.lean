import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.OrbitMeasure
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.SmoothPoint

/-!
# Lifts read in moving frames

Congruence by a matrix of determinant one has determinant one. The lift of a map of hyperbolic
space, read in frames at a point and at its image, is the lift of the map read in the frames, and
for frames in a compact set its derivative near the forms of `(0, 1)` is bounded.

## Main results

* `Canon.UpperHalfSpace3.det_congrMatrix`
* `Canon.UpperHalfSpace3.exists_fderiv_inFrames_le`
-/

noncomputable section

open Matrix Set Topology Filter
open scoped MatrixGroups ContDiff

namespace Canon.UpperHalfSpace3

/-- Congruence as a continuous linear map. -/
def congrCLM (g : SL(2, ℂ)) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  (Matrix.toLin' (congrMatrix g)).toContinuousLinearMap

/-- Congruence by a matrix acts by multiplication. -/
theorem congrCLM_apply (g : SL(2, ℂ)) (x : Fin 4 → ℝ) : congrCLM g x = congrMatrix g *ᵥ x := rfl

/-- Congruence keeps the interior. -/
theorem congrCLM_mem (g : SL(2, ℂ)) {x : (Fin 4 → ℝ)} (hx : x ∈ timelike) : congrCLM g x ∈ timelike
    := by
  rw [congrCLM_apply, congrMatrix_mulVec_timelike g hx]
  exact smul_mem_timelike (lorentzPoint_timelike _) (Real.sqrt_pos.2 (formInner_self_pos hx))

/-- Congruence acts on the points of forms. -/
theorem rayPoint_congrCLM (g : SL(2, ℂ)) {x : (Fin 4 → ℝ)} (hx : x ∈ timelike) :
    rayPoint (congrCLM g x) = g • rayPoint x := by
  rw [congrCLM_apply, congrMatrix_mulVec_timelike g hx,
    rayPoint_smul_lorentzPoint (Real.sqrt_pos.2 (formInner_self_pos hx))]

/-- Congruence keeps the square of a form of the interior. -/
theorem formInner_congrCLM (g : SL(2, ℂ)) {x : (Fin 4 → ℝ)} (hx : x ∈ timelike) :
    formInner (congrCLM g x) (congrCLM g x) = formInner x x := by
  rw [congrCLM_apply, congrMatrix_mulVec_timelike g hx, formInner_smul_smul,
    formInner_lorentzPoint, dist_self, Real.cosh_zero, mul_one,
    Real.mul_self_sqrt (formInner_self_pos hx).le]

/-- Congruence keeps the products. -/
theorem formInner_congrCLM_congrCLM (g : SL(2, ℂ)) {x y : (Fin 4 → ℝ)} (hx : x ∈ timelike)
    (hy : y ∈ timelike) : formInner (congrCLM g x) (congrCLM g y) = formInner x y := by
  rw [formInner_eq_cosh (congrCLM_mem g hx) (congrCLM_mem g hy), formInner_congrCLM g hx,
    formInner_congrCLM g hy, rayPoint_congrCLM g hx, rayPoint_congrCLM g hy, dist_smul,
    ← formInner_eq_cosh hx hy]

/-- Congruence by a matrix of determinant one has determinant one. -/
theorem det_congrMatrix (g : SL(2, ℂ)) : (congrMatrix g).det = 1 := by
  let w : Fin 4 → Fin 4 → ℝ := ![![1, 1, 0, 0], ![2, 1, 0, 0], ![2, 2, 1, 0], ![2, 2, 0, 1]]
  have hw : ∀ k, w k ∈ timelike := fun k => by
    fin_cases k <;> simp [w, timelike] <;> norm_num
  have hdet : (Matrix.of w).det ≠ 0 := by
    simp [w, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  have hgram : formGram (fun k => congrCLM g (w k)) = formGram w := by
    ext k l
    exact formInner_congrCLM_congrCLM g (hw k) (hw l)
  have h := det_formGram (fun k => congrCLM g (w k))
  rw [hgram, det_formGram] at h
  have hmul : Matrix.of (fun k => congrCLM g (w k)) = Matrix.of w * (congrMatrix g)ᵀ := by
    ext k l
    simp [congrCLM_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hmul, Matrix.det_mul, Matrix.det_transpose, mul_pow] at h
  have h1 : (congrMatrix g).det ^ 2 = 1 :=
    mul_left_cancel₀ (pow_ne_zero 2 hdet) (by linarith)
  exact (pow_eq_one_iff_of_nonneg (det_congrMatrix_pos g).le two_ne_zero).1 h1

/-- The determinant of congruence as a linear map. -/
theorem det_congrCLM (g : SL(2, ℂ)) : (congrCLM g).det = 1 := by
  rw [congrCLM, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
    LinearMap.det_toLin', det_congrMatrix]

/-- Congruence depends continuously on the matrix. -/
theorem continuous_congrCLM : Continuous congrCLM := by
  refine continuous_clm_apply.2 fun x => continuous_pi fun k => ?_
  simp only [congrCLM_apply, congrMatrix_mulVec]
  have hM : Continuous fun g : SL(2, ℂ) =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) * coordForm x * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
    (continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val.matrix_conjTranspose
  fin_cases k <;> simp [formCoords] <;> fun_prop

/-- The lift is homogeneous. -/
theorem coneLift_smul (f : UpperHalfSpace3 → UpperHalfSpace3) {x : (Fin 4 → ℝ)} (hx : x ∈ timelike)
    {c : ℝ}
    (hc : 0 < c) : coneLift f (c • x) = c • coneLift f x := by
  conv_lhs => rw [eq_smul_lorentzPoint hx, smul_smul]
  rw [coneLift_smul_lorentzPoint f (mul_pos hc (Real.sqrt_pos.2 (formInner_self_pos hx))),
    coneLift, smul_smul]

/-- The derivative of the lift in the direction of the form is the value. -/
theorem fderiv_coneLift_self {f : UpperHalfSpace3 → UpperHalfSpace3} {x : (Fin 4 → ℝ)}
    (hx : x ∈ timelike) (hf : DifferentiableAt ℝ (coneLift f) x) :
    fderiv ℝ (coneLift f) x x = coneLift f x := by
  have hd : HasFDerivAt (coneLift f) (fderiv ℝ (coneLift f) x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact hf.hasFDerivAt
  have h1 : HasDerivAt (fun c : ℝ => coneLift f (c • x)) (fderiv ℝ (coneLift f) x x) 1 := by
    have h := hd.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x)
    simp only [id_eq, Function.comp_def, one_smul] at h
    exact h
  have h2 : HasDerivAt (fun c : ℝ => coneLift f (c • x)) (coneLift f x) 1 := by
    have h := ((hasDerivAt_id (1 : ℝ)).smul_const (coneLift f x))
    refine (h.congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [Ioi_mem_nhds one_pos] with c hc
    exact coneLift_smul f hx hc
  exact h1.unique h2

/-- A map read in frames at the source and at the target. -/
def inFrames (f : UpperHalfSpace3 → UpperHalfSpace3) (g h : SL(2, ℂ)) :
    UpperHalfSpace3 → UpperHalfSpace3 :=
  fun p => h⁻¹ • f (g • p)

/-- The lift of a map read in frames. -/
theorem coneLift_inFrames (f : UpperHalfSpace3 → UpperHalfSpace3) (g h : SL(2, ℂ)) {x : (Fin 4 → ℝ)}
    (hx : x ∈ timelike) :
    coneLift (inFrames f g h) x = congrCLM h⁻¹ (coneLift f (congrCLM g x)) := by
  have hgx := congrCLM_mem g hx
  rw [coneLift, coneLift, formInner_congrCLM g hx, rayPoint_congrCLM g hx, map_smul,
    congrCLM_apply, ← lorentzPoint_smul, inFrames]

/-- The derivative of the lift read in frames. -/
theorem hasFDerivAt_coneLift_inFrames {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hf : ContDiffOn ℝ ∞ (coneLift f) timelike) (g h : SL(2, ℂ)) {x : (Fin 4 → ℝ)} (hx : x ∈
        timelike) :
    HasFDerivAt (coneLift (inFrames f g h))
      ((congrCLM h⁻¹).comp ((fderiv ℝ (coneLift f) (congrCLM g x)).comp (congrCLM g))) x := by
  have hd := ((hf.differentiableOn (by simp)).differentiableAt
    (isOpen_timelike.mem_nhds (congrCLM_mem g hx))).hasFDerivAt
  refine ((congrCLM h⁻¹).hasFDerivAt.comp x (hd.comp x (congrCLM g).hasFDerivAt)
    ).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_timelike.mem_nhds hx] with y hy
  exact coneLift_inFrames f g h hy

/-- The lift read in frames has the determinant of the lift. -/
theorem det_fderiv_coneLift_inFrames {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hf : ContDiffOn ℝ ∞ (coneLift f) timelike) (g h : SL(2, ℂ)) {x : (Fin 4 → ℝ)} (hx : x ∈
        timelike) :
    (fderiv ℝ (coneLift (inFrames f g h)) x).det =
      (fderiv ℝ (coneLift f) (congrCLM g x)).det := by
  rw [(hasFDerivAt_coneLift_inFrames hf g h hx).fderiv]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  have e : ∀ a : SL(2, ℂ), LinearMap.det (congrCLM a : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = 1 :=
      det_congrCLM
  rw [e, e, one_mul, mul_one]

/-- For frames in a compact set the derivative near the form of `(0, 1)` is bounded. -/
theorem exists_fderiv_inFrames_le {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hf : ContDiffOn ℝ ∞ (coneLift f) timelike) {S : Set (SL(2, ℂ) × SL(2, ℂ))} (hS : IsCompact S)
    {B : Set (Fin 4 → ℝ)} (hB : IsCompact B) (hBt : B ⊆ timelike) :
    ∃ L : ℝ, ∀ q ∈ S, ∀ x ∈ B, ‖fderiv ℝ (coneLift (inFrames f q.1 q.2)) x‖ ≤ L := by
  set Φ : (SL(2, ℂ) × SL(2, ℂ)) × (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := fun z =>
    (congrCLM z.1.2⁻¹).comp ((fderiv ℝ (coneLift f) (congrCLM z.1.1 z.2)).comp (congrCLM z.1.1))
  have hg : Continuous fun z : (SL(2, ℂ) × SL(2, ℂ)) × (Fin 4 → ℝ) => congrCLM z.1.1 :=
    continuous_congrCLM.comp (continuous_fst.comp continuous_fst)
  have hh : Continuous fun z : (SL(2, ℂ) × SL(2, ℂ)) × (Fin 4 → ℝ) => congrCLM z.1.2⁻¹ :=
    continuous_congrCLM.comp (continuous_snd.comp continuous_fst).inv
  have hx : Continuous fun z : (SL(2, ℂ) × SL(2, ℂ)) × (Fin 4 → ℝ) => congrCLM z.1.1 z.2 :=
    hg.clm_apply continuous_snd
  have hΦ : ContinuousOn Φ (S ×ˢ B) :=
    hh.continuousOn.clm_comp (((hf.continuousOn_fderiv_of_isOpen isOpen_timelike (by simp)).comp
      hx.continuousOn fun z hz => congrCLM_mem _ (hBt hz.2)).clm_comp hg.continuousOn)
  obtain ⟨L, hL⟩ := (hS.prod hB).exists_bound_of_continuousOn hΦ
  exact ⟨L, fun q hq x hx =>
    (hasFDerivAt_coneLift_inFrames hf q.1 q.2 (hBt hx)).fderiv ▸ hL (q, x) ⟨hq, hx⟩⟩

end Canon.UpperHalfSpace3

end
