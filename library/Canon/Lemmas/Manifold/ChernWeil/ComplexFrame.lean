/-
The form of a connection in a complex frame of a real vector bundle.
-/
import Canon.Lemmas.Gauge.ConnectionGluing
import Canon.Lemmas.Manifold.ChernWeil.MatrixForms

/-!
# Connections in complex frames

Let `Z` be a real vector bundle of rank `n` with a connection whose forms have trace zero, and let
the complexification of `Z` have, along a smooth map `j`, a frame of determinant one.  The form of
the connection in this frame is a connection on the trivial bundle with the group `SL(n, ℂ)`.

## Main definitions

* `ChernWeil.IsComplexFrame`: a frame of the complexification.

## Main results

* `ChernWeil.FrameForms.exists_connection_of_frame`: the connection in the frame and its curvature.
-/

open Bundle Module Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*}
  {Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin n)) ι}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {B : Type*} [TopologicalSpace B] [ChartedSpace H' B]

/-- A smooth frame, of determinant one, of the complexification of `Z` along a map `j`: the matrices
of its coordinates in the frames of `Z`. -/
structure IsComplexFrame (J : ModelWithCorners ℝ E' H')
    (Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin n)) ι) (j : B → M)
    (T : ι → B → Matrix (Fin n) (Fin n) ℂ) : Prop where
  /-- The coordinates are smooth. -/
  contMDiffAt : ∀ i y, j y ∈ Z.baseSet i →
    ContMDiffAt J 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ (T i) y
  /-- The determinant is one. -/
  det_eq_one : ∀ i y, j y ∈ Z.baseSet i → (T i y).det = 1
  /-- The coordinates change with the frame of `Z`. -/
  eq_mul : ∀ i k y, j y ∈ Z.baseSet i ∩ Z.baseSet k →
    T k y = complexMatrix n (Z.coordChange i k (j y)) * T i y

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {J₁ : ModelWithCorners ℝ E₁ H₁} {B₁ : Type*} [TopologicalSpace B₁] [ChartedSpace H₁ B₁]
  {φ : B₁ → B}

omit [IsManifold I ∞ M] in
/-- The restriction of a complex frame along a map. -/
theorem IsComplexFrame.comp {j : B → M} {T : ι → B → Matrix (Fin n) (Fin n) ℂ}
    (hT : IsComplexFrame J Z j T) (hφ : ContMDiff J₁ J ∞ φ) :
    IsComplexFrame J₁ Z (fun y => j (φ y)) fun i y => T i (φ y) where
  contMDiffAt i y hi := (hT.contMDiffAt i (φ y) hi).comp y (hφ y)
  det_eq_one i y hi := hT.det_eq_one i (φ y) hi
  eq_mul i k y hy := hT.eq_mul i k (φ y) hy

namespace FrameForms

variable (A : FrameForms I Z) {j : B → M} {T : ι → B → Matrix (Fin n) (Fin n) ℂ}

/-- The form of the connection in a complex frame, read in the frame `i`. -/
def complexFrameForm (j : B → M) (T : ι → B → Matrix (Fin n) (Fin n) ℂ) (i : ι) (y : B)
    (v : TangentSpace J y) : Matrix (Fin n) (Fin n) ℂ :=
  (T i y).adjugate * (complexMatrix n (A.form i (j y) (mfderiv J I j y v)) * T i y +
    mvfderiv J (T i) y v)

/-- The form of a connection in the restriction of a frame. -/
theorem complexFrameForm_comp (hj : ContMDiff J I ∞ j) (hT : IsComplexFrame J Z j T)
    (hφ : ContMDiff J₁ J ∞ φ) {i : ι} {y : B₁} (hi : j (φ y) ∈ Z.baseSet i)
    (v : TangentSpace J₁ y) :
    A.complexFrameForm (fun y => j (φ y)) (fun i y => T i (φ y)) i y v =
      A.complexFrameForm j T i (φ y) (mfderiv J₁ J φ y v) := by
  have hφ' := (hφ y).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp y ((hj (φ y)).mdifferentiableAt (by simp)) hφ'
  have h2 := mfderiv_comp y ((hT.contMDiffAt i (φ y) hi).mdifferentiableAt (by simp)) hφ'
  exact congrArg₂ (fun a b => (T i (φ y)).adjugate *
    (complexMatrix n (A.form i (j (φ y)) a) * T i (φ y) + b)) (congrArg (fun L => L v) h1)
      (congrArg (fun L => L v) h2)

/-- The form does not depend on the frame `i`. -/
theorem complexFrameForm_eq [Z.IsContMDiff I ∞] (hj : ContMDiff J I ∞ j)
    (hT : IsComplexFrame J Z j T) {i k : ι} {y : B}
    (hi : j y ∈ Z.baseSet i) (hk : j y ∈ Z.baseSet k) (v : TangentSpace J y) :
    A.complexFrameForm j T k y v = A.complexFrameForm j T i y v := by
  have hO : IsOpen (j ⁻¹' (Z.baseSet i ∩ Z.baseSet k)) :=
    ((Z.isOpen_baseSet i).inter (Z.isOpen_baseSet k)).preimage hj.continuous
  let g (y : B) : Matrix (Fin n) (Fin n) ℂ := complexMatrix n (Z.coordChange i k (j y))
  have h1 : T k =ᶠ[𝓝 y] fun y => g y * T i y := by
    filter_upwards [hO.mem_nhds ⟨hi, hk⟩] with y hy using hT.eq_mul i k y hy
  have hC : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (Z.coordChange i k) (j y) := ((Z.contMDiffOn_coordChange I i k).contMDiffAt
    (((Z.isOpen_baseSet i).inter (Z.isOpen_baseSet k)).mem_nhds ⟨hi, hk⟩)).mdifferentiableAt
      (n := ∞) (by simp)
  have hj' : MDifferentiableAt J I j y := (hj y).mdifferentiableAt (by simp)
  have hg : HasMFDerivAt J 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g y
      ((complexMatrixCLM n).comp ((mvfderiv I (Z.coordChange i k) (j y)).comp
        (mfderiv J I j y))) :=
    ((complexMatrixCLM n).hasFDerivAt.hasMFDerivAt.comp (j y) hC.hasMFDerivAt).comp y
      hj'.hasMFDerivAt
  have h2 : mvfderiv J (T k) y v = complexMatrix n (mvfderiv I (Z.coordChange i k) (j y)
      (mfderiv J I j y v)) * T i y + g y * mvfderiv J (T i) y v := by
    have h3 := hg.mul' ((hT.contMDiffAt i y hi).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (congrArg (fun L => L v) (h1.mfderiv_eq.trans h3.mfderiv)).trans (add_comm _ _)
  have h4 : complexMatrix n (A.form k (j y) (mfderiv J I j y v)) * g y =
      g y * complexMatrix n (A.form i (j y) (mfderiv J I j y v)) -
        complexMatrix n (mvfderiv I (Z.coordChange i k) (j y) (mfderiv J I j y v)) := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact congrArg _ (ContinuousLinearMap.ext (A.form_coordChange i k (j y) ⟨hi, hk⟩ _))
  have h5 : (g y).adjugate * g y = 1 := by
    have h := congrArg Matrix.det (hT.eq_mul i k y ⟨hi, hk⟩)
    rw [Matrix.det_mul, hT.det_eq_one i y hi, hT.det_eq_one k y hk, mul_one] at h
    rw [Matrix.adjugate_mul, ← h, one_smul]
  rw [complexFrameForm, complexFrameForm, h2, hT.eq_mul i k y ⟨hi, hk⟩, Matrix.adjugate_mul_distrib]
  linear_combination (norm := noncomm_ring) (T i y).adjugate * (g y).adjugate * h4 * T i y +
    (T i y).adjugate * h5 * (complexMatrix n (A.form i (j y) (mfderiv J I j y v)) * T i y +
      mvfderiv J (T i) y v)

variable [FiniteDimensional ℝ E] [IsManifold J ∞ B]

/-- The form in a real frame, pulled back along a map to its domain, as a connection. -/
def frameConnection (htr : ∀ i, ∀ x ∈ Z.baseSet i, ∀ v : TangentSpace I x,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (A.form i x v) = 0)
    (hj : ContMDiff J I ∞ j) {i : ι} (hi : ∀ y, j y ∈ Z.baseSet i) :
    Gauge.Connection J B (Gauge.specialLinearMker n) where
  toFun := Manifold.pullback J I j (A.matrixForm i)
  smooth' := Manifold.isSmoothForm_of_forall_contDiffWithinAt fun y =>
    Manifold.contDiffWithinAt_formInChart_pullback (.of_forall hj)
      (A.contDiffWithinAt_matrixForm (hi y))
  mem_lieAlgebra' y v := by
    rw [Gauge.mem_lieAlgebra_mker_det_iff]
    refine (trace_complexMatrix (A.form i (j y) (mfderiv J I j y (v 0)))).trans ?_
    rw [htr i _ (hi y), Complex.ofReal_zero]

variable [Z.IsContMDiff I ∞]
  {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (Z.Fiber x →L[ℝ] Z.Fiber x)}

/-- The curvature of this connection. -/
theorem curvature_frameConnection (htr : ∀ i, ∀ x ∈ Z.baseSet i, ∀ v : TangentSpace I x,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (A.form i x v) = 0)
    (hj : ContMDiff J I ∞ j) {i : ι} (hi : ∀ y, j y ∈ Z.baseSet i)
    (hK : IsCurvature A.connection K) (y : B) (u v : TangentSpace J y) :
    (A.frameConnection htr hj hi).curvature y ![u, v] =
      complexMatrix n (endInFrame i (K (j y) ![mfderiv J I j y u, mfderiv J I j y v])) := by
  have h1 := congrArg (fun θ : TangentSpace J y [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ =>
    θ ![u, v]) (Manifold.extDeriv_pullback_apply (.of_forall hj)
      ((A.contDiffWithinAt_matrixForm (hi y)).differentiableWithinAt (by simp)))
  have h2 (f : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
      Manifold.pullback J I j f y ![u, v] = f (j y) ![mfderiv J I j y u, mfderiv J I j y v] :=
    congrArg (f (j y)) (funext fun i => by fin_cases i <;> rfl)
  rw [Gauge.Connection.curvature_apply_pair]
  refine Eq.trans (congrArg (· + _) (h1.trans (h2 _))) ?_
  exact A.curvature_matrixForm hK (hi y) _ _

/-- **The form of a connection in a complex frame** is a connection for `SL(n, ℂ)`, with the
curvature read in the frame. -/
theorem exists_connection_of_frame (htr : ∀ i, ∀ x ∈ Z.baseSet i, ∀ v : TangentSpace I x,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (A.form i x v) = 0)
    (hj : ContMDiff J I ∞ j) (hT : IsComplexFrame J Z j T) (hK : IsCurvature A.connection K) :
    ∃ θ : Gauge.Connection J B (Gauge.specialLinearMker n), ∀ i y, j y ∈ Z.baseSet i →
      (∀ v : TangentSpace J y, θ y ![v] = A.complexFrameForm j T i y v) ∧
      ∀ u v : TangentSpace J y, θ.curvature y ![u, v] = (T i y).adjugate *
        complexMatrix n (endInFrame i (K (j y) ![mfderiv J I j y u, mfderiv J I j y v])) *
          T i y := by
  let W (i : ι) : Opens B := ⟨j ⁻¹' Z.baseSet i, (Z.isOpen_baseSet i).preimage hj.continuous⟩
  have hjW (i : ι) : ContMDiff J I ∞ fun y : W i => j y := hj.comp contMDiff_subtype_val
  let g (i : ι) : Gauge.GaugeTransformation J (W i) (Gauge.specialLinearMker n) :=
    .ofDet (fun y => T i y)
      (fun y => (hT.contMDiffAt i y y.2).comp y contMDiff_subtype_val.contMDiffAt)
      fun y => hT.det_eq_one i y y.2
  let θ (i : ι) := (g i).act (A.frameConnection htr (hjW i) fun y => y.2)
  have hW (i : ι) (y : W i) : mfderiv J J (Subtype.val : W i → B) y = ContinuousLinearMap.id ℝ E' :=
    Manifold.mfderiv_opens_subtype_val (W i) y
  have h1 (i : ι) (y : W i) (v : E') :
      mfderiv J I (fun y : W i => j y) y v = mfderiv J I j y.1 v := by
    have h := mfderiv_comp y ((hj y.1).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := J) (n := ∞) (U := W i) y).mdifferentiableAt (by simp))
    rw [hW] at h
    exact congrArg (fun L => L v) h
  have hθ (i : ι) (y : W i) (v : E') : θ i y ![v] = A.complexFrameForm (J := J) j T i y.1 v := by
    have h2 : mfderiv J 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (fun y : W i => T i y) y v =
        mvfderiv J (T i) y.1 v := by
      have h := mfderiv_comp y ((hT.contMDiffAt i y.1 y.2).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (I := J) (n := ∞) (U := W i) y).mdifferentiableAt (by simp))
      rw [hW] at h
      exact congrArg (fun L => L v) h
    exact ((g i).act_apply _ y v).trans (congrArg₂ (fun a b => (T i y).adjugate *
      (complexMatrix n (A.form i (j y) a) * T i y + b)) (h1 i y v)
        (((g i).differentialForm_apply y v).trans h2))
  obtain ⟨Θ, hΘ⟩ := Gauge.exists_connection_of_cover W (fun y => ⟨_, Z.mem_baseSet_at (j y)⟩) θ
    fun i k y hi hk v => by
      rw [hθ, hθ]
      exact A.complexFrameForm_eq hj hT hk hi v
  refine ⟨Θ, fun i y hi => ⟨fun v => ?_, fun u v => ?_⟩⟩
  · have h := (Manifold.pullback_subtypeVal_apply (W i) Θ ⟨y, hi⟩).symm.trans
      (congrFun (hΘ i) ⟨y, hi⟩)
    exact (congrArg (fun f => f ![v]) h).trans (hθ i ⟨y, hi⟩ v)
  · refine (Gauge.Connection.curvature_of_pullback (hΘ i) ⟨y, hi⟩ u v).trans ?_
    refine (Gauge.Connection.curvature_act _ (g i) ⟨y, hi⟩ u v).trans ?_
    have h := (A.curvature_frameConnection htr (hjW i) (fun y => y.2) hK ⟨y, hi⟩ u v).trans
      (congrArg₂ (fun a b => complexMatrix n (endInFrame i (K (j y) ![a, b])))
        (h1 i ⟨y, hi⟩ u) (h1 i ⟨y, hi⟩ v))
    exact congrArg (fun a => (T i y).adjugate * a * T i y) h

end FrameForms

end ChernWeil

end
