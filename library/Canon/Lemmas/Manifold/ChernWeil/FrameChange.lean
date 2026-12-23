/-
The primitives of the first Pontryagin form in two complex frames.
-/
import Canon.Lemmas.Gauge.ChernSimons.GaugeChain
import Canon.Lemmas.Manifold.ChernWeil.CrossFrame

/-!
# The Chern–Simons forms of two complex frames

Two complex frames of determinant one of a real vector bundle differ by a map `g` to `SL(n, ℂ)`.
On three-cycles the Chern–Simons forms of a connection in the two frames differ by a third of the
cubic form of `g⁻¹ dg`.

## Main results

* `ChernWeil.IsComplexFrame.exists_eq_mul`: the map `g`.
* `ChernWeil.FrameForms.chainIntegral_csFormOf_of_frames`: the difference on three-cycles.
-/

open Bundle Module Set TopologicalSpace Filter Matrix
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {ι : Type*}
  {Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin n)) ι}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {B : Type*} [TopologicalSpace B] [ChartedSpace H' B] {j : B → M}
  {T T' : ι → B → Matrix (Fin n) (Fin n) ℂ}

namespace IsComplexFrame

/-- The matrices of a frame are invertible. -/
theorem mul_adjugate (hT : IsComplexFrame J Z j T) {i : ι} {y : B} (hi : j y ∈ Z.baseSet i) :
    T i y * (T i y).adjugate = 1 := by
  rw [Matrix.mul_adjugate, hT.det_eq_one i y hi, one_smul]

/-- The inverse matrices of a frame are smooth. -/
theorem contMDiffAt_adjugate (hj : Continuous j) (hT : IsComplexFrame J Z j T) {i : ι} {y : B}
    (hi : j y ∈ Z.baseSet i) :
    ContMDiffAt J 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ (fun y => (T i y).adjugate) y := by
  have h (y) (hi : j y ∈ Z.baseSet i) : (T i y).adjugate * T i y = 1 := by
    rw [Matrix.adjugate_mul, hT.det_eq_one i y hi, one_smul]
  refine ((contDiffAt_ringInverse ℝ ⟨T i y, (T i y).adjugate, hT.mul_adjugate hi,
    h y hi⟩).contMDiffAt.comp y (hT.contMDiffAt i y hi)).congr_of_eventuallyEq ?_
  filter_upwards [((Z.isOpen_baseSet i).preimage hj).mem_nhds hi] with y hy
  exact (Ring.inverse_unit ⟨T i y, (T i y).adjugate, hT.mul_adjugate hy, h y hy⟩).symm

/-- The inverse matrices of a frame change with the frames of the bundle. -/
theorem adjugate_mul_coordChange (hT : IsComplexFrame J Z j T) {i k : ι} {y : B}
    (hi : j y ∈ Z.baseSet i) (hk : j y ∈ Z.baseSet k) :
    (T k y).adjugate * complexMatrix n (Z.coordChange i k (j y)) = (T i y).adjugate := by
  have h : (T k y).adjugate * T k y = 1 := by
    rw [Matrix.adjugate_mul, hT.det_eq_one k y hk, one_smul]
  rw [hT.eq_mul i k y ⟨hi, hk⟩, ← mul_assoc] at h
  rw [← mul_one (_ * _), ← hT.mul_adjugate hi, ← mul_assoc, hT.eq_mul i k y ⟨hi, hk⟩, h, one_mul]

/-- The constant combinations of a frame are sections. -/
theorem isComplexSection_mulVec (hT : IsComplexFrame J Z j T) (w : Fin n → ℂ) :
    IsComplexSection J Z j fun i y => T i y *ᵥ w where
  contMDiffAt i y hi := by
    let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
      { toFun := (· *ᵥ w)
        map_add' := fun Y Y' => add_mulVec Y Y' w
        map_smul' := fun c Y => smul_mulVec c Y w }
    exact L.contDiff.contMDiff.contMDiffAt.comp y (hT.contMDiffAt i y hi)
  eq_mulVec i k y hy := by
    rw [hT.eq_mul i k y hy, mulVec_mulVec]

/-- **The coefficients of a section** in a complex frame. -/
theorem exists_eq_mulVec (hj : Continuous j) (hT : IsComplexFrame J Z j T) {s : ι → B → Fin n → ℂ}
    (hs : IsComplexSection J Z j s) : ∃ c : B → Fin n → ℂ, ContMDiff J 𝓘(ℝ, Fin n → ℂ) ∞ c ∧
      ∀ i y, j y ∈ Z.baseSet i → s i y = T i y *ᵥ c y := by
  have h (i y) (hi : j y ∈ Z.baseSet i) : (T (Z.indexAt (j y)) y).adjugate *ᵥ
      s (Z.indexAt (j y)) y = (T i y).adjugate *ᵥ s i y := by
    rw [hs.eq_mulVec i _ y ⟨hi, Z.mem_baseSet_at _⟩, Matrix.mulVec_mulVec,
      hT.adjugate_mul_coordChange hi (Z.mem_baseSet_at _)]
  refine ⟨fun y => (T (Z.indexAt (j y)) y).adjugate *ᵥ s (Z.indexAt (j y)) y, fun y => ?_,
    fun i y hi => ?_⟩
  · have hi := Z.mem_baseSet_at (j y)
    have h1 : ContMDiffAt J 𝓘(ℝ, Fin n → ℂ) ∞
        (fun y' => (T (Z.indexAt (j y)) y').adjugate *ᵥ s (Z.indexAt (j y)) y') y := by
      refine contMDiffAt_pi_space.2 fun a => ?_
      change ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun y' => ∑ b, (T (Z.indexAt (j y)) y').adjugate a b *
        s (Z.indexAt (j y)) y' b) y
      refine ContMDiffAt.sum fun b _ => ?_
      have h2 : ContDiff ℝ ∞ fun Y : Matrix (Fin n) (Fin n) ℂ => Y a b :=
        (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff
      exact (contDiff_mul (𝕜 := ℝ) (n := ∞)).contMDiff.contMDiffAt.comp y
        ((h2.contMDiff.contMDiffAt.comp y (hT.contMDiffAt_adjugate hj hi)).prodMk_space
          (contMDiffAt_pi_space.1 (hs.contMDiffAt _ y hi) b))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [((Z.isOpen_baseSet _).preimage hj).mem_nhds hi] with y' hy' using h _ y' hy'
  · beta_reduce
    rw [h i y hi, Matrix.mulVec_mulVec, hT.mul_adjugate hi, Matrix.one_mulVec]

/-- **Two complex frames** of determinant one differ by a map to `SL(n, ℂ)`. -/
theorem exists_eq_mul [IsManifold J ∞ B] (hj : Continuous j) (hT : IsComplexFrame J Z j T)
    (hT' : IsComplexFrame J Z j T') :
    ∃ g : Gauge.GaugeTransformation J B (Gauge.specialLinearMker n),
      ∀ i y, j y ∈ Z.baseSet i → T i y = T' i y * g y := by
  have h (i y) (hi : j y ∈ Z.baseSet i) :
      (T' (Z.indexAt (j y)) y).adjugate * T (Z.indexAt (j y)) y = (T' i y).adjugate * T i y := by
    rw [hT.eq_mul i _ y ⟨hi, Z.mem_baseSet_at _⟩, ← mul_assoc,
      hT'.adjugate_mul_coordChange hi (Z.mem_baseSet_at _)]
  refine ⟨.ofDet (fun y => (T' (Z.indexAt (j y)) y).adjugate * T (Z.indexAt (j y)) y)
    (fun y => ?_) fun y => ?_, fun i y hi => ?_⟩
  · have hi := Z.mem_baseSet_at (j y)
    refine ((contDiff_mul (𝕜 := ℝ) (n := ∞)).contMDiff.contMDiffAt.comp y
      ((hT'.contMDiffAt_adjugate hj hi).prodMk_space (hT.contMDiffAt _ y hi))).congr_of_eventuallyEq
        ?_
    filter_upwards [((Z.isOpen_baseSet _).preimage hj).mem_nhds hi] with y' hy' using h _ y' hy'
  · rw [Matrix.det_mul, Matrix.det_adjugate, hT'.det_eq_one _ y (Z.mem_baseSet_at _),
      hT.det_eq_one _ y (Z.mem_baseSet_at _), one_pow, one_mul]
  · exact (by rw [h i y hi, ← mul_assoc, hT'.mul_adjugate hi, one_mul] : T i y = T' i y *
      ((T' (Z.indexAt (j y)) y).adjugate * T (Z.indexAt (j y)) y))

end IsComplexFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold J ∞ B]

namespace FrameForms

variable (A : FrameForms I Z) {θ θ' : Gauge.Connection J B (Gauge.specialLinearMker n)}
  {g : Gauge.GaugeTransformation J B (Gauge.specialLinearMker n)}

/-- The forms of a connection in two frames. -/
theorem eq_act_of_frames (hj : Continuous j) (hT' : IsComplexFrame J Z j T')
    (hθ : ∀ i y, j y ∈ Z.baseSet i → ∀ v : TangentSpace J y,
      θ y ![v] = A.complexFrameForm j T i y v)
    (hθ' : ∀ i y, j y ∈ Z.baseSet i → ∀ v : TangentSpace J y,
      θ' y ![v] = A.complexFrameForm j T' i y v)
    (hg : ∀ i y, j y ∈ Z.baseSet i → T i y = T' i y * g y) : θ = g.act θ' := by
  have h : θ.toFun = (g.act θ').toFun := by
    funext y
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0] := funext fun k => by fin_cases k; rfl
    rw [hv]
    set i := Z.indexAt (j y)
    have hi : j y ∈ Z.baseSet i := Z.mem_baseSet_at _
    have h1 : T i =ᶠ[𝓝 y] fun y => T' i y * g y := by
      filter_upwards [((Z.isOpen_baseSet i).preimage hj).mem_nhds hi] with y hy using hg i y hy
    have h2 : mvfderiv J (T i) y (v 0) =
        T' i y * g.differentialForm y ![v 0] + mvfderiv J (T' i) y (v 0) * g y := by
      have h3 := ((hT'.contMDiffAt i y hi).mdifferentiableAt (by simp)).hasMFDerivAt.mul'
        (g.smooth'.mdifferentiableAt (by simp) (x := y)).hasMFDerivAt
      rw [g.differentialForm_apply]
      exact congrArg (fun L => L (v 0)) (h1.mfderiv_eq.trans h3.mfderiv)
    have h3 : (T' i y).adjugate * T' i y = 1 := by
      rw [Matrix.adjugate_mul, hT'.det_eq_one i y hi, one_smul]
    refine (hθ i y hi (v 0)).trans (Eq.trans ?_ (g.act_apply θ' y (v 0)).symm)
    rw [hθ' i y hi, complexFrameForm, complexFrameForm, h2, hg i y hi, Matrix.adjugate_mul_distrib]
    linear_combination (norm := noncomm_ring)
      (g y).adjugate * h3 * g.differentialForm y ![v 0]
  generalize g.act θ' = θ'' at h
  obtain ⟨a, _, _⟩ := θ
  obtain ⟨b, _, _⟩ := θ''
  obtain rfl : a = b := h
  rfl

/-- The form of a connection in a frame, pulled back along a map. -/
theorem comap_apply_of_frame (hj : ContMDiff J I ∞ j) (hT : IsComplexFrame J Z j T)
    (hθ : ∀ i y, j y ∈ Z.baseSet i → ∀ v : TangentSpace J y,
      θ y ![v] = A.complexFrameForm j T i y v)
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
    {J₁ : ModelWithCorners ℝ E₁ H₁} {B₁ : Type*} [TopologicalSpace B₁] [ChartedSpace H₁ B₁]
    [IsManifold J₁ ∞ B₁] {φ : B₁ → B} (hφ : ContMDiff J₁ J ∞ φ) (i : ι) (y : B₁)
    (hi : j (φ y) ∈ Z.baseSet i) (v : TangentSpace J₁ y) : θ.comap hφ y ![v] =
      A.complexFrameForm (fun y => j (φ y)) (fun i y => T i (φ y)) i y v := by
  rw [A.complexFrameForm_comp hj hT hφ hi, ← hθ i _ hi]
  exact congrArg (θ (φ y)) (funext fun k => by fin_cases k; rfl)

/-- **The Chern–Simons forms in two frames** on three-cycles. -/
theorem chainIntegral_csFormOf_of_frames (hj : Continuous j) (hT' : IsComplexFrame J Z j T')
    (hθ : ∀ i y, j y ∈ Z.baseSet i → ∀ v : TangentSpace J y,
      θ y ![v] = A.complexFrameForm j T i y v)
    (hθ' : ∀ i y, j y ∈ Z.baseSet i → ∀ v : TangentSpace J y,
      θ' y ![v] = A.complexFrameForm j T' i y v)
    (hg : ∀ i y, j y ∈ Z.baseSet i → T i y = T' i y * g y)
    {z : Manifold.SmoothSimplex J B 3 →₀ ℤ} (hz : Manifold.chainBoundary 2 z = 0) (L : ℂ →L[ℝ] ℝ) :
    Manifold.chainIntegral J (θ.csFormOf (L.comp (Gauge.traceCLM n)) (2 / 3)) z =
      Manifold.chainIntegral J (θ'.csFormOf (L.comp (Gauge.traceCLM n)) (2 / 3)) z -
        1 / 3 * Manifold.chainIntegral J (Gauge.realCubicForm L g) z := by
  rw [A.eq_act_of_frames hj hT' hθ hθ' hg]
  exact Gauge.chainIntegral_csFormOf_act L θ' g hz

end FrameForms

end ChernWeil

end
