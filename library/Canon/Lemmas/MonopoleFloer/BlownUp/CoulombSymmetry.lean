/-
The constant gauge transformations act on the flows on the blow-up.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Rotation
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularKernel
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPoint
import Canon.Lemmas.MonopoleFloer.BlownUp.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Gauge

/-!
# The laws of the flows on the blow-up

The constant gauge transformations are an action of the circle by isometries, with which the
semilinear flows on the blow-up commute.  The maps of the flow in the different orders are those of
one vector field, so they are compatible with the inclusions.

## Main results

* `MonopoleFloer.coulombField_turn`: the vector field commutes with constant gauge transformations.
* `MonopoleFloer.IsCoulombFlow.isCircleAction`: the laws of the flow.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul direction_sq_add_sq_add_sq)
open SemilinearFlow (IsCircleAction rotate)
open FurtherProofs.InstantonKnot (IsDiagonal)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace SemilinearFlow

/-- An operator which keeps the eigenspaces of a diagonal operator commutes with it. -/
theorem isDiagonal_apply {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H} (hJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫)
    (h : ∀ j k, lam j * ⟪b j, J (b k)⟫ = lam k * ⟪b j, J (b k)⟫) {x p : H}
    (hx : IsDiagonal b lam x p) : IsDiagonal b lam (J x) (J p) := fun k => by
  have h1 (y : H) : ⟪b k, J y⟫ = -∑' j, ⟪J (b k), b j⟫ * ⟪b j, y⟫ := by
    rw [b.tsum_inner_mul_inner, hJ, neg_neg]
  rw [h1, h1, mul_neg, ← tsum_mul_left]
  refine congrArg _ (tsum_congr fun j => ?_)
  rw [hx j, real_inner_comm (b j)]
  linear_combination ⟪b j, x⟫ * h j k

end SemilinearFlow

namespace SpectralFlow.SolvableOperator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}
  {hT : SolvableOperator T}

/-- The order one is the order zero of the images. -/
theorem embed_one (v : S) : hT.embed 1 v = hT.embed 0 (T v) - hT.shiftConst • hT.embed 0 v := by
  rw [← map_smul, ← map_sub, embed_apply, pow_one, shiftEquiv_apply]
  rfl

/-- A map which acts in the orders zero and one commutes with the operator. -/
theorem apply_comm_of_embed {J : Completion S →L[ℝ] Completion S} {R : S → S}
    (hJ : ∀ v n, J (hT.embed n v) = hT.embed n (R v)) (v : S) : T (R v) = R (T v) := by
  have h := hJ v 1
  rw [embed_one, embed_one, map_sub, map_smul, hJ, hJ, sub_left_inj] at h
  exact (hT.embed_injective 0 h).symm

end SpectralFlow.SolvableOperator

namespace MonopoleFloer

/-- Complex multiplication in terms of multiplication by `i`. -/
theorem spinorSMul_eq (n : Fin 3 → ℝ) (z : ℂ) (ψ : ℍ[ℝ]) :
    spinorSMul n z ψ = z.re • ψ + z.im • spinorSMul n Complex.I ψ := by
  simp only [spinorSMul, Complex.I_re, Complex.I_im, sub_eq_add_neg, mul_add, mul_neg,
    Quaternion.mul_coe_eq_smul, zero_smul, zero_add, one_smul, smul_neg, mul_smul_comm]

/-- Multiplication by `i` twice. -/
theorem spinorSMul_I_I {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (ψ : ℍ[ℝ]) :
    spinorSMul n Complex.I (spinorSMul n Complex.I ψ) = -ψ := by
  rw [SeibergWitten.spinorSMul_spinorSMul hn, Complex.I_mul_I, spinorSMul_eq]
  simp

/-- Multiplication by `i` is skew. -/
theorem inner_spinorSMul_I {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (ψ φ : ℍ[ℝ]) :
    ⟪spinorSMul n Complex.I ψ, φ⟫ = -⟪ψ, spinorSMul n Complex.I φ⟫ := by
  rw [← inner_spinorSMul hn Complex.norm_I ψ, spinorSMul_I_I hn, inner_neg_right, neg_neg]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Field

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- A constant gauge transformation multiplies the spinor. -/
theorem gaugeField_const (z : ℂ) (x : Field Y) :
    gaugeField he u (fun _ => z) x = turnField he u (fun _ => z) x :=
  Prod.ext (funext fun y => funext fun k => by
    simp only [gaugeField, turnField, frameDeriv_fun_const]
    simp) rfl

/-- The points of a pair after a constant gauge transformation. -/
theorem pairPoint_turn [MeasurableSpace Y] [BorelSpace Y] (hu0 : ∀ x, u x ≠ 0) {z : ℂ}
    (hz : ‖z‖ = 1) (x : Field Y) : pairPoint e (turnField he u (fun _ => z) x) =
      (pairPoint e x).gauge (e := e) he u fun _ => z := by
  have hg : (fun _ : Y => z) ∈ gaugeGroup Y := ⟨contMDiff_const, fun _ => hz⟩
  have h := blowUp_gaugeField (he := he) hu0 hg x
  rw [gaugeField_const] at h
  refine BlownUp.ext ?_ ?_ ?_
  · exact (congrArg Prod.fst (gaugeField_const (he := he) (u := u) z
      ((pairPoint e x).form, (pairPoint e x).spinor))).symm
  · have h1 := congrArg (fun c : BlownUp Y => c.radius - 1) h
    exact h1
  · have h1 := congrArg BlownUp.spinor h
    exact h1

/-- **The vector field commutes with constant gauge transformations.** -/
theorem coulombField_turn [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {q : Field Y → Field Y}
    (hq : IsTame he u q) (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) {w : Extended Y} (hw : IsSmoothField w.2) :
    coulombField he u s q (w.1, turnField he u (fun _ => z) w.2) =
      ((coulombField he u s q w).1, turnField he u (fun _ => z) (coulombField he u s q w).2) := by
  have hg : (fun _ : Y => z) ∈ gaugeGroup Y := ⟨contMDiff_const, fun _ => hz⟩
  have hc : IsSmoothField ((pairPoint e w.2).form, (pairPoint e w.2).spinor) :=
    ⟨hw.1, ((√(∫ y, ‖w.2.2 y‖ ^ 2 ∂frameVolume e))⁻¹ •
      ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hw.2⟩
  have h := blownGradient_gauge (he := he) hu hu0 hq hg hc
  have h1 := orbitDirection_gaugeField (he := he) (g := fun _ => z) (x := w.2) hu0 w.1
  rw [gaugeField_const] at h1
  simp only [coulombField]
  rw [pairPoint_turn hu0 hz, h, h1]
  refine Prod.ext (funext fun y => ?_) (Prod.ext rfl (funext fun y => ?_))
  · simp [orbitAdjoint, turnField, spinorSMul]
  · simp only [turnField, Prod.snd_add, Pi.add_apply, Pi.smul_apply, SeibergWitten.spinorSMul_add,
      SeibergWitten.spinorSMul_smul]
    rfl

end Field

section Phase

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} (hu0 : ∀ x, u x ≠ 0)
  {P : FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair}
  (hP : ∀ v, ⇑(P v) =
    extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1))

include hP

/-- The values of the direction of the constant gauge transformations. -/
theorem phase_apply (v : FrameFields e.isFrame SpinorPair) (y : Y) : P v y =
    WithLp.toLp 2 (0, spinorSMul (direction e.isFrame u y) Complex.I (v y).snd) := by
  rw [hP, orbitDirection_one, extendedSection_apply]
  have h : SeibergWitten.imQ (0 : Fin 3 → ℝ) = 0 := by
    ext <;> simp [SeibergWitten.imQ]
  simp [h, extendedSection]

include hu0

/-- The direction of the constant gauge transformations, applied twice. -/
theorem phase_phase_apply (v : FrameFields e.isFrame SpinorPair) (y : Y) :
    P (P v) y = -WithLp.toLp 2 (0, (v y).snd) := by
  rw [phase_apply hP, phase_apply hP]
  change WithLp.toLp 2 ((0 : ℍ[ℝ]), spinorSMul _ _ (spinorSMul _ _ _)) = _
  rw [spinorSMul_I_I (direction_sq_add_sq_add_sq e.isFrame u (hu0 y)), ← WithLp.toLp_neg,
    Prod.neg_mk, neg_zero]

/-- The direction of the constant gauge transformations, applied three times. -/
theorem phase_phase_phase (v : FrameFields e.isFrame SpinorPair) : P (P (P v)) = -P v := by
  refine FrameFields.ext' (funext fun y => ?_)
  rw [phase_phase_apply hu0 hP, phase_apply hP]
  exact congrArg Neg.neg (phase_apply hP v y).symm

/-- The rotations are the constant gauge transformations. -/
theorem coe_add_phase (v : FrameFields e.isFrame SpinorPair) (θ : ℝ) :
    ⇑(v + Real.sin θ • P v + (1 - Real.cos θ) • P (P v)) =
      extendedSection ((extendedSection.symm ⇑v).1, turnField e.isFrame u
        (fun _ => Complex.exp (θ * Complex.I)) (extendedSection.symm ⇑v).2) := by
  refine funext fun y => ?_
  have h : v y = extendedSection (extendedSection.symm ⇑v) y := by
    rw [LinearEquiv.apply_symm_apply]
  rw [extendedSection_apply] at h
  simp only [FrameFields.coe_add, FrameFields.coe_smul, Pi.add_apply, Pi.smul_apply]
  rw [phase_phase_apply hu0 hP, phase_apply hP, extendedSection_apply, h]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp [turnField]
  · simp only [turnField]
    rw [spinorSMul_eq _ (Complex.exp _), Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    set φ := (extendedSection.symm ⇑v).2.2 y
    change φ + Real.sin θ • spinorSMul (direction e.isFrame u y) Complex.I φ +
      (1 - Real.cos θ) • -φ = Real.cos θ • φ +
        Real.sin θ • spinorSMul (direction e.isFrame u y) Complex.I φ
    module

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The direction of the constant gauge transformations is skew. -/
theorem inner_phase_left (v w : FrameFields e.isFrame SpinorPair) : ⟪P v, w⟫ = -⟪v, P w⟫ := by
  rw [FrameFields.inner_def, FrameFields.inner_def, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hn := direction_sq_add_sq_add_sq e.isFrame u (hu0 y)
  beta_reduce
  rw [phase_apply hP, phase_apply hP, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp [inner_spinorSMul_I hn]

end Phase

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}

namespace IsCoulombFlow

variable (h : IsCoulombFlow hT b lam J s q N)

include h

/-- The generator of the constant gauge transformations commutes with the inclusions. -/
theorem apply_inclusion (x : Completion (FrameFields e.isFrame SpinorPair)) :
    J (hT.inclusion x) = hT.inclusion (J x) := by
  choose R _ hJ using h.exists_phase
  exact congrArg (· x) (SolvableOperator.ext_embed (hT := hT) (m := 1)
    (f := J.comp hT.inclusion) (f' := hT.inclusion.comp J) fun v => by
      simp only [ContinuousLinearMap.comp_apply, hJ, hT.inclusion_embed])

/-- The maps of a flow are continuous off the zeros of the generator. -/
theorem continuousOn (n : ℕ) (ε : P) : ContinuousOn (N n ε) {x | J x ≠ 0} :=
  (h.contDiffOn n).continuousOn.comp (f := fun x => (ε, x)) (by fun_prop)
    fun _ hx => ⟨mem_univ ε, hx⟩

/-- Two maps agree off the zeros of the generator if they do so on the smooth sections whose spinor
is not zero. -/
theorem eqOn {m : ℕ} {f g : Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair)} (hf : ContinuousOn f {x | J x ≠ 0})
    (hg : ContinuousOn g {x | J x ≠ 0})
    (hfg : ∀ v : FrameFields e.isFrame SpinorPair, (extendedSection.symm ⇑v).2.2 ≠ 0 →
      f (hT.embed m v) = g (hT.embed m v)) : EqOn f g {x | J x ≠ 0} := by
  have hU : IsOpen {x | J x ≠ 0} := isOpen_ne_fun J.continuous continuous_const
  refine EqOn.of_subset_closure (s := {x | J x ≠ 0} ∩ range (hT.embed m)) ?_ hf hg inter_subset_left
    ((hT.denseRange_embed m).open_subset_closure_inter hU)
  rintro _ ⟨hv, v, rfl⟩
  refine hfg v fun h0 => hv ?_
  obtain ⟨w, hw, hJ⟩ := h.exists_phase v
  rw [hJ, show w = 0 from FrameFields.ext' (hw.trans ?_), map_zero]
  rw [orbitDirection_one, h0]
  have h1 : ((0, 0, fun y => spinorSMul (direction e.isFrame u y) Complex.I ((0 : Y → ℍ[ℝ]) y)) :
      Extended Y) = 0 := by
    ext <;> simp [spinorSMul]
  exact (congrArg extendedSection h1).trans (map_zero _)

/-- The maps of a flow are compatible with the inclusions. -/
theorem inclusion_apply (n : ℕ) (ε : P) {x : Completion (FrameFields e.isFrame SpinorPair)}
    (hx : J x ≠ 0) : hT.inclusion (N (n + 1) ε x) = N n ε (hT.inclusion x) := by
  have h0 (x : Completion (FrameFields e.isFrame SpinorPair)) (hx : J x ≠ 0) :
      J (hT.inclusion x) ≠ 0 := by
    rw [h.apply_inclusion]
    exact (map_ne_zero_iff _ (by simpa using hT.injective_inclusion_pow 1)).2 hx
  refine h.eqOn (m := n + 3) (hT.inclusion.continuous.comp_continuousOn (h.continuousOn _ _))
    ((h.continuousOn n ε).comp hT.inclusion.continuous.continuousOn h0) (fun v hv => ?_) hx
  obtain ⟨w, -, hw⟩ := h.exists_value ε v hv
  change hT.inclusion (N (n + 1) ε (hT.embed (n + 1 + 2) v)) =
    N n ε (hT.inclusion (hT.embed (n + 2 + 1) v))
  rw [hw, hT.inclusion_embed, hT.inclusion_embed, hw]

/-- The inclusions are diagonal, and of order one. -/
theorem exists_inner_inclusion : ∃ (ρ : ι → ℝ) (c : ℝ), 0 < c ∧
    (∀ k x, ⟪b k, hT.inclusion x⟫ = ρ k * ⟪b k, x⟫) ∧ ∀ k, c ≤ |ρ k| * (1 + |lam k|) := by
  choose v hv hTv using h.exists_eigenvector
  have hA (k : ι) : hT.shiftEquiv (v k) = (-lam k - hT.shiftConst) • v k := by
    rw [SolvableOperator.shiftEquiv_apply, hTv, sub_smul]
  have hne (k : ι) : -lam k - hT.shiftConst ≠ 0 := fun h0 => b.orthonormal.ne_zero k (by
    have h1 := hA k
    rw [h0, zero_smul] at h1
    rw [hv, show v k = 0 from hT.shiftEquiv.injective (h1.trans (map_zero _).symm),
      Completion.coe_zero])
  refine ⟨fun k => (-lam k - hT.shiftConst)⁻¹, (1 + |hT.shiftConst|)⁻¹, by positivity,
    fun k x => ?_, fun k => ?_⟩
  · rw [← FarTopology.InstantonClosed.Cylinder.inner_inclusion hT, hv, hT.inclusion_coe,
      show hT.shiftEquiv.symm (v k) = (-lam k - hT.shiftConst)⁻¹ • v k from
        hT.shiftEquiv.injective (by rw [LinearEquiv.apply_symm_apply, map_smul, hA, smul_smul,
          inv_mul_cancel₀ (hne k), one_smul]), Completion.coe_smul, real_inner_smul_left]
  · rw [abs_inv, inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ (by positivity)
      (abs_pos.2 (hne k)), one_mul]
    have h1 : |-lam k - hT.shiftConst| ≤ |lam k| + |hT.shiftConst| := by
      simpa only [abs_neg] using abs_sub (-lam k) hT.shiftConst
    nlinarith [abs_nonneg (lam k), abs_nonneg hT.shiftConst]

variable (hu0 : ∀ x, u x ≠ 0)

include hu0

/-- The generator of the constant gauge transformations is that of an action of the circle. -/
theorem isCircleAction_phase : IsCircleAction b lam J := by
  choose R hR hJ using h.exists_phase
  have hJ0 (v : FrameFields e.isFrame SpinorPair) : J (v : Completion _) = (R v : Completion _) :=
    hJ v 0
  have h1 (x y : Completion (FrameFields e.isFrame SpinorPair)) : ⟪J x, y⟫ = -⟪x, J y⟫ := by
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v w => rw [hJ0, hJ0, Completion.inner_coe, Completion.inner_coe, inner_phase_left hu0 hR]
  refine ⟨h1, fun x => ?_, SemilinearFlow.isDiagonal_apply h1 fun j k => ?_⟩
  · induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v => rw [hJ0, hJ0, hJ0, phase_phase_phase hu0 hR, Completion.coe_neg]
  · obtain ⟨v, hv, hTv⟩ := h.exists_eigenvector j
    obtain ⟨w, hw, hTw⟩ := h.exists_eigenvector k
    have h2 : freeOperator hn (R w) = -lam k • R w := by
      rw [SolvableOperator.apply_comm_of_embed hJ, hTw]
      exact Completion.coe_injective _ (by rw [← hJ0, Completion.coe_smul, map_smul, hJ0,
        Completion.coe_smul])
    have h3 := hT.isSymmetric v (R w)
    rw [hTv, h2, real_inner_smul_left, real_inner_smul_right] at h3
    rw [hv, hw, hJ0, Completion.inner_coe]
    linarith

variable [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hq : ∀ ε, IsTame e.isFrame u (q ε))

include hu hq

/-- The maps of a flow commute with constant gauge transformations. -/
theorem apply_rotate (n : ℕ) (ε : P) (θ : ℝ)
    {x : Completion (FrameFields e.isFrame SpinorPair)} (hx : J x ≠ 0) :
    N n ε (rotate J θ x) = rotate J θ (N n ε x) := by
  have hJ := h.isCircleAction_phase hu0
  choose R hR hJR using h.exists_phase
  have h0 (x : Completion (FrameFields e.isFrame SpinorPair)) (hx : J x ≠ 0) :
      J (rotate J θ x) ≠ 0 := by
    rw [← hJ.rotate_comm, ← norm_ne_zero_iff, hJ.norm_rotate]
    exact norm_ne_zero_iff.2 hx
  have h1 (m : ℕ) (v : FrameFields e.isFrame SpinorPair) : rotate J θ (hT.embed m v) =
      hT.embed m (v + Real.sin θ • R v + (1 - Real.cos θ) • R (R v)) := by
    simp only [SemilinearFlow.rotate_apply, hJR, map_add, map_smul]
  refine h.eqOn (m := n + 2) ((h.continuousOn n ε).comp (rotate J θ).continuous.continuousOn h0)
    ((rotate J θ).continuous.comp_continuousOn (h.continuousOn n ε)) (fun v hv => ?_) hx
  have hz : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have h2 (v : FrameFields e.isFrame SpinorPair) := coe_add_phase hu0 hR v θ
  obtain ⟨w, hw, hw'⟩ := h.exists_value ε v hv
  obtain ⟨w', hw₁, hw₁'⟩ := h.exists_value ε
    (v + Real.sin θ • R v + (1 - Real.cos θ) • R (R v)) (by
      rw [h2, LinearEquiv.symm_apply_apply]
      refine fun h3 => hv (funext fun y => norm_eq_zero.1 ?_)
      rw [← SeibergWitten.norm_spinorSMul (direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) hz]
      exact norm_eq_zero.2 (congrFun h3 y))
  have h3 : w' = w + Real.sin θ • R w + (1 - Real.cos θ) • R (R w) := FrameFields.ext' (by
    rw [hw₁, h2, h2, hw, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact congrArg extendedSection (coulombField_turn hu hu0 (hq ε) s hz
      (isSmoothExtended_symm v.contMDiff).2))
  change N n ε (rotate J θ _) = rotate J θ (N n ε _)
  rw [h1, hw₁', hw', map_add (hT.embed (n + 2)) w, map_add (rotate J θ), h1, h1, ← map_add, h3]
  simp only [map_add, map_smul, SolvableOperator.apply_comm_of_embed hJR]

end IsCoulombFlow

/-- **The laws of the flows on the blow-up.**  The constant gauge transformations are an action of
the circle with which the maps of a flow commute, and both are compatible with the inclusions of the
orders, which are diagonal. -/
theorem IsCoulombFlow.isCircleAction [T2Space Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (h : IsCoulombFlow hT b lam J s q N) (hq : ∀ ε, IsTame e.isFrame u (q ε)) :
    IsCircleAction b lam J ∧
      (∀ n ε θ x, J x ≠ 0 → N n ε (rotate J θ x) = rotate J θ (N n ε x)) ∧
      (∀ x, J (hT.inclusion x) = hT.inclusion (J x)) ∧
      (∀ n ε x, J x ≠ 0 → hT.inclusion (N (n + 1) ε x) = N n ε (hT.inclusion x)) ∧
      ∃ (ρ : ι → ℝ) (c : ℝ), 0 < c ∧ (∀ k x, ⟪b k, hT.inclusion x⟫ = ρ k * ⟪b k, x⟫) ∧
        ∀ k, c ≤ |ρ k| * (1 + |lam k|) :=
  ⟨h.isCircleAction_phase hu0, fun n ε θ _ hx => h.apply_rotate hu0 hu hq n ε θ hx,
    h.apply_inclusion, fun n ε _ hx => h.inclusion_apply n ε hx, h.exists_inner_inclusion⟩

end MonopoleFloer
