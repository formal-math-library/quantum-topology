/-
The flow on the blow-up in Coulomb gauge has a radius.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.AllOrders
import Canon.Lemmas.Analysis.SemilinearFlow.RadialFlow
import Canon.Lemmas.MonopoleFloer.BlownUp.FlowExists
import Canon.Lemmas.MonopoleFloer.BlownUp.HessianSpectrum
import Canon.Lemmas.MonopoleFloer.BlownUp.RadialTerms

/-!
# The radius along the flow on the blow-up

The distance from the boundary changes along the flow at the rate of the point.  This holds for the
solutions in Coulomb gauge in every order, also with further terms along the radius and along the
orbits of the constant gauge transformations.  So the flow is one with a radius, and inside the
boundary it has the same solutions as the flow where the radius decays by itself.

## Main results

* `SemilinearFlow.hasDerivAt_inclusion`: solutions have derivatives in the order below.
* `MonopoleFloer.integral_inner_coulombField`: the radial part of the vector field.
* `MonopoleFloer.IsCoulombFlow.hasDerivAt_orderRadius`: the radius of a solution.
* `MonopoleFloer.IsCoulombFlow.exists_isRadialFlow`: **the flow has a radius**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsSolution inclusion_pow_embed_self)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)
open SemilinearFlow (IsRadialFlow innerTerm)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace SemilinearFlow

/-- Solutions have derivatives in the order below. -/
theorem hasDerivAt_inclusion {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : Module.End ℝ S} {hT : SolvableOperator T} {b : HilbertBasis ι ℝ (Completion S)}
    {lam : ι → ℝ} (hb : ∀ k, ∃ v : S, b k = v ∧ T v = -lam k • v) {f y : ℝ → Completion S}
    (hf : Continuous f) (hy : Continuous y) (h : IsSolution b lam f y) (t : ℝ) :
    HasDerivAt (fun s => hT.inclusion (y s)) (hT.inclusion (f t) + hT.baseMap (y t)) t := by
  refine hasDerivAt_of_forall_inner (b := b) (g := fun t => hT.inclusion (f t) + hT.baseMap (y t))
    (by fun_prop) (fun k t => ?_) t
  have h0 : -lam k - hT.shiftConst ≠ 0 := fun h0 => by
    have h1 := inner_inclusion_basis (hT := hT) hb k (b k)
    rw [h0, zero_mul, real_inner_self_eq_norm_sq, b.orthonormal.1] at h1
    norm_num at h1
  have h1 (x : Completion S) : ⟪b k, hT.inclusion x⟫ = (-lam k - hT.shiftConst)⁻¹ * ⟪b k, x⟫ := by
    rw [← inner_inclusion_basis hb k x, inv_mul_cancel_left₀ h0]
  simp only [h1, inner_add_right, SolvableOperator.baseMap_eq, add_apply, smul_apply,
    real_inner_smul_right, ContinuousLinearMap.id_apply]
  refine ((h k t).const_mul _).congr_deriv ?_
  field_simp
  ring

/-- The norm along a path whose derivative has a part along the path and one along the circles. -/
theorem IsCircleAction.hasDerivAt_norm_apply {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H}
    (hJ : IsCircleAction b lam J) {a : ℝ → H} {p : H} {c g r t : ℝ}
    (ha : HasDerivAt a (-(p + c • -(‖J (a t)‖⁻¹ • J (J (a t))) + g • J (a t))) t)
    (h0 : J (a t) ≠ 0) (hp : ⟪J (a t), J p⟫ = ‖J (a t)‖ * r) :
    HasDerivAt (fun t => ‖J (a t)‖) (-(r + c)) t := by
  have hν := norm_ne_zero_iff.2 h0
  have h1 : HasDerivAt (fun t => J (a t)) _ t := J.hasFDerivAt.comp_hasDerivAt t ha
  have h2 := h1.norm_sq.sqrt (pow_ne_zero 2 hν)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h2
  refine h2.congr_deriv ?_
  have h3 : ⟪J (a t), J (J (a t))⟫ = 0 := by rw [real_inner_comm, hJ.inner_self]
  simp only [map_neg, map_add, map_smul, hJ.apply_apply_apply, inner_neg_right, inner_add_right,
    real_inner_smul_right, hp, h3, real_inner_self_eq_norm_sq]
  field_simp
  ring

end SemilinearFlow

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- **The radial part of the vector field** in Coulomb gauge. -/
theorem integral_inner_coulombField {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {q : Field Y → Field Y} (hq : IsTame he u q) {w : Extended Y} (hw : IsSmoothField w.2)
    (h0 : w.2.2 ≠ 0) {c : BlownUp Y} (hc : c = pairPoint e w.2) :
    ∫ y, ⟪w.2.2 y, (coulombField he u 1 q w).2.2 y⟫ ∂frameVolume e =
      (1 + c.radius) * (rate he u q c * c.radius) := by
  have hcs : IsSmoothField (c.form, c.spinor) := hc ▸ isSmoothField_pairPoint hw
  have hφ : Continuous c.spinor := hcs.2.continuous
  have h1 : ∫ y, ⟪c.spinor y, c.spinor y⟫ ∂frameVolume e = 1 := by
    simp only [real_inner_self_eq_norm_sq, hc]
    exact (isConfiguration_blowUp he hw h0).1.2.2
  have h2 : w.2.2 = (1 + c.radius) • c.spinor := by
    have h := congrArg Prod.snd (toPair_pairPoint he hw h0)
    rw [← hc] at h
    exact h.symm
  have h3 := integral_spinor_blownGradient hu hu0 hq hcs
  rw [h1, sub_self, mul_zero] at h3
  have h4 (y : Y) : ⟪w.2.2 y, (coulombField he u 1 q w).2.2 y⟫ =
      (1 + c.radius) ^ 2 * ⟪c.spinor y, (blownGradient he u q c).2.2 y⟫ +
        (1 + c.radius) * (rate he u q c * c.radius) * ⟪c.spinor y, c.spinor y⟫ := by
    have h5 : ⟪w.2.2 y, spinorSMul (direction he u y) Complex.I (w.2.2 y)⟫ = 0 := by
      simp [spinorSMul, Quaternion.inner_def, SeibergWitten.imQ_re]
      ring
    have h6 : (coulombField he u 1 q w).2.2 y = (1 + c.radius) • (blownGradient he u q c).2.2 y +
        (rate he u q c * c.radius) • c.spinor y +
          w.1 y • spinorSMul (direction he u y) Complex.I (w.2.2 y) := by
      simp [coulombField, ← hc, orbitDirection, blownGradient]
    rw [h6, inner_add_right, inner_add_right, real_inner_smul_right _ _ (w.1 y), h5, h2]
    simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  have h5 : Continuous (blownGradient he u q c).2.2 :=
    (contMDiff_spinorGradient_of_isTame hu hu0 hq hcs).continuous.sub (hφ.fun_const_smul _)
  simp only [h4]
  rw [integral_add ((integrable_frameVolume he (hφ.inner h5)).const_mul _)
    ((integrable_frameVolume he (hφ.inner hφ)).const_mul _),
    integral_const_mul, integral_const_mul, h3, h1, mul_zero, zero_add, mul_one]

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

namespace IsCoulombFlow

/-- The radial part of the vector field at a smooth section. -/
theorem inner_phase_coulombField (h : IsCoulombFlow hT b lam J s q N) {q : Field Y → Field Y}
    (hq : IsTame e.isFrame u q) {v w : FrameFields e.isFrame SpinorPair}
    (hv : (extendedSection.symm ⇑v).2.2 ≠ 0)
    (hw : ⇑w = extendedSection (coulombField e.isFrame u 1 q (extendedSection.symm ⇑v)))
    {c : BlownUp Y} (hc : c = pairPoint e.toFun (extendedSection.symm ⇑v).2) :
    ⟪J (v : Completion _), J (w : Completion _)⟫ =
      (1 + c.radius) * (rate e.isFrame u q c * c.radius) := by
  have hx := (isSmoothExtended_symm v.contMDiff).2
  let z : FrameFields e.isFrame SpinorPair := .mk e.isFrame
    (extendedSection (0, 0, (extendedSection.symm ⇑v).2.2))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, hx.2⟩)
  have h3 : J (J (v : Completion _)) = -(z : Completion _) :=
    phase_phase hu0 h.exists_phase (v := v) (w := z) rfl 0
  have h4 := (h.isCircleAction_phase hu0).inner_left (J (v : Completion _)) (w : Completion _)
  rw [h3, inner_neg_left, neg_inj, Completion.inner_coe] at h4
  rw [← h4, FrameFields.inner_def, ← integral_inner_coulombField hu hu0 hq hx hv hc]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  beta_reduce
  rw [hw, show ⇑z = extendedSection _ from rfl, inner_extendedSection]
  simp

variable (h : IsCoulombFlow hT b lam J 1 q N) (n : ℕ) (ε : P) (hq : IsTame e.isFrame u (q ε))
  {Λ : Completion (FrameFields e.isFrame SpinorPair) → ℝ} (hΛ : ContinuousOn Λ {x | J x ≠ 0})
  (hΛv : ∀ v : FrameFields e.isFrame SpinorPair, (extendedSection.symm ⇑v).2.2 ≠ 0 →
    Λ (hT.embed (n + 2) v) =
      rate e.isFrame u (q ε) (pairPoint e.toFun (extendedSection.symm ⇑v).2))
include h hq hΛ hΛv

/-- The radial part of the vector field in every order. -/
theorem inner_phase_inclusion {x : Completion (FrameFields e.isFrame SpinorPair)} (hx : J x ≠ 0) :
    ⟪J ((hT.inclusion ^ (n + 2)) x), J ((hT.inclusion ^ (n + 1)) (hT.inclusion (N n ε x) -
      hT.baseMap x))⟫ =
        ‖J ((hT.inclusion ^ (n + 2)) x)‖ * (Λ x * orderRadius hT J (n + 2) x) := by
  have hN := h.continuousOn n ε
  have hρ := (contDiffOn_orderSpinor h.exists_phase (n + 2)).fst.continuousOn
  have hf : ContinuousOn (fun x => ⟪J ((hT.inclusion ^ (n + 2)) x),
      J ((hT.inclusion ^ (n + 1)) (hT.inclusion (N n ε x) - hT.baseMap x))⟫) {x | J x ≠ 0} :=
    (J.comp (hT.inclusion ^ (n + 2))).continuous.continuousOn.inner
      ((J.comp (hT.inclusion ^ (n + 1))).continuous.comp_continuousOn
        ((hT.inclusion.continuous.comp_continuousOn hN).sub hT.baseMap.continuous.continuousOn))
  have h2 : 1 + orderRadius hT J (n + 2) x = ‖J ((hT.inclusion ^ (n + 2)) x)‖ :=
    add_sub_cancel _ _
  rw [← h2]
  refine h.eq_of_embed (m := n + 2) hf ((continuousOn_const.add hρ).mul (hΛ.mul hρ))
    (fun v hv => ?_) hx
  obtain ⟨w, hw, hw'⟩ := h.exists_value ε v hv
  have h1 : hT.inclusion (N n ε (hT.embed (n + 2) v)) - hT.baseMap (hT.embed (n + 2) v) =
      hT.embed (n + 1) w := by
    rw [hw', hT.inclusion_embed (n + 1), hT.baseMap_embed (n + 1), map_add, add_sub_cancel_right]
  rw [h1, inclusion_pow_embed_self, inclusion_pow_embed_self,
    h.inner_phase_coulombField hu hu0 hq hv hw rfl, Pi.mul_apply, Pi.add_apply, Pi.mul_apply,
    hΛv v hv, orderRadius_embed hu0 h.exists_phase]

/-- **The radius of a solution**, also if there are further terms along the radius and along the
orbits of the constant gauge transformations. -/
theorem hasDerivAt_orderRadius {f g : ℝ → ℝ}
    {y : ℝ → Completion (FrameFields e.isFrame SpinorPair)} (hf : Continuous f)
    (hg : Continuous g) (hy : Continuous y) (hyU : ∀ t, J (y t) ≠ 0)
    (hs : IsSolution b lam (fun t => -(N n ε (y t) + f t • orderSpinor hT J (n + 2) (y t) +
      g t • J (y t))) y) (t : ℝ) :
    HasDerivAt (fun t => orderRadius hT J (n + 2) (y t))
      (-(Λ (y t) * orderRadius hT J (n + 2) (y t) + f t)) t := by
  have hJ := h.isCircleAction_phase hu0
  have hE : Continuous fun t => orderSpinor hT J (n + 2) (y t) :=
    (contDiffOn_orderSpinor h.exists_phase (n + 2)).snd.continuousOn.comp_continuous hy hyU
  have hi (x : Completion (FrameFields e.isFrame SpinorPair)) :
      (hT.inclusion ^ (n + 1)) (hT.inclusion x) = (hT.inclusion ^ (n + 2)) x := by
    rw [pow_succ _ (n + 1), mul_apply_eq_comp]
  have h0 : J ((hT.inclusion ^ (n + 2)) (y t)) ≠ 0 := by
    rw [phase_inclusion_pow h.exists_phase]
    exact (map_ne_zero_iff _ (hT.injective_inclusion_pow (n + 2))).2 (hyU t)
  have h1 := (hT.inclusion ^ (n + 1)).hasFDerivAt.comp_hasDerivAt t
    (SemilinearFlow.hasDerivAt_inclusion (hT := hT) h.exists_eigenvector
      ((((h.continuousOn n ε).comp_continuous hy hyU).add (hf.smul hE)).add
        (hg.smul (J.continuous.comp hy))).neg hy hs t)
  refine (hJ.hasDerivAt_norm_apply (g := g t) ((h1.congr_of_eventuallyEq (.of_forall fun s =>
    (hi (y s)).symm)).congr_deriv ?_) h0
      (h.inner_phase_inclusion hu hu0 n ε hq hΛ hΛv (hyU t))).sub_const 1
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply', Function.comp_apply, orderSpinor, map_neg,
    map_add, map_sub, map_smul, hi, phase_inclusion_pow h.exists_phase]
  abel

end IsCoulombFlow

/-- **The flow has a radius**, which changes at the rate of the point.  With another term along the
radius it is the flow where the radius decays by itself. -/
theorem IsCoulombFlow.exists_isRadialFlow [ConnectedSpace Y] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q : Field Y → Field Y} (hq : IsTame e.isFrame u q)
    (Q : TameFamily e.isFrame u E) {N : ℕ → E → _}
    (h : IsCoulombFlow hT b lam J 1 (fun ε => q + Q.map ε) N) :
    ∃ Λ : ℕ → E → Completion (FrameFields e.isFrame SpinorPair) → ℝ,
      (∀ n, IsRadialFlow b lam J {x | J x ≠ 0} (N n) (Λ n) (orderRadius hT J (n + 2))
        (orderSpinor hT J (n + 2))) ∧
      IsCoulombFlow hT b lam J 0 (fun ε => q + Q.map ε) (fun n =>
        innerTerm (N n) (Λ n) (orderRadius hT J (n + 2)) (orderSpinor hT J (n + 2))) ∧
      ∀ n ε (v : FrameFields e.isFrame SpinorPair), (extendedSection.symm ⇑v).2.2 ≠ 0 →
        Λ n ε (hT.embed (n + 2) v) =
          rate e.isFrame u (q + Q.map ε) (pairPoint e.toFun (extendedSection.symm ⇑v).2) := by
  have hq' (ε : E) : IsTame e.isFrame u (q + Q.map ε) := isTame_add hu hu0 hq (Q.isTame ε)
  obtain ⟨Λ, hΛ, hΛv⟩ := exists_contDiffOn_rate hu hu0 (hT := hT) h.exists_phase hq Q
  have hΛc (n : ℕ) (ε : E) : ContinuousOn (Λ n ε) {x | J x ≠ 0} :=
    (hΛ n).continuousOn.comp (f := fun x => (ε, x)) (by fun_prop) fun _ hx => ⟨mem_univ ε, hx⟩
  have hρ (n : ℕ) : ContDiffOn ℝ ∞ (fun p : E × Completion (FrameFields e.isFrame SpinorPair) =>
      (orderRadius hT J (n + 2) p.2, orderSpinor hT J (n + 2) p.2)) (univ ×ˢ {x | J x ≠ 0}) :=
    (contDiffOn_orderSpinor h.exists_phase (n + 2)).comp contDiff_snd.contDiffOn fun _ hp => hp.2
  refine ⟨Λ, fun n => ⟨isOpen_ne_fun J.continuous continuous_const, ?_, fun θ x hx =>
    h.apply_rotate_ne_zero hu0 θ hx, fun ε θ x hx => ⟨h.apply_rotate hu0 hu hq' n ε θ hx, ?_,
      h.orderRadius_rotate hu0 _ θ x, h.orderSpinor_rotate hu0 _ θ x⟩,
        fun ε f g y hf hg hy hyU hs t => h.hasDerivAt_orderRadius hu hu0 n ε (hq' ε) (hΛc n ε)
          (hΛv n ε) hf hg hy hyU hs t⟩, ?_, hΛv⟩
  · exact (h.contDiffOn n).prodMk ((hΛ n).prodMk (hρ n))
  · exact h.apply_rotate_eq hu0 (hΛc n ε) (hΛv n ε) (fun c hc z hz =>
      rate_gauge hu hu0 (hq' ε) ⟨contMDiff_const, fun _ => hz⟩ hc) θ hx
  · refine h.add_smul_orderSpinor hu0 (F := fun n ε x => (1 - Λ n ε x) *
      orderRadius hT J (n + 2) x) (fun n => (contDiffOn_const.sub (hΛ n)).mul (hρ n).fst)
        (G := fun ε v => (1 - rate e.isFrame u (q + Q.map ε)
          (pairPoint e.toFun (extendedSection.symm ⇑v).2)) *
            (pairPoint e.toFun (extendedSection.symm ⇑v).2).radius) (fun n ε v hv => ?_)
              fun ε v hv => ?_
    · rw [hΛv n ε v hv, orderRadius_embed hu0 h.exists_phase]
    · refine Prod.ext (add_zero _).symm (Prod.ext ?_ ?_)
      · simp [coulombField]
      · simp only [coulombField, blownGradient, Prod.snd_add]
        module

end MonopoleFloer
