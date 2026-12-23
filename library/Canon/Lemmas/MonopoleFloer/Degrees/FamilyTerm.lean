/-
The terms of points for small members of families of perturbations.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.AdjointObstruction
import Canon.Lemmas.MonopoleFloer.BlownUp.Detection
import Canon.Lemmas.MonopoleFloer.Degrees.ScaleTerm
import Canon.Lemmas.MonopoleFloer.Limits.Triples
import Canon.Lemmas.MonopoleFloer.Reducible.SimpleSpectrum
import Canon.Lemmas.MonopoleFloer.TameMultiple

/-!
# The terms of points for small perturbations

Off the boundary of the blow-up, a perturbation changes the term of order zero of a point by an
operator which is linear in the perturbation.  So the terms at points which converge do not see
members of a family of perturbations which tend to zero, even where the points tend to the boundary.

## Main result

* `MonopoleFloer.tendsto_of_isPointTerm_family`
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

section Oriented

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q p : Field Y → Field Y} {c : BlownUp Y}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [T2Space Y] in
/-- Pairs which depend linearly on a parameter and are bounded by it, as sections. -/
private theorem exists_section_eq {F : E → Field Y} (hF : ∀ ε, IsSmoothField (F ε))
    (h1 : ∀ ε δ, F (ε + δ) = F ε + F δ) (h2 : ∀ (r : ℝ) ε, F (r • ε) = r • F ε)
    (hC : ∃ C : ℝ, ∀ ε, fieldNorm e.toFun 0 (F ε) ≤ C * ‖ε‖) :
    ∃ L : E →L[ℝ] FrameFields e.isFrame SpinorPair, ∀ ε, ⇑(L ε) = extendedSection (0, F ε) := by
  obtain ⟨C, hC⟩ := hC
  refine ⟨LinearMap.mkContinuous
    { toFun := fun ε => pairSection e.isFrame (hF ε)
      map_add' := fun ε δ => FrameFields.ext' ?_
      map_smul' := fun r ε => FrameFields.ext' ?_ } C fun ε => ?_, fun ε => rfl⟩
  · exact (congrArg extendedSection (Prod.ext (add_zero _).symm (h1 ε δ))).trans
      (map_add extendedSection (0, F ε) (0, F δ))
  · exact (congrArg extendedSection (Prod.ext (smul_zero _).symm (h2 r ε))).trans
      (map_smul extendedSection r (0, F ε))
  · refine le_trans (norm_le_fieldNorm_of_le (x := (0, F ε)) rfl (hF ε) fun y => ?_) (hC ε)
    have h : 0 ≤ ∑ k, (F ε).1 y k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [Pi.zero_apply]
    linarith

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))

include hu hu0 in
/-- The change of the operator of a point off the boundary by a perturbation `p`, in terms of the
value and the derivative of `p` at the pair below. -/
private theorem pointTerm_add_sub (hq : IsTame e.isFrame u q) (hp : IsTame e.isFrame u p)
    (hqp : IsSmoothMap (q + p)) (hc : IsConfiguration e.toFun c) (hr : c.radius ≠ 0)
    (v : FrameFields e.isFrame SpinorPair) {f y d : FrameFields e.isFrame SpinorPair}
    (hf : ⇑f = extendedSection (0, 0, c.spinor)) (hy : ⇑y = extendedSection (0, p c.blowDown))
    (hd : ⇑d = extendedSection (0, fieldDerivative p
      ![(extendedSection.symm ⇑(stretch e f c.radius v)).2] c.blowDown)) :
    pointTerm hn hqp hc hr v - pointTerm hn hq.isSmoothMap hc hr v = stretch e f c.radius⁻¹
      (d - stretchDeriv e f (c.radius⁻¹ • (spinorPart e y - ⟪f, y⟫ • f)) c.radius ⟪f, y⟫ v) := by
  have hx := isSmoothField_blowDown hc.1
  set w := stretch e f c.radius v
  have h0 : perturbationOperator hqp hx w = perturbationOperator hq.isSmoothMap hx w + d := by
    refine FrameFields.ext' ?_
    rw [FrameFields.coe_add, hd]
    have h := fieldDerivative_fun_add hq.isSmoothMap hp.isSmoothMap hx
      (isSmoothExtended_symm w.contMDiff).2
    exact (congrArg extendedSection (Prod.ext (add_zero (0 : Y → ℝ)).symm h)).trans
      (map_add extendedSection (0, _) (0, _))
  have h1 : sliceOperator hn hqp hx w = sliceOperator hn hq.isSmoothMap hx w + d := by
    rw [sliceOperator_eq_add, sliceOperator_eq_add hn hq.isSmoothMap, LinearMap.add_apply,
      LinearMap.add_apply, add_assoc, h0]
  have h2 := (blownGradient_add hu hu0 hq hp hc.1).trans
    (congrArg (_ + ·) (liftedValue_eq (e := e.toFun) p hr))
  have h3 : ⟪f, y⟫ = ∫ z, ⟪c.spinor z, (p c.blowDown).2 z⟫ ∂frameVolume e.toFun := by
    have h : IsSmoothExtended ((0, 0, c.spinor) : Extended Y) :=
      ⟨contMDiff_const, contMDiff_const, hc.1.2⟩
    rw [show f = tripleField e h from FrameFields.ext' hf, inner_tripleField h, hy,
      LinearEquiv.symm_apply_apply]
  have h4 : spinorField e (contMDiff_blownGradient hn hqp hc hr) =
      spinorField e (contMDiff_blownGradient hn hq.isSmoothMap hc hr) +
        c.radius⁻¹ • (spinorPart e y - ⟪f, y⟫ • f) := by
    refine FrameFields.ext' ?_
    rw [FrameFields.coe_add, FrameFields.coe_smul, FrameFields.coe_sub, FrameFields.coe_smul,
      spinorPart_eq hy, hf, ← map_smul, ← map_sub, ← map_smul, h3]
    refine (congrArg extendedSection ?_).trans (map_add extendedSection (0, 0, _) _)
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    rw [h2]
    simp [liftTangent]
  have h5 {q : Field Y → Field Y} (hq : IsSmoothMap q) : pointTerm hn hq hc hr =
      stretch e f c.radius⁻¹ * (sliceOperator hn hq hx * stretch e f c.radius +
        (orbitTerm hn hc - stretchDeriv e f (spinorField e (contMDiff_blownGradient hn hq hc hr))
          c.radius (blownGradient e.isFrame u q c).2.1)) + freeOperator hn := by
    rw [show f = spinorField e hc.1.2 from FrameFields.ext' hf]
    rfl
  rw [h5, h5, LinearMap.add_apply, LinearMap.add_apply, add_sub_add_right_eq_sub,
    Module.End.mul_apply, Module.End.mul_apply, ← map_sub]
  refine congrArg (stretch e f c.radius⁻¹) ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply]
  have h6 : stretchDeriv e f (spinorField e (contMDiff_blownGradient hn hqp hc hr)) c.radius
      (blownGradient e.isFrame u (q + p) c).2.1 v = stretchDeriv e f
        (spinorField e (contMDiff_blownGradient hn hq.isSmoothMap hc hr)) c.radius
          (blownGradient e.isFrame u q c).2.1 v +
            stretchDeriv e f (c.radius⁻¹ • (spinorPart e y - ⟪f, y⟫ • f)) c.radius ⟪f, y⟫ v := by
    rw [h4, h2]
    simp only [stretchDeriv, liftTangent, Prod.snd_add, Prod.fst_add, ← h3, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply, inner_add_left]
    module
  rw [h6, h1]
  abel

omit [T2Space Y] in
/-- Taking the spinor part is continuous in square mean. -/
private theorem continuous_spinorPart : Continuous (spinorPart e) := by
  refine AddMonoidHomClass.continuous_of_bound (spinorPart e) 1 fun v => ?_
  have h := real_inner_le_norm v (spinorPart e v)
  have h0 : ⟪v, spinorPart e v⟫ = ‖spinorPart e v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, isSymmetric_spinorPart]
    rfl
  rw [h0, sq] at h
  rcases (norm_nonneg (spinorPart e v)).eq_or_lt with h1 | h1
  · rw [← h1, one_mul]
    exact norm_nonneg v
  · rw [one_mul]
    exact le_of_mul_le_mul_right h h1

omit [T2Space Y] in
/-- The operators in `pointTerm_add_sub` are continuous. -/
private theorem exists_stretch_eq (f v : FrameFields e.isFrame SpinorPair) (r : ℝ)
    (D Y : E →L[ℝ] FrameFields e.isFrame SpinorPair) :
    ∃ L : E →L[ℝ] FrameFields e.isFrame SpinorPair, ∀ ε, L ε = stretch e f r⁻¹
      (D ε - stretchDeriv e f (r⁻¹ • (spinorPart e (Y ε) - ⟪f, Y ε⟫ • f)) r ⟪f, Y ε⟫ v) := by
  let P : FrameFields e.isFrame SpinorPair →L[ℝ] FrameFields e.isFrame SpinorPair :=
    ⟨spinorPart e, continuous_spinorPart⟩
  let F := (innerSL ℝ f).smulRight f
  let G := r⁻¹ • (P - F)
  refine ⟨(.id ℝ _ + (r⁻¹ - 1) • P + (1 - r⁻¹) • F) ∘L (D - ((innerSL ℝ f).smulRight (P v - F v) +
    (1 - r) • (⟪f, v⟫ • G + ((innerSLFlip ℝ v) ∘L G).smulRight f)) ∘L Y), fun ε => ?_⟩
  rw [stretchDeriv, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
    innerₛₗ_apply_apply]
  rfl

include hu hu0 in
/-- The change of the operator of a point off the boundary depends linearly and continuously on the
parameter of the perturbation. -/
private theorem exists_linearMap_pointTerm_sub (hq : IsTame e.isFrame u q)
    (Q : TameFamily e.isFrame u E) (hc : IsConfiguration e.toFun c) (hr : c.radius ≠ 0)
    (v : FrameFields e.isFrame SpinorPair) :
    ∃ L : E →L[ℝ] FrameFields e.isFrame SpinorPair, ∀ ε,
      L ε = pointTerm hn (isTame_add hu hu0 hq (Q.isTame ε)).isSmoothMap hc hr v -
        pointTerm hn hq.isSmoothMap hc hr v := by
  have hx := isSmoothField_blowDown hc.1
  set f := spinorField e hc.1.2 with hf
  set w := stretch e f c.radius v
  have hh := (isSmoothExtended_symm w.contMDiff).2
  obtain ⟨Y, hY⟩ := exists_section_eq (e := e) (F := fun ε => Q.map ε c.blowDown)
    (fun ε => isSmoothField_apply (Q.isTame ε).smooth hx) (fun ε δ => by rw [map_add]; rfl)
    (fun r ε => by rw [map_smul]; rfl) (by
      have h := Q.exists_pathNormNat_le 0 (fun _ => c.blowDown) (isSmoothFamily_const hx)
      simpa only [pathNormNat_const] using h)
  obtain ⟨D, hD⟩ := exists_section_eq (e := e)
    (F := fun ε => fieldDerivative (Q.map ε) ![(extendedSection.symm ⇑w).2] c.blowDown)
    (fun ε => isSmoothField_fieldDerivative (Q.isTame ε).isSmoothMap hx hh)
    (fun ε δ => by
      rw [map_add]
      exact fieldDerivative_fun_add (Q.isTame ε).isSmoothMap (Q.isTame δ).isSmoothMap hx hh)
    (fun r ε => by rw [map_smul, fieldDerivative_smul])
    (exists_fieldNorm_fieldDerivative_family_le Q hx hh)
  obtain ⟨L, hL⟩ := exists_stretch_eq f v c.radius D Y
  exact ⟨L, fun ε => (hL ε).trans (pointTerm_add_sub hu hu0 hn hq (Q.isTame ε) _ hc hr v
    (f := f) rfl (hY ε) (hD ε)).symm⟩

end Oriented

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Continuous linear maps to a space are continuous in every order of an operator. -/
private theorem continuous_embed {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : Module.End ℝ S} (hT : SolvableOperator T) (m : ℕ) (L : E →L[ℝ] S) :
    Continuous fun ε => hT.embed m (L ε) := by
  refine LinearMap.continuous_of_seq_closed_graph (g := hT.embed m ∘ₗ L.toLinearMap)
    fun x ε y hx hy => hT.injective_inclusion_pow m ?_
  have h1 := ((hT.inclusion ^ m).continuous.tendsto y).comp hy
  have h2 := ((Completion.continuous_coe S).comp L.continuous).tendsto ε |>.comp hx
  refine tendsto_nhds_unique h1 ?_
  simpa only [Function.comp_def, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    inclusion_pow_embed_self] using h2

/-- **Small members of a family of perturbations** change the terms of points off the boundary by
little, in any order but one. -/
theorem tendsto_of_isScaleTerm_family
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (Q : TameFamily he u E) {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    {hF : SolvableOperator (freeOperator (he := he) hn)} {m : ℕ} (hm : m ≠ 1) {c : BlownUp Y}
    (hc : IsConfiguration e c) {x : ℕ → BlownUp Y}
    (hx : ∀ᶠ n in atTop, IsConfiguration e (x n) ∧ (x n).radius ≠ 0) (h : TendsToPair e x c)
    {b : ℕ → Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hb : ∀ᶠ n in atTop, IsScaleTerm hF m (q + Q.map (ε n)) (x n) (b n))
    {B : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hB : IsScaleTerm hF m q c B) : Tendsto b atTop (𝓝 B) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hqQ (ε : E) := isTame_add hu hu0 hq (Q.isTame ε)
  have h0 : q + Q.map 0 = q := by rw [map_zero, add_zero]
  have hT (ε : E) (n : ℕ) : ∃ T : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair), IsConfiguration e.toFun (x n) →
        IsScaleTerm hF m (q + Q.map ε) (x n) T := by
    by_cases h : IsConfiguration e.toFun (x n)
    · exact (exists_isScaleTerm hF hu hu0 (hqQ ε) h hm).imp fun _ h _ => h
    · exact ⟨0, fun h' => absurd h' h⟩
  choose T hT using hT
  have hlim (ε : E) : ∃ T₀, Tendsto (T ε) atTop (𝓝 T₀) ∧
      IsScaleTerm hF m (q + Q.map ε) c T₀ := by
    obtain ⟨T₀, h₀⟩ := exists_isScaleTerm hF hu hu0 (hqQ ε) hc hm
    exact ⟨T₀, tendsto_of_isScaleTerm hu hu0 (hqQ ε) hc (hx.mono fun n h => h.1) h hm
      (hx.mono fun n h => hT ε n h.1) h₀, h₀⟩
  choose T₀ hT₀ using hlim
  -- the changes of the terms
  let ι := {n // IsConfiguration e.toFun (x n) ∧ (x n).radius ≠ 0} ×
    FrameFields e.isFrame SpinorPair
  have hL (i : ι) : ∃ L : E →L[ℝ] Completion (FrameFields e.isFrame SpinorPair), ∀ ε,
      (T ε i.1 - T 0 i.1) (hF.embed m i.2) = L ε := by
    obtain ⟨L, hL⟩ := exists_linearMap_pointTerm_sub hu hu0 hn hq Q i.1.2.1 i.1.2.2 i.2
    have key {p : Field Y → Field Y} (hp : IsSmoothMap p) {B : Completion (FrameFields e.isFrame
        SpinorPair) →L[ℝ] Completion (FrameFields e.isFrame SpinorPair)}
        (hB : IsScaleTerm hF m p (x i.1) B) : B (hF.embed m i.2) =
          hF.embed m (pointTerm hn hp i.1.2.1 i.1.2.2 i.2) :=
      (hB i.2 _ (extendedSection_extendedHessian hn hp i.1.2.1 i.1.2.2
        (extendedSection.apply_symm_apply _)).symm).trans
          (congrArg (hF.embed m) (sub_add_cancel _ _))
    refine ⟨⟨hF.embed m ∘ₗ L.toLinearMap, continuous_embed hF m L⟩, fun ε => ?_⟩
    rw [sub_apply, key (hqQ ε).isSmoothMap (hT ε _ i.1.2.1),
      key hq.isSmoothMap (h0 ▸ hT 0 _ i.1.2.1), ← map_sub, ← hL]
    rfl
  choose L hL using hL
  obtain ⟨C, hC⟩ := exists_forall_seminorm_le
    (fun i : ι => (normSeminorm ℝ _).comp (‖hF.embed m i.2‖⁻¹ • L i).toLinearMap)
    (fun i => (‖hF.embed m i.2‖⁻¹ • L i).continuous.norm) fun ε => by
      obtain ⟨C, hC⟩ := ((hT₀ ε).1.sub (hT₀ 0).1).norm.bddAbove_range
      refine ⟨C, fun i => ?_⟩
      refine le_trans ?_ (hC ⟨i.1, rfl⟩)
      change ‖‖hF.embed m i.2‖⁻¹ • L i ε‖ ≤ _
      rw [norm_smul, norm_inv, norm_norm, ← hL]
      refine inv_mul_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) ?_
      rw [mul_comm]
      exact ContinuousLinearMap.le_opNorm _ _
  have h1 : ∀ᶠ n in atTop, ‖b n - T 0 n‖ ≤ |C| * ‖ε n‖ := by
    filter_upwards [hx, hb] with n hn hbn
    rw [hbn.eq hu hu0 (hqQ _) (hT (ε n) n hn.1) hn.1]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine (hF.denseRange_embed m).induction_on v (isClosed_le (by fun_prop) (by fun_prop))
      fun v => ?_
    have h2 : ‖‖hF.embed m v‖⁻¹ • L (⟨n, hn⟩, v) (ε n)‖ ≤ C * ‖ε n‖ := hC (⟨n, hn⟩, v) (ε n)
    rw [norm_smul, norm_inv, norm_norm, ← hL] at h2
    rcases (norm_nonneg (hF.embed m v)).eq_or_lt with h3 | h3
    · rw [norm_eq_zero.1 h3.symm, map_zero, norm_zero]
      positivity
    · rw [inv_mul_le_iff₀ h3, mul_comm] at h2
      exact h2.trans (by gcongr; exact le_abs_self C)
  have h2 := hε.norm.const_mul |C|
  rw [norm_zero, mul_zero] at h2
  have h3 := (squeeze_zero_norm' h1 h2).add (hT₀ 0).1
  have h4 := (hT₀ 0).2
  rw [h0] at h4
  rw [zero_add, h4.eq hu hu0 hq hB hc] at h3
  simpa only [sub_add_cancel] using h3

/-- **Small members of a family of perturbations** change the terms of points off the boundary by
little. -/
theorem tendsto_of_isPointTerm_family
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (Q : TameFamily he u E) {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)} {c : BlownUp Y}
    (hc : IsConfiguration e c) {x : ℕ → BlownUp Y}
    (hx : ∀ᶠ n in atTop, IsConfiguration e (x n) ∧ (x n).radius ≠ 0) (h : TendsToPair e x c)
    {b : ℕ → Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hb : ∀ᶠ n in atTop, IsPointTerm hn (q + Q.map (ε n)) (x n) (b n))
    {B : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hB : IsPointTerm hn q c B) : Tendsto b atTop (𝓝 B) :=
  tendsto_of_isScaleTerm_family (hF := solvable_freeOperator hn hu hu0) hu hu0 hq Q hε zero_ne_one
    hc hx h (hb.mono fun _ h => h.isScaleTerm) hB.isScaleTerm

end MonopoleFloer
