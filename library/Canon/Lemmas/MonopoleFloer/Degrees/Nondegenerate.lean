/-
Non-degenerate critical points: the derivative is a bijection of the tangent space modulo gauge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.HessianSpectrum
import Canon.Lemmas.MonopoleFloer.Degrees.PointTerm
import Canon.Lemmas.MonopoleFloer.Signs.PathOperator
import Canon.Lemmas.SpectralFlow.RegularScale.Alternative

/-!
# Zero is not in the spectrum

At a non-degenerate critical point the operator that orients it is onto, as it is injective and
elliptic.  So the derivative of the vector field is a bijection of the tangent space of the quotient
by gauge, with an inverse which is bounded in the Sobolev norms.  This says that zero is not in its
spectrum.

## Main results

* `MonopoleFloer.isNondegenerate_iff_bijective`: the derivative is a bijection modulo gauge.
* `MonopoleFloer.IsNondegenerate.exists_sobolevInverse`: its inverse is bounded.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot Module UniformSpace
open FarTopology.InstantonClosed (FrameFields jetNorm jetNorm_nonneg)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {c : BlownUp Y}

/-- Variations tangent to an orbit can be subtracted. -/
private theorem IsOrbitTangent.sub {v v' : Tangent Y} (h : IsOrbitTangent he u c v)
    (h' : IsOrbitTangent he u c v') : IsOrbitTangent he u c (v - v') := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨f', hf', rfl⟩ := h'
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ((-1 : ℝ) • f') :=
    ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hf'
  exact ⟨f + (-1 : ℝ) • f', hf.add h1, by
    rw [gaugeDirection_add c hf h1, gaugeDirection_smul c _ hf', neg_one_smul, sub_eq_add_neg]⟩

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **The operator of a non-degenerate critical point is onto**, with a bounded inverse. -/
private theorem IsNondegenerate.exists_extendedHessian_eq (hc : IsNondegenerate he u q c) {k : ℕ}
    (hk : 2 ≤ k) : ∃ C : ℝ, ∀ w, IsSmoothField w → ∃ v, IsSmoothExtended v ∧
      extendedHessian he u q c v = (0, w) ∧ fieldNorm e (k + 1) v.2 ≤ C * fieldNorm e k w := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨B, hB⟩ := exists_isPointTerm hn hu hu0 hq hc.1.1
  obtain ⟨R, R', hR, hR', hgap⟩ := hB.hasGap hu hu0 hq hc
  obtain ⟨Q, -, hQ, -, hv⟩ := hB
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hT := solvableOperator_freeOperator hu hu0 hn
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  obtain ⟨M, N, N', hM⟩ := exists_isMeanTerm h hcore hq
  have h1 : Q = blownTerm hn hq.isSmoothMap hc.1.1 M N := LinearMap.ext fun v => by
    have h2 := hv v
    rw [extendedSection_extendedHessian_eq hn hc.1.1 hu hu0 h hq hM
      (extendedSection.apply_symm_apply _), blownOperator_eq _ _ _ _ hT.isSymmetric] at h2
    exact (sub_left_injective (DFunLike.coe_injective h2)).symm
  have h2 (n : ℕ) (hn' : k ≤ n) : hT.IsScaleBounded n n Q := by
    obtain ⟨L, -, hL⟩ := (blownTerm_mem_tendingTerms (l := (⊥ : Filter Unit)) (z := ())
      (δ := fun _ => c) (hT := hT) hu hu0 (fun _ => hc.1.1) (fun _ => tendsto_bot) tendsto_bot hq
        hM).1 n (hk.trans hn')
    refine ⟨‖L ()‖, fun v => ?_⟩
    rw [h1, ← hT.norm_embed, ← hT.norm_embed, ← hL]
    exact (L ()).le_opNorm _
  have h3 : Function.Injective (freeOperator (he := e.isFrame) hn - Q) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv0 => Completion.coe_injective _ ?_
    refine (hgap 0 0 v 0 (by simp) fun φ => ⟨?_, by simp⟩).1
    have h4 : (freeOperator hn v : Completion (FrameFields e.isFrame SpinorPair)) = B v := by
      rw [hQ, sub_eq_zero.1 hv0]
    rw [LinearMap.add_apply, LinearMap.neg_apply, Completion.coe_add, Completion.coe_neg,
      inner_add_right, inner_neg_right, ← hR', ContinuousLinearMap.adjoint_inner_right, ← h4,
      Completion.inner_coe, Completion.inner_coe, hT.isSymmetric]
    simp
  obtain ⟨C, hC⟩ := hT.exists_norm_embed_le_of_injective hcore h2 h3
  obtain ⟨D, hD0, hD⟩ := exists_norm_embed_pairSection_le h k
  obtain ⟨E, hE⟩ := h.exists_jetNorm_le (k + 1)
  obtain ⟨F, hF⟩ := exists_fieldNorm_symm_le e.isFrame (k + 1)
  refine ⟨|F| * (|E| * (|C| * D)), fun w hw => ?_⟩
  obtain ⟨v, hv'⟩ := hT.surjective_sub_of_injective hcore h2 h3 (-pairSection e.isFrame hw)
  refine ⟨extendedSection.symm ⇑v, isSmoothExtended_symm v.contMDiff, extendedSection.injective ?_,
    ?_⟩
  · rw [hv, ← neg_sub, ← LinearMap.sub_apply, hv', neg_neg]
    rfl
  · have h4 := hC v
    rw [hv', map_neg, norm_neg] at h4
    calc fieldNorm e.toFun (k + 1) (extendedSection.symm ⇑v).2
        ≤ |F| * jetNorm e.toFun (k + 1) ⇑v := (hF _ v.contMDiff).trans
          (mul_le_mul_of_nonneg_right (le_abs_self F) (jetNorm_nonneg _ _))
      _ ≤ |F| * (|E| * ‖hT.embed (k + 1) v‖) := by
          gcongr
          exact (hE v).trans (mul_le_mul_of_nonneg_right (le_abs_self E) (norm_nonneg _))
      _ ≤ |F| * (|E| * (|C| * ‖hT.embed k (pairSection e.isFrame hw)‖)) := by
          gcongr
          exact h4.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
      _ ≤ |F| * (|E| * (|C| * (D * fieldNorm e.toFun k w))) := by
          gcongr
          exact hD w hw
      _ = |F| * (|E| * (|C| * D)) * fieldNorm e.toFun k w := by ring

/-- The derivative at a non-degenerate critical point has a bounded inverse modulo gauge. -/
theorem IsNondegenerate.exists_sobolevInverse (hc : IsNondegenerate he u q c) {k : ℕ}
    (hk : 2 ≤ k) : ∃ C : ℝ, ∀ w, IsTangent e c w → ∃ v, IsTangent e c v ∧
      IsOrbitTangent he u c (hessian he u q c v - w) ∧
        fieldNorm e (k + 1) (v.1, v.2.2) + |v.2.1| ≤
          C * (fieldNorm e k (w.1, w.2.2) + |w.2.1|) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨C, hC⟩ := hc.exists_extendedHessian_eq hu hu0 hq hk
  have h0 : IsOrbitTangent he u c 0 := ⟨0, contMDiff_const, by
    simpa using (gaugeDirection_smul (he := he) (u := u) c 0 (f := 0) contMDiff_const).symm⟩
  have hφ : IsSmoothField ((0, c.spinor) : Field Y) := ⟨contMDiff_const, hc.1.1.1.2⟩
  set P := fieldNorm e (k + 1) (0, c.spinor)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  refine ⟨(1 + P + P * P) * (|C| * (1 + P)), fun w hw => ?_⟩
  have hw' : IsSmoothField (w.1, fun y => w.2.2 y + w.2.1 • c.spinor y) :=
    ⟨hw.1.1, hw.1.2.add ((w.2.1 • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.1.1.2)⟩
  obtain ⟨x, hx, hxw, hxC⟩ := hC _ hw'
  have hv := isTangent_toTangent he hc.1.1 hx.2
  set v := toTangent e c x.2 with hvx
  have hg : IsTangent e c (gaugeDirection (e := e) he u c x.1) :=
    ⟨isSmoothField_gaugeDirection he hn hc.1.1.1 hx.1, integral_inner_gaugeDirection c x.1⟩
  have h1 : hessian he u q c v + gaugeDirection (e := e) he u c x.1 = w := by
    have h2 := isTangent_add_smul he hc.1.1 (hc.1.isTangent_hessian hu hu0 hq hv) hg 1
    rw [one_smul] at h2
    rw [← toTangent_of_isTangent he hc.1.1 h2, ← toTangent_of_isTangent he hc.1.1 hw]
    refine congrArg (toTangent e c) (Eq.trans ?_ (congrArg Prod.snd hxw))
    refine Prod.ext rfl (funext fun y => ?_)
    simp [extendedHessian, ← hvx, hc.1.2]
  refine ⟨v, hv, ?_, ?_⟩
  · rw [← h1, sub_add_cancel_left, ← zero_sub]
    exact h0.sub ⟨x.1, hx.1, rfl⟩
  · have h2 : |v.2.1| ≤ P * fieldNorm e (k + 1) x.2 := by
      have h3 := abs_fieldInner_le he hφ hx.2
      have h4 : fieldInner e (0, c.spinor) x.2 = v.2.1 := by simp [fieldInner, hvx, toTangent]
      rw [h4] at h3
      exact h3.trans (mul_le_mul (fieldNorm_mono (Nat.zero_le _) _)
        (fieldNorm_mono (Nat.zero_le _) _) (Real.sqrt_nonneg _) hP)
    have h3 : fieldNorm e (k + 1) (v.1, v.2.2) ≤ fieldNorm e (k + 1) x.2 + |v.2.1| * P := by
      have h4 := fieldNorm_add_le he (k + 1) hx.2 (isSmoothField_smul hφ (-v.2.1))
      rw [fieldNorm_smul he (k + 1) hφ, abs_neg] at h4
      refine (congrArg (fieldNorm e (k + 1)) ?_).trans_le h4
      refine Prod.ext (by simp [hvx, toTangent]) (funext fun y => ?_)
      simp [hvx, toTangent, sub_eq_add_neg]
    have h4 : fieldNorm e k (w.1, fun y => w.2.2 y + w.2.1 • c.spinor y) ≤
        fieldNorm e k (w.1, w.2.2) + |w.2.1| * P := by
      have h5 := fieldNorm_add_le he k hw.1 (isSmoothField_smul hφ w.2.1)
      rw [fieldNorm_smul he k hφ] at h5
      refine ((congrArg (fieldNorm e k) ?_).trans_le h5).trans (by
        gcongr
        exact fieldNorm_mono (Nat.le_succ k) _)
      exact Prod.ext (by simp) rfl
    have h5 : fieldNorm e (k + 1) x.2 ≤
        |C| * ((1 + P) * (fieldNorm e k (w.1, w.2.2) + |w.2.1|)) := by
      have h6 : 0 ≤ fieldNorm e k (w.1, w.2.2) := Real.sqrt_nonneg _
      refine hxC.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (h4.trans ?_) (abs_nonneg C)))
      nlinarith [abs_nonneg w.2.1]
    calc fieldNorm e (k + 1) (v.1, v.2.2) + |v.2.1|
        ≤ (1 + P + P * P) * fieldNorm e (k + 1) x.2 := by nlinarith
      _ ≤ (1 + P + P * P) * (|C| * ((1 + P) * (fieldNorm e k (w.1, w.2.2) + |w.2.1|))) := by gcongr
      _ = _ := by ring

/-- **Non-degenerate critical points** are those at which zero is not in the spectrum of the
derivative of `V^σ + q^σ`: it is a bijection of the tangent space of the quotient by gauge, the
space of the smooth variations tangent to the blow-up modulo those tangent to the orbit. -/
theorem isNondegenerate_iff_bijective : IsNondegenerate he u q c ↔ IsCriticalPoint he u q c ∧
    ∀ w, IsTangent e c w → ∃ v, IsTangent e c v ∧ IsOrbitTangent he u c (hessian he u q c v - w) ∧
      ∀ v', IsTangent e c v' → IsOrbitTangent he u c (hessian he u q c v' - w) →
        IsOrbitTangent he u c (v' - v) := by
  refine ⟨fun hc => ⟨hc.1, fun w hw => ?_⟩, fun ⟨hc, h⟩ => ⟨hc, fun v hv hv' => ?_⟩⟩
  · obtain ⟨C, hC⟩ := hc.exists_sobolevInverse hu hu0 hq le_rfl
    obtain ⟨v, hv, h2, -⟩ := hC w hw
    refine ⟨v, hv, h2, fun v' hv' h' => hc.2 _ ?_ ?_⟩
    · simpa [sub_eq_add_neg] using isTangent_add_smul he hc.1.1 hv' hv (-1)
    · have h3 := hessian_add hu hu0 hq hc.1.1.1 hv'.1 (w := (-1 : ℝ) • v)
        (isSmoothField_smul hv.1 (-1))
      rw [hessian_smul, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h3
      rw [h3, ← sub_sub_sub_cancel_right _ _ w]
      exact h'.sub h2
  · obtain ⟨v₀, -, -, h1⟩ := h 0 ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩
    have h2 := h1 v hv (by simpa using hv')
    have h3 := h1 0 ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩ (by
      have h4 := hessian_smul (he := he) (u := u) (q := q) c 0 0
      rw [zero_smul, zero_smul] at h4
      rw [h4, sub_zero]
      exact ⟨0, contMDiff_const, by
        simpa using (gaugeDirection_smul (he := he) (u := u) c 0 (f := 0) contMDiff_const).symm⟩)
    simpa using h2.sub h3

end MonopoleFloer
