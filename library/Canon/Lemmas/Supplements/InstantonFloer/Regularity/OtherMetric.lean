/-
Regularity of order two of linearised equations for another metric, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.OrderSize
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.SliceZero
import Canon.Lemmas.FurtherProofs.Orbifold.PointIndex.FarOut
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.SliceMap

/-!
# Regularity of order two for another metric on an orbifold

Let a Riemannian metric on an orbifold be changed on a compact set.  The one-forms of class `L²_2`
are the same for the new metric.  So a one-form of class `L²_1` whose image under the linearised
equation for the new metric is of class `L²_1` is of class `L²_2`.

## Main result

* `Supplements.Orbifold.exists_toJet_eq`: regularity for the linearised equation.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open Set Manifold MeasureTheory Function
open FurtherProofs.InstantonKnot (ImaginaryForm Represents exists_clm_lift imaginaryPart
  imaginaryPart_toForm norm_imaginaryPart_le toForm)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.MetricBundle
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace Supplements.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {G : T.Stretch} {K : Set M}

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The sizes of a one-form with imaginary values and of the same form with quaternionic values. -/
private theorem orderSize_toForm (F : QuaternionBundle T) (m : ℕ) {w : M → ImaginaryForm 4}
    (hw : F.imaginaryForms.IsSmooth w) (x : M) :
    F.forms.orderSize m (fun y => toForm (w y)) x = F.imaginaryForms.orderSize m w x := by
  refine le_antisymm (QuaternionBundle.isParallel_toForm.orderSize_le
    (fun a => (toForm.norm_map a).le) m hw x) ?_
  have h := QuaternionBundle.isParallel_imaginaryPart.orderSize_le norm_imaginaryPart_le m
    (QuaternionBundle.isParallel_toForm.isSmooth hw) x
  simpa only [LinearIsometry.coe_toLinearMap, ContinuousLinearMap.coe_coe, imaginaryPart_toForm]
    using h

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The sizes of values with imaginary coefficients and of the same values with quaternionic
coefficients. -/
private theorem orderSize_toForm_values (F : QuaternionBundle T) (m : ℕ) {w : M → ImaginaryForm 4}
    (hw : F.imaginaryValues.IsSmooth w) (x : M) :
    F.values.orderSize m (fun y => toForm (w y)) x = F.imaginaryValues.orderSize m w x := by
  refine le_antisymm (QuaternionBundle.isParallel_toForm_values.orderSize_le
    (fun a => (toForm.norm_map a).le) m hw x) ?_
  have h := (isParallel_projection (F.isInvariant_imaginary.tensor T.values)).orderSize_le
    norm_imaginaryPart_le m (QuaternionBundle.isParallel_toForm_values.isSmooth hw) x
  have h1 (y : M) : imaginaryPart (toForm (w y)) = w y := imaginaryPart_toForm (w y)
  refine le_trans (le_of_eq ?_) h
  exact congrArg (fun u => F.imaginaryValues.orderSize m u x) (funext fun y => (h1 y).symm)

/-- **Values of class `L²_1` for another metric** are of class `L²_1`. -/
private theorem exists_valueMap (F : QuaternionBundle T) (hK : IsCompact K)
    (h1 : ∀ x ∉ K, G.toFun x = 1) {c : ℝ≥0}
    (hc : (T.stretch G).volume ≤ (c : ℝ≥0∞) • T.volume) (hc1 : 1 ≤ c)
    {v : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 (T.stretch G).volume}
    (hv : ∀ f, v f =ᵐ[(T.stretch G).volume] f) :
    ∃ b : F.imaginaryValues.jets →L[ℝ] (F.stretch G).imaginaryValues.jets,
      ∀ J, (F.stretch G).imaginaryValues.jetValue (b J) = v (F.imaginaryValues.jetValue J) := by
  obtain ⟨C, hC⟩ := exists_orderSize_values_le hK h1 1 F.toMetricBundle
  refine exists_clm_lift (F.stretch G).imaginaryValues.injective_jetValue
    (v ∘L F.imaginaryValues.jetValue) (e := F.imaginaryValues.toJet.toLinearMap ∘ₗ
      F.imaginaryValues.testJet) F.imaginaryValues.denseRange_toJet_testJet
    (C := 2 * (C * (c * 2))) fun w => ?_
  have hw := (isSecondJet_testJet w).fst
  have hw' : (F.stretch G).imaginaryValues.IsSmooth w.1 := w.2.1
  obtain ⟨L, hL⟩ := hw'.exists_isJet w.2.2
  refine ⟨L, Lp.ext ?_, ?_⟩
  · have h2 := (Measure.absolutelyContinuous_of_le_smul hc).ae_le hw.fst_ae_eq
    filter_upwards [hL.fst_ae_eq, h2, hv (F.imaginaryValues.jetValue
      (F.imaginaryValues.toJet (F.imaginaryValues.testJet w)))] with x h3 h4 h5
    exact h3.trans (h4.symm.trans h5.symm)
  have h2 (x : M) : (F.stretch G).imaginaryValues.orderSize 1 w.1 x ≤
      C * F.imaginaryValues.orderSize 1 w.1 x := by
    rw [← orderSize_toForm_values F 1 w.2.1, ← orderSize_toForm_values (F.stretch G) 1 hw']
    exact hC _ (QuaternionBundle.isParallel_toForm_values.isSmooth w.2.1) x
  have h4 : ‖L‖ₑ ≤ (2 * (C * (c * 2)) : ℝ≥0) *
      ‖F.imaginaryValues.toJet (F.imaginaryValues.testJet w)‖ₑ := by
    refine hL.enorm_le_orderSize.trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]
    refine mul_le_mul_right ((eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := C)
      (g := F.imaginaryValues.orderSize 1 w.1) (ae_of_all _ fun x => h2 x) 2).trans ?_) _
    rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul_right ((FurtherProofs.PropertyP.eLpNorm_le_mul_of_le_smul hc hc1
      one_le_two _).trans ?_) _
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right hw.eLpNorm_orderSize_le _
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm] at h4
  exact_mod_cast h4

/-- **One-forms of class `L²_2` for another metric** are of class `L²_2`. -/
private theorem exists_secondJetMap (hK : IsCompact K) (h1 : ∀ x ∉ K, G.toFun x = 1)
    {e : F.imaginaryForms.jets ≃L[ℝ] (F.stretch G).imaginaryForms.jets}
    (he : ∀ (J : (F.stretch G).imaginaryForms.jets) (w : M → ImaginaryForm 4),
      (F.stretch G).imaginaryForms.IsJet J.1 w →
        F.imaginaryForms.IsJet (e.symm J).1 fun x => G.inv.formMap x (w x)) :
    ∃ b : (F.stretch G).imaginaryForms.secondJets →L[ℝ] F.imaginaryForms.secondJets,
      ∀ L, F.imaginaryForms.toJet (b L) = e.symm ((F.stretch G).imaginaryForms.toJet L) := by
  obtain ⟨C, hC⟩ := exists_orderSize_le_components hK h1 2 F.toMetricBundle
  obtain ⟨-, C', hC'⟩ := F.exists_isJetField_formMap hK h1
  refine exists_clm_lift F.imaginaryForms.injective_toJet (e.symm.toContinuousLinearMap ∘L
    (F.stretch G).imaginaryForms.toJet) (F.stretch G).imaginaryForms.denseRange_testJet
    (C := 4 * (C' * (C * 3))) fun w => ?_
  have hw := isSecondJet_testJet w
  have hu := he ((F.stretch G).imaginaryForms.toJet ((F.stretch G).imaginaryForms.testJet w)) w.1
    hw.fst
  obtain ⟨L, hL⟩ := hu.isSmooth.exists_isSecondJet (w.2.2.mono fun x hx h => hx
    ((congrArg (G.inv.formMap x) h).trans (map_zero _)))
  refine ⟨L, Subtype.ext (hL.fst.eq hu), ?_⟩
  have h2 (x : M) : F.imaginaryForms.orderSize 2 (fun x => G.inv.formMap x (w.1 x)) x ≤
      C * (F.stretch G).imaginaryForms.orderSize 2 w.1 x := by
    have h3 : G.components (fun y => toForm (G.inv.formMap y (w.1 y))) = fun y => toForm (w.1 y) :=
      funext fun y => by
        rw [← G.componentMap_apply, ← G.toForm_formMap, G.formMap_formMap_inv]
    rw [← orderSize_toForm F 2 hu.isSmooth, ← orderSize_toForm (F.stretch G) 2 w.2.1, ← h3]
    exact hC _ (QuaternionBundle.isParallel_toForm.isSmooth hu.isSmooth) x
  have h4 : ‖L‖ₑ ≤ (4 * (C' * (C * 3)) : ℝ≥0) *
      ‖(F.stretch G).imaginaryForms.testJet w‖ₑ := by
    refine hL.enorm_le_orderSize.trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]
    refine mul_le_mul_right ((FurtherProofs.PropertyP.eLpNorm_le_mul_of_le_smul hC'.volume_le
      hC'.one_le one_le_two _).trans ?_) _
    rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul_right ((eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := C)
      (g := (F.stretch G).imaginaryForms.orderSize 2 w.1) (ae_of_all _ fun x => h2 x) 2).trans ?_) _
    rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right hw.eLpNorm_orderSize_le _
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm] at h4
  exact_mod_cast h4

/-- The first derivatives of a connection in the frames of another metric. -/
private theorem exists_orderSize_components_le (hK : IsCompact K) (h1 : ∀ x ∉ K, G.toFun x = 1)
    {A : M → FormSpace} (hA : F.IsConnection A) {k : ℝ≥0}
    (hk : ∀ x, F.forms.orderSize 1 A x ≤ k) :
    ∃ k' : ℝ≥0, ∀ x, (F.stretch G).forms.orderSize 1 (G.components A) x ≤ k' := by
  obtain ⟨⟨C, hC⟩, -⟩ := F.toMetricBundle.exists_isJetField_forms hK h1
  refine ⟨C * k + C * (k + k), fun x => ?_⟩
  have h2 : ‖A x‖ₑ ≤ k := (F.forms.enorm_le_orderSize 1 A x).trans (hk x)
  have h3 : ‖F.forms.gradient A x‖ₑ ≤ k := by
    refine le_trans ?_ (hk x)
    rw [orderSize_succ, orderSize_zero]
    exact le_add_self
  have h4 : (fun y => G.componentMap ℍ[ℝ] y (A y)) = G.components A :=
    funext fun y => G.componentMap_apply A y
  have h5 := hC.norm_gradient_le x hA.1
  have h6 := ((G.componentMap ℍ[ℝ] x).le_of_opNorm_le (hC.norm_le x) (A x))
  rw [G.componentMap_apply] at h6
  rw [h4] at h5
  simp only [enorm_eq_nnnorm, ENNReal.coe_le_coe] at h2 h3
  have h7 : ‖G.components A x‖₊ ≤ C * k :=
    (show ‖G.components A x‖₊ ≤ C * ‖A x‖₊ from h6).trans (mul_le_mul_right h2 _)
  have h8 : ‖(F.stretch G).forms.gradient (G.components A) x‖₊ ≤ C * (k + k) :=
    (show _ ≤ C * (‖F.forms.gradient A x‖₊ + ‖A x‖₊) from h5).trans
      (mul_le_mul_right (add_le_add h3 h2) _)
  rw [orderSize_succ, orderSize_zero, enorm_eq_nnnorm, enorm_eq_nnnorm]
  exact_mod_cast add_le_add h7 h8

/-- **Regularity of order two** of the linearised equation for another metric. -/
theorem exists_toJet_eq {τ τ₁ : M → ℝ} (hτ : T.IsExhaustion τ)
    (hτ₁ : IsSecondExhaustion (T.stretch G) τ₁) {N N' : ℝ}
    (hN : (F.stretch G).imaginaryForms.IsCurvatureBound N)
    (hN' : (F.stretch G).imaginaryForms.forms.IsCurvatureBound N') {C S : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) (hS : (T.stretch G).IsSobolevPiece univ S)
    (hK : IsCompact K) (h1 : ∀ x ∉ K, G.toFun x = 1) {P : Perturbation F} {A : M → FormSpace}
    (hA : F.IsConnection A) {k : ℝ≥0} (hk : ∀ x, F.forms.orderSize 1 A x ≤ k)
    {D : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hD : ∀ (J : F.imaginaryForms.jets) w, F.imaginaryForms.IsJet J.1 w →
      Represents (D J) ((F.stretch G).deformation (G.components A)
        (G.components fun y => toForm (w y)) + P.deriv A fun y => toForm (w y)))
    {J : F.imaginaryForms.jets} {J' : F.imaginaryValues.jets}
    (h : D J = F.imaginaryValues.jetValue J') : ∃ L, F.imaginaryForms.toJet L = J := by
  obtain ⟨b, hb⟩ := P.exists_derivJets hτ hA hk hC
  obtain ⟨⟨B, hB⟩, -⟩ := F.exists_isJetField_formMap hK h1
  obtain ⟨e, he, he'⟩ := F.exists_jetEquiv_formMap hK h1
  obtain ⟨m, hm⟩ := exists_secondJetMap hK h1 he'
  obtain ⟨v, -, hv⟩ := FurtherProofs.PropertyP.exists_lpMap (W := ImaginaryForm 4) hB.volume_le
    hB.one_le (B := fun _ => ContinuousLinearMap.id ℝ (ImaginaryForm 4)) aestronglyMeasurable_const
      (b := 1) fun _ => ContinuousLinearMap.norm_id_le
  obtain ⟨u, hu⟩ := exists_valueMap F hK h1 hB.volume_le hB.one_le hv
  have hA₁ := (F.isConnection_components G).2 hA
  obtain ⟨k₁, hk₁⟩ := exists_orderSize_components_le hK h1 hA hk
  have hb₁ : ∃ K, ∀ x, ‖G.components A x‖ ≤ K := ⟨k₁, fun x => enorm_le_coe.1
    (((F.stretch G).forms.enorm_le_orderSize 1 _ x).trans (hk₁ x))⟩
  have hC₁ := (F.stretch G).imaginaryForms.isEmbedded hS
  obtain ⟨Φ, hΦ, hΦ'⟩ := (Perturbation.hasSmoothBounds_zero
    (F := F.stretch G)).isSmoothTerm.exists_contDiff_sliceMap hA₁ hk₁ hb₁ hC₁ hS
  have h2 := Perturbation.isRegularRestriction hτ₁ hN hN' hA₁ hk₁ hb₁ hC₁
    (hΦ.differentiable (by simp) 0) hΦ'
  have key (J : F.imaginaryForms.jets) : v (D J - P.valueDeriv hA hC (F.imaginaryForms.jetValue J)) =
      (0 : Perturbation (F.stretch G)).sliceDeriv hA₁ hb₁ hC₁ 0 (e J) := by
    refine jets_induction (P := fun J => v (D J - P.valueDeriv hA hC
      (F.imaginaryForms.jetValue J)) = (0 : Perturbation (F.stretch G)).sliceDeriv hA₁ hb₁ hC₁ 0
        (e J)) (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Lp.ext ?_) J
    have h3 : (fun y => toForm (G.formMap y (w y))) = G.components fun y => toForm (w y) :=
      funext fun y => (G.toForm_formMap y (w y)).trans
        (G.componentMap_apply (fun y => toForm (w y)) y)
    have h4 := Perturbation.toForm_sliceDeriv (P := (0 : Perturbation (F.stretch G))) hA₁ hb₁ hC₁
      (he J w hJ)
    rw [h3] at h4
    have hac := hB.absolutelyContinuous.ae_le
    filter_upwards [hac (hD J w hJ), hac (P.toForm_valueDeriv hA hC hJ), hv (D J - P.valueDeriv hA
      hC (F.imaginaryForms.jetValue J)), h4, hac (Lp.coeFn_sub (D J) (P.valueDeriv hA hC
        (F.imaginaryForms.jetValue J)))] with x h5 h6 h7 h8 h9
    refine toForm.injective ((congrArg toForm (h7.trans h9)).trans (Eq.trans ?_ h8.symm))
    refine ((map_sub toForm _ _).trans (congrArg₂ (· - ·) h5 h6)).trans ?_
    exact (add_sub_cancel_right _ _).trans (add_zero _).symm
  obtain ⟨L, hL⟩ := h2.exists_eq (x := e J) (y := u (J' - b J)) (by
    rw [← key, hu, map_sub F.imaginaryValues.jetValue, h, hb])
  exact ⟨m L, by rw [hm, hL, e.symm_apply_apply]⟩

end Supplements.Orbifold
