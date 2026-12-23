/-
Integrals over the coordinates of the last point when forgetting it multiplies two scales.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.FillFree
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Scale

/-!
# The fibre of forgetting the last point

If forgetting the last point multiplies two relative scales `t` and `τ` to one scale `r`, the
fibre over coordinates with positive scales is given by `τ` and the other coordinates of the last
point, with `t = r / τ`.  The derivative of this map has a part of rank one with the factor
`1 / τ`, so the integral over the fibre is a radial integral, and it is smooth up to the
logarithms of the scales that remain, `log r` included.  With the case of a projection this gives
such a parametrization of the fibre in all cases.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterTree.IsFill`: a parametrization of the fibre.

## Main results

* `QuantisationTheory.BVBFV.ClusterTree.exists_fill`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Function
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

namespace ClusterTree

variable {n m : ℕ} {T : ClusterTree n (m + 1)}

/-- `par` gives the coordinates with positive relative scales by those without the last point and
those of the last point. -/
structure IsFill (hT : T.IsForgettable)
    (par : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
      Fin (m + 1) → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Positivity is open. -/
  isOpen_preimage : IsOpen (par ⁻¹' T.posCoords)
  /-- The map is smooth there. -/
  contDiffOn : ContDiffOn ℝ ∞ par (par ⁻¹' T.posCoords)
  /-- It is a section of forgetting. -/
  forget_eq : ∀ z, par z ∈ T.posCoords → T.forgetCoords hT (par z) = z.1
  /-- The last coordinates are the given ones. -/
  last_eq : ∀ z, par z ∈ T.posCoords → par z (Fin.last m) = z.2
  /-- It gives back every coordinate vector with positive scales. -/
  eq_self : ∀ q ∈ T.posCoords, par (T.forgetCoords hT q, q (Fin.last m)) = q

/-- A fibre integral over a parametrization is integrable and smooth up to logarithms. -/
def IsLogFill (hT : T.IsForgettable) (r : ℕ)
    (par : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
      Fin (m + 1) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (η : (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) →
      (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ),
    ContDiff ℝ ∞ η → HasCompactSupport η → ∀ p : T.Node → ℕ,
    (∀ Q ∈ (T.forget hT).posCoords,
      IntegrableOn (T.fillIntegrand par η p Q) (T.fillSet par Q)) ∧
    IsLogSmoothOn (T.forget hT).logScales univ (T.forget hT).posCoords fun Q =>
      ∫ a in T.fillSet par Q, T.fillIntegrand par η p Q a

/-- A projection is filled by the free coordinates. -/
theorem isFill_appendLast {hT : T.IsForgettable}
    (h : ∀ q, T.forgetCoords hT q = fun i => q i.castSucc) :
    T.IsFill hT (appendLast m (EuclideanSpace ℝ (Fin n))) where
  isOpen_preimage := T.isOpen_posCoords.preimage (appendLast m _).continuous
  contDiffOn := (appendLast m (EuclideanSpace ℝ (Fin n))).contDiff.contDiffOn
  forget_eq z _ := by
    rw [h]
    funext i
    simp [appendLast_apply]
  last_eq z _ := by simp [appendLast_apply]
  eq_self q _ := by
    rw [h, appendLast_apply]
    exact Fin.snoc_init_self q

/-- **Filling when two scales are multiplied.** -/
theorem exists_fill_insert {hT : T.IsForgettable} {C W : T.Node} {j : Fin m}
    (hW : T.axisPoint W = Fin.last m) (hC : T.axisPoint C = j.castSucc)
    (h : ∀ q i, T.forgetCoords hT q i = if i = j then q i.castSucc +
      (q i.castSucc (T.axisComp C) * q (Fin.last m) (T.axisComp W) -
        q i.castSucc (T.axisComp C)) • EuclideanSpace.single (T.axisComp C) 1
      else q i.castSucc) :
    ∃ par, T.IsFill hT par ∧ ∀ r, IsLogFill hT r par := by
  classical
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_pos (T.axisComp W).pos).symm⟩
  set cC := T.axisComp C
  set b := T.axisComp W
  let e₀ : Fin m → (EuclideanSpace ℝ (Fin (n' + 1))) := Pi.single j (EuclideanSpace.single cC (1 : ℝ))
  let e : Fin (m + 1) → (EuclideanSpace ℝ (Fin (n' + 1))) := appendLast m (EuclideanSpace ℝ (Fin (n' + 1))) (e₀, 0)
  let ℓ₁ : (Fin m → (EuclideanSpace ℝ (Fin (n' + 1)))) × (EuclideanSpace ℝ (Fin (n' + 1))) →L[ℝ] ℝ :=
    (EuclideanSpace.proj cC).comp ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _))
  let ℓ₂ : (Fin m → (EuclideanSpace ℝ (Fin (n' + 1)))) × (EuclideanSpace ℝ (Fin (n' + 1))) →L[ℝ] ℝ :=
    (EuclideanSpace.proj b).comp (ContinuousLinearMap.snd ℝ _ _)
  let P : (Fin m → (EuclideanSpace ℝ (Fin (n' + 1)))) × (EuclideanSpace ℝ (Fin (n' + 1))) →L[ℝ] Fin (m + 1) → (EuclideanSpace ℝ (Fin (n' + 1))) :=
    appendLast m (EuclideanSpace ℝ (Fin (n' + 1))) - ℓ₁.smulRight e
  have hℓ₁ : ∀ z, ℓ₁ z = z.1 j cC := fun z => rfl
  have hℓ₂ : ∀ z, ℓ₂ z = z.2 b := fun z => rfl
  have hlast : ∀ z (σ : ℝ), (P z + σ • e) (Fin.last m) = z.2 := fun z σ => by
    simp [P, e, appendLast_apply]
  have hold : ∀ z (σ : ℝ) i c, (P z + σ • e) i.castSucc c =
      if i = j ∧ c = cC then σ else z.1 i c := fun z σ i c => by
    by_cases hi : i = j
    · subst hi
      by_cases hc : c = cC <;> simp [P, e, e₀, appendLast_apply, hℓ₁, hc]
    · simp [P, e, e₀, appendLast_apply, hi]
  have hslot : ∀ q i c, T.forgetCoords hT q i c =
      if i = j ∧ c = cC then q i.castSucc c * q (Fin.last m) b else q i.castSucc c :=
    fun q i c => by
    rw [h]
    by_cases hi : i = j
    · subst hi
      by_cases hc : c = cC <;> simp [hc]
    · simp [hi]
  set par := fun z : (Fin m → (EuclideanSpace ℝ (Fin (n' + 1)))) × (EuclideanSpace ℝ (Fin (n' + 1))) => P z + (ℓ₁ z * (ℓ₂ z)⁻¹) • e
  have hτ : ∀ z, par z ∈ T.posCoords → 0 < z.2 b := fun z hz => by
    simpa [relScale, hW, par, hlast] using hz W
  -- the nodes keep their slots, `C` gives the product
  obtain ⟨UC, hUC, hUCc⟩ : ∃ UC : (T.forget hT).Node,
      (T.forget hT).axisPoint UC = j ∧ (T.forget hT).axisComp UC = cC := by
    obtain ⟨U, q, h0, hq⟩ := T.exists_forget_slot_eq_zero hT C hC (Fin.castSucc_ne_last j)
    rw [hslot] at h0
    split_ifs at h0 with hs
    · exact ⟨U, hs⟩
    · exact absurd ⟨Fin.castSucc_injective _ (hq _ _ h0).1, (hq _ _ h0).2⟩ hs
  have hkeep : ∀ S : {S : T.Node // S ≠ C ∧ S ≠ W}, ∃ U : (T.forget hT).Node,
      ((T.forget hT).axisPoint U).castSucc = T.axisPoint S.1 ∧
        (T.forget hT).axisComp U = T.axisComp S.1 ∧
        ¬ ((T.forget hT).axisPoint U = j ∧ (T.forget hT).axisComp U = cC) := by
    rintro ⟨S, hSC, hSW⟩
    have hne : T.axisPoint S ≠ Fin.last m := fun e => hSW (axisPoint_injective (e.trans hW.symm))
    obtain ⟨U, q, h0, hq⟩ := T.exists_forget_slot_eq_zero hT S rfl hne
    rw [hslot] at h0
    split_ifs at h0 with hs
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · exact absurd (axisPoint_injective (((hs.1 ▸ (hq _ _ h0).1).symm).trans hC.symm)) hSC
      · exact absurd (hq _ _ h0).1.symm hne
    · exact ⟨U, (hq _ _ h0).1, (hq _ _ h0).2, hs⟩
  choose U hU hUc hUne using hkeep
  have hscale : ∀ z (S : {S : T.Node // S ≠ C ∧ S ≠ W}),
      T.relScale (par z) S.1 = (T.forget hT).relScale z.1 (U S) := fun z S => by
    simp only [relScale, par, ← hU S, ← hUc S, hold, if_neg (hUne S)]
  have hscaleC : ∀ z, T.relScale (par z) C = ℓ₁ z * (ℓ₂ z)⁻¹ := fun z => by
    simp only [relScale, par, hC]
    rw [hold]
    exact if_pos ⟨rfl, rfl⟩
  have hscaleW : ∀ z, T.relScale (par z) W = z.2 b := fun z => by
    simp only [relScale, par, hW, hlast]
    rfl
  have hopen : IsOpen (par ⁻¹' T.posCoords) := by
    have hcont : ContinuousOn par {z | 0 < ℓ₂ z} := by
      exact (P.continuous.continuousOn).add (((ℓ₁.continuous.continuousOn).mul
        (ℓ₂.continuous.continuousOn.inv₀ fun z hz => hz.ne')).smul continuousOn_const)
    rw [show par ⁻¹' T.posCoords = {z | 0 < ℓ₂ z} ∩ par ⁻¹' T.posCoords from
      (inter_eq_right.2 fun z hz => hτ z hz).symm]
    exact hcont.isOpen_inter_preimage (isOpen_lt continuous_const ℓ₂.continuous) T.isOpen_posCoords
  refine ⟨par, ⟨hopen, ?_, fun z hz => ?_, fun z _ => hlast _ _, fun q hq => ?_⟩, ?_⟩
  · exact P.contDiff.contDiffOn.add (((ℓ₁.contDiff.contDiffOn).mul
      (ℓ₂.contDiff.contDiffOn.inv fun z hz => (hτ z hz).ne')).smul contDiffOn_const)
  · funext i
    refine PiLp.ext fun c => ?_
    rw [hslot]
    simp only [par, hold, hlast]
    split_ifs with hs
    · rw [hℓ₁, hℓ₂, hs.1, hs.2, mul_assoc, inv_mul_cancel₀ (hτ z hz).ne', mul_one]
    · rfl
  · funext i
    induction i using Fin.lastCases with
    | last => simp only [par, hlast]
    | cast i =>
      refine PiLp.ext fun c => ?_
      simp only [par, hold, hℓ₁, hℓ₂, hslot]
      have hb : 0 < q (Fin.last m) b := by simpa [relScale, hW] using hq W
      by_cases hs : i = j ∧ c = cC
      · obtain ⟨rfl, rfl⟩ := hs
        simp [hb.ne']
      · simp [hs]
  intro r η hη hηc p
  obtain ⟨R₀, hR₀⟩ : ∃ R, ∀ q ∈ tsupport η, ‖q‖ ≤ R := hηc.isCompact.isBounded.exists_norm_le
  set R := max R₀ 1
  have hR : 0 < R := one_pos.trans_le (le_max_right _ _)
  -- the integrand times the scale of the last point
  let K : ℝ → ((Fin m → (EuclideanSpace ℝ (Fin (n' + 1)))) × (EuclideanSpace ℝ (Fin (n' + 1))) →L[ℝ] ℝ) := fun σ => ℓ₁ - σ • ℓ₂
  set f₀ := fun z : ((Fin m → (EuclideanSpace ℝ (Fin (n' + 1)))) × (EuclideanSpace ℝ (Fin (n' + 1)))) × ℝ =>
    ℓ₂ z.1 • lastSlot ((η (P z.1 + z.2 • e)).compContinuousLinearMap P) +
      (lastSlot ((η (P z.1 + z.2 • e)).compContinuousLinearMap (P + (K z.2).smulRight e)) -
        lastSlot ((η (P z.1 + z.2 • e)).compContinuousLinearMap P))
  have hf₀ : ContDiff ℝ ∞ f₀ := by
    have hq : ContDiff ℝ ∞ fun z : ((Fin m → (EuclideanSpace ℝ (Fin (n' + 1)))) × (EuclideanSpace ℝ (Fin (n' + 1)))) × ℝ => η (P z.1 + z.2 • e) :=
      hη.comp ((P.contDiff.comp contDiff_fst).add (contDiff_snd.smul contDiff_const))
    have hK : ContDiff ℝ ∞ fun z : ((Fin m → (EuclideanSpace ℝ (Fin (n' + 1)))) × (EuclideanSpace ℝ (Fin (n' + 1)))) × ℝ => P + (K z.2).smulRight e :=
      contDiff_const.add ((contDiff_const.sub (contDiff_snd.smul contDiff_const)).smulRight
        contDiff_const)
    have hl := (lastSlot (n := n' + 1) (r := r) (X := Fin m → (EuclideanSpace ℝ (Fin (n' + 1))))).contDiff (n := ∞)
    have h1 := hl.comp (Manifold.contDiff_alternating_compContinuousLinearMap.comp
      (hq.prodMk (contDiff_const (c := P))))
    exact ((ℓ₂.contDiff.comp contDiff_fst).smul h1).add
      ((hl.comp (Manifold.contDiff_alternating_compContinuousLinearMap.comp (hq.prodMk hK))).sub h1)
  have hzero : ∀ Q a σ, (¬ ∀ c, |a c| ≤ R) ∨ R < |σ| → f₀ ((Q, a), σ) = 0 := by
    intro Q a σ hout
    have h0 : η (P (Q, a) + σ • e) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
      have hn := (hR₀ _ hm).trans (le_max_left R₀ 1)
      rcases hout with hout | hout
      · refine hout fun c => ?_
        have h1 := (norm_le_pi_norm (P (Q, a) + σ • e) (Fin.last m)).trans hn
        rw [hlast] at h1
        exact ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le a c)).trans h1
      · have h1 := ((PiLp.norm_apply_le _ cC).trans
          (norm_le_pi_norm (P (Q, a) + σ • e) j.castSucc)).trans hn
        rw [hold, if_pos ⟨rfl, rfl⟩, Real.norm_eq_abs] at h1
        exact hout.not_ge h1
    simp only [f₀, h0]
    exact ContinuousAlternatingMap.ext fun v => by simp [lastSlot_apply]
  set c₀ := fun Q : Fin m → (EuclideanSpace ℝ (Fin (n' + 1))) =>
    ∏ S : {S : T.Node // S ≠ C ∧ S ≠ W}, (T.forget hT).logScales (U S) Q ^ p S.1
  set coef := fun r₁ τ : ℝ => Real.log τ ^ p W * Real.log (r₁ / τ) ^ p C / τ
  have hset : ∀ Q ∈ (T.forget hT).posCoords, T.fillSet par Q = {a | 0 < a b} := by
    intro Q hQ
    ext a
    refine ⟨fun ha => hτ (Q, a) ha, fun ha S => ?_⟩
    by_cases hSC : S = C
    · subst hSC
      rw [hscaleC]
      have h1 : 0 < Q j cC := by simpa [relScale, hUC, hUCc] using hQ UC
      exact mul_pos h1 (inv_pos.2 ha)
    by_cases hSW : S = W
    · subst hSW
      rw [hscaleW]
      exact ha
    · exact hscale (Q, a) ⟨S, hSC, hSW⟩ ▸ hQ (U ⟨S, hSC, hSW⟩)
  have hCW : C ≠ W := fun e => Fin.castSucc_ne_last j (hC.symm.trans (e ▸ hW))
  have hint : ∀ Q a, 0 < a b → T.fillIntegrand par η p Q a =
      c₀ Q • coef (Q j cC) (a b) • f₀ ((Q, a), Q j cC / a b) := by
    intro Q a ha
    set τ := a b
    set σ := Q j cC * τ⁻¹
    have hd : HasFDerivAt par (P + τ⁻¹ • (K σ).smulRight e) (Q, a) := by
      have h1 := ((ℓ₁.hasFDerivAt (x := (Q, a))).mul
        ((hasFDerivAt_inv (show ℓ₂ (Q, a) ≠ 0 from ha.ne')).comp (Q, a) ℓ₂.hasFDerivAt)).smul_const e
      refine (P.hasFDerivAt.add h1).congr_fderiv (congrArg (P + ·) ?_)
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, K, sub_apply,
        add_apply, smul_eq_mul, smul_smul, hℓ₁, hℓ₂, τ, σ]
      congr 1
      simp only [comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hℓ₂,
        ContinuousLinearMap.comp_apply]
      ring
    have hpar : par (Q, a) = P (Q, a) + σ • e := rfl
    rw [fillIntegrand, hd.fderiv, compContinuousLinearMap_add_smul_smulRight, map_add, map_smul,
      map_sub, hpar]
    have hprod : ∏ S, T.logScales S (P (Q, a) + σ • e) ^ p S =
        c₀ Q * (Real.log τ ^ p W * Real.log (Q j cC / τ) ^ p C) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun S : T.Node => S ≠ C ∧ S ≠ W)]
      congr 1
      · exact Finset.prod_congr rfl fun S _ => by rw [logScales, ← hpar, hscale, logScales]
      · rw [← Finset.prod_subtype (p := fun S : T.Node => ¬(S ≠ C ∧ S ≠ W)) {C, W}
          (fun S => by simp [or_iff_not_imp_left]) fun S => T.logScales S (P (Q, a) + σ • e) ^ p S,
          Finset.prod_pair hCW, logScales, logScales, ← hpar, hscaleC, hscaleW, mul_comm,
          div_eq_mul_inv]
        rfl
    rw [hprod, mul_smul]
    congr 1
    simp only [coef, f₀, ← div_eq_mul_inv, σ, hℓ₂]
    rw [div_eq_mul_inv (_ * _) τ, mul_smul _ τ⁻¹]
    congr 1
    rw [smul_add τ⁻¹, smul_smul τ⁻¹, inv_mul_cancel₀ ha.ne', one_smul]
  -- the radial function
  set box : Set (Fin n' → ℝ) := univ.pi fun _ => Icc (-R) R
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hw : Integrable (box.indicator fun _ => (1 : ℝ)) :=
    (continuous_const.continuousOn.integrableOn_compact hbox).integrable_indicator
      hbox.measurableSet
  set f : (Fin m → (EuclideanSpace ℝ (Fin (n' + 1)))) × ℝ × ℝ → (Fin m → (EuclideanSpace ℝ (Fin (n' + 1)))) [⋀^Fin r]→L[ℝ] ℝ := fun z =>
    ∫ a, box.indicator (fun _ => (1 : ℝ)) a • f₀ ((z.1, insertComp b z.2.1 a), z.2.2)
  have hf : ContDiff ℝ ∞ f := contDiff_integral_weight_smul hw hbox
    (fun a ha => indicator_of_notMem ha _)
    (G := fun z : ((Fin m → (EuclideanSpace ℝ (Fin (n' + 1)))) × ℝ × ℝ) × (Fin n' → ℝ) =>
      f₀ ((z.1.1, insertComp b z.1.2.1 z.2), z.1.2.2))
    (hf₀.comp (((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_insertComp b).comp (((contDiff_fst.comp contDiff_snd).comp contDiff_fst).prodMk
        contDiff_snd))).prodMk ((contDiff_snd.comp contDiff_snd).comp contDiff_fst)))
  have hsup : VanishesOffSquare R f := by
    intro z τ σ hout
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun a => ?_)
    rcases hout with hout | hout
    · simp only [Pi.zero_apply, hzero z (insertComp b τ a) σ (Or.inl fun h' => hout.not_ge
        (by simpa [insertComp_self] using h' b)), smul_zero]
    · simp only [Pi.zero_apply, hzero z (insertComp b τ a) σ (Or.inr hout), smul_zero]
  obtain ⟨g, hg, hexp⟩ := hasLogExpansion_integral_Ioi (p W) (p C) hf hsup
  have hmeas : MeasurableSet {a : (EuclideanSpace ℝ (Fin (n' + 1))) | 0 < a b} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj b).continuous).measurableSet
  have hI : ∀ Q : Fin m → (EuclideanSpace ℝ (Fin (n' + 1))), 0 < Q j cC → IntegrableOn
      (fun a : (EuclideanSpace ℝ (Fin (n' + 1))) => coef (Q j cC) (a b) • f₀ ((Q, a), Q j cC / a b)) {a : (EuclideanSpace ℝ (Fin (n' + 1))) | 0 < a b} := by
    intro Q hr
    set Kc : Set (EuclideanSpace ℝ (Fin (n' + 1))) := {a | ∀ c, |a c| ≤ R} ∩ {a | Q j cC / R ≤ a b}
    have hKc : IsCompact Kc := (isCompact_box R).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj b).continuous)
    have hpos : ∀ a ∈ Kc, 0 < a b := fun a ha => (div_pos hr hR).trans_le ha.2
    refine IntegrableOn.of_forall_sdiff_eq_zero (ContinuousOn.integrableOn_compact hKc ?_) hmeas
      fun a ha => ?_
    · have hb : ContinuousOn (fun a : (EuclideanSpace ℝ (Fin (n' + 1))) => a b) Kc := (EuclideanSpace.proj b).continuous.continuousOn
      refine ((((hb.log fun a ha => (hpos a ha).ne').pow _).mul
        (((continuousOn_const.div hb fun a ha => (hpos a ha).ne').log fun a ha =>
          (div_pos hr (hpos a ha)).ne').pow _)).div hb fun a ha => (hpos a ha).ne').smul ?_
      exact hf₀.continuous.comp_continuousOn
        ((continuousOn_const.prodMk continuousOn_id).prodMk
          (continuousOn_const.div hb fun a ha => (hpos a ha).ne'))
    · refine smul_eq_zero_of_right _ (hzero _ _ _ ?_)
      by_contra hh
      push Not at hh
      refine ha.2 ⟨hh.1, ?_⟩
      have h2 := hh.2
      rw [abs_of_pos (div_pos hr ha.1), div_le_iff₀ ha.1] at h2
      show Q j cC / R ≤ a b
      rw [div_le_iff₀ hR]
      linarith
  refine ⟨fun Q hQ => ?_, ?_⟩
  · rw [hset Q hQ]
    have h1 := (hI Q (by simpa [relScale, hUC, hUCc] using hQ UC)).smul (c₀ Q)
    exact IntegrableOn.congr_fun h1 (fun a ha => (hint Q a ha).symm) hmeas
  refine ((IsLogSmoothOn.finsetProd (s := univ) Finset.univ fun S _ =>
    (isLogSmoothOn_apply (U S)).pow (p S.1)).smul (IsLogSmoothOn.finsetSum
      (Finset.range (p W + p C + 2)) fun i _ => ((isLogSmoothOn_apply UC).pow i).smul
        (isLogSmoothOn_of_contDiffOn ((hg i).comp
          (contDiff_id.prodMk ((EuclideanSpace.proj cC).contDiff.comp
            (contDiff_apply ℝ (EuclideanSpace ℝ (Fin (n' + 1))) j)))).contDiffOn))).congr fun Q hQ => ?_
  have hr : 0 < Q j cC := by simpa [relScale, hUC, hUCc] using hQ UC
  have hlog : (T.forget hT).logScales UC Q = Real.log (Q j cC) := by
    simp [logScales, relScale, hUC, hUCc]
  simp only [id, Function.comp_apply, hlog,
    show EuclideanSpace.proj cC (Q j) = Q j cC from rfl]
  rw [← hexp Q _ hr, hset Q hQ, setIntegral_congr_fun hmeas (fun a ha => hint Q a ha),
    integral_smul]
  congr 1
  rw [← integral_indicator hmeas, integral_eq_integral_insertComp b
    ((hI Q hr).integrable_indicator hmeas)]
  dsimp only
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  by_cases hτ0 : 0 < τ
  · simp only [indicator_of_mem (show τ ∈ Ioi 0 from hτ0), f, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only [indicator_of_mem (show insertComp b τ a ∈ {a : (EuclideanSpace ℝ (Fin (n' + 1))) | 0 < a b} from
      show 0 < insertComp b τ a b by rw [insertComp_self]; exact hτ0), insertComp_self, coef]
    by_cases ha : a ∈ box
    · rw [indicator_of_mem ha, one_smul]
    · rw [indicator_of_notMem ha, zero_smul, hzero Q _ _ (Or.inl fun h' => ha fun i _ => ?_)]
      have := h' (b.succAbove i)
      simpa [insertComp, abs_le] using this
  · simp only [indicator_of_notMem (show τ ∉ Ioi 0 from hτ0)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun a => ?_)
    exact indicator_of_notMem (fun h' => hτ0 (by simpa [insertComp_self] using h')) _

/-- **Every tree has a parametrization of the fibre of forgetting its last point**, over which
integrals are smooth up to the logarithms of the scales that remain. -/
theorem exists_fill (hT : T.IsForgettable) :
    ∃ par, T.IsFill hT par ∧ ∀ r, IsLogFill hT r par := by
  rcases T.forgetCoords_cases hT with h | ⟨C, W, j, hW, hC, h⟩
  · exact ⟨_, isFill_appendLast h, fun r η hη hηc p => isLogSmoothOn_fill_free h hη hηc p⟩
  · exact exists_fill_insert hW hC h

end ClusterTree

end QuantisationTheory.BVBFV

end
