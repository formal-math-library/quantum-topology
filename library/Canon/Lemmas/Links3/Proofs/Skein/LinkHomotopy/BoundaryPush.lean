/-
A marked surface is pushed off its boundary, the marked points staying.
-/
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.ChartPush

/-!
# Pushing multicurves off the boundary

A marked surface can be moved into itself such that every point that is not marked leaves the
boundary at once and the marked points stay. Smooth families of regular multicurves stay so, and the
arcs leave the boundary transversely after the push.

## Main definitions and results

* `Published3.Links.MarkedLink.IsPush`: such a motion, for the points of one subset.
* `Published3.Links.MarkedLink.exists_isPush`: the motion of all points.
* `Published3.Links.MarkedLink.IsPush.isTransverseMulticurve`: the pushed multicurves are
  transverse.
-/

open Set Filter Topology Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {n : ℕ}

/-- The maps `Q τ`, `τ ∈ [0, 1]`, push the points of `V` off the boundary, except the marked ones,
which stay. -/
structure IsPush (V : Set S.carrier) (Q : ℝ → S.carrier → S.carrier) : Prop where
  zero : ∀ x, Q 0 x = x
  injective : ∀ τ ∈ Icc (0 : ℝ) 1, Function.Injective (Q τ)
  marked : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ S.marked, Q τ p = p
  isRegularFamily : ∀ {n : ℕ} {isArc : Fin n → Bool} {c : Fin n → ℝ → ℝ → S.carrier},
    IsRegularFamily S isArc c → ∀ {σ : ℝ → ℝ}, ContDiff ℝ ∞ σ → (∀ s, σ s ∈ Icc (0 : ℝ) 1) →
    IsRegularFamily S isArc fun i s t => Q (σ s) (c i s t)
  isInteriorPoint : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, (𝓡∂ 2).IsInteriorPoint x →
    (𝓡∂ 2).IsInteriorPoint (Q τ x)
  eq_or_isInteriorPoint : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, Q τ x = x ∨ (𝓡∂ 2).IsInteriorPoint (Q τ x)
  isInteriorPoint_of_mem : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x ∈ V, x ∉ S.marked →
    (𝓡∂ 2).IsInteriorPoint (Q τ x)
  endVelocity_ne_zero : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ {n : ℕ} {isArc : Fin n → Bool}
    {c : Fin n → ℝ → S.carrier}, IsRegular S isArc c → ∀ i, isArc i = true → ∀ b,
    (𝓡∂ 2).IsBoundaryPoint (c i (endParam b)) →
    endVelocity S (c i) b 0 ≠ 0 ∨ (0 < τ ∧ c i (endParam b) ∈ V) →
    endVelocity S (fun t => Q τ (c i t)) b 0 ≠ 0

/-- A regular multicurve as a constant family. -/
theorem IsRegular.isRegularFamily {isArc : Fin n → Bool} {c : Fin n → ℝ → S.carrier}
    (hc : IsRegular S isArc c) : IsRegularFamily S isArc fun i _ t => c i t :=
  ⟨fun i => (hc.contMDiffOn i).comp contMDiff_snd.contMDiffOn fun _ hp => hp.2, fun _ => hc⟩

namespace IsPush

variable {V V' : Set S.carrier} {Q Q' : ℝ → S.carrier → S.carrier}

theorem isRegular (h : IsPush V Q) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {isArc : Fin n → Bool}
    {c : Fin n → ℝ → S.carrier} (hc : IsRegular S isArc c) :
    IsRegular S isArc fun i t => Q τ (c i t) :=
  (h.isRegularFamily hc.isRegularFamily (σ := fun _ => τ) contDiff_const fun _ => hτ).isRegular 0

theorem empty : IsPush (∅ : Set S.carrier) fun _ x => x where
  zero _ := rfl
  injective _ _ := Function.injective_id
  marked _ _ _ _ := rfl
  isRegularFamily hc _ _ _ := hc
  isInteriorPoint _ _ _ h := h
  eq_or_isInteriorPoint _ _ _ := .inl rfl
  isInteriorPoint_of_mem _ _ _ h := absurd h (notMem_empty _)
  endVelocity_ne_zero _ _ _ _ _ _ _ _ _ _ h := h.resolve_right fun h => notMem_empty _ h.2

theorem mono (h : IsPush V' Q) (hV : V ⊆ V') : IsPush V Q :=
  { h with
    isInteriorPoint_of_mem := fun τ hτ x hx => h.isInteriorPoint_of_mem τ hτ x (hV hx)
    endVelocity_ne_zero := fun τ hτ _ _ _ hc i hi b hb h' =>
      h.endVelocity_ne_zero τ hτ hc i hi b hb (h'.imp_right fun h => ⟨h.1, hV h.2⟩) }

/-- Two pushes one after the other. -/
theorem comp (h : IsPush V Q) (h' : IsPush V' Q') :
    IsPush (V ∪ V') fun τ x => Q' τ (Q τ x) where
  zero x := by rw [h.zero, h'.zero]
  injective τ hτ := (h'.injective τ hτ).comp (h.injective τ hτ)
  marked τ hτ p hp := by rw [h.marked τ hτ p hp, h'.marked τ hτ p hp]
  isRegularFamily hc _ hσ hσ' := h'.isRegularFamily (h.isRegularFamily hc hσ hσ') hσ hσ'
  isInteriorPoint τ hτ x hx := h'.isInteriorPoint τ hτ _ (h.isInteriorPoint τ hτ x hx)
  eq_or_isInteriorPoint τ hτ x := by
    rcases h.eq_or_isInteriorPoint τ hτ x with h1 | h1
    · rw [h1]
      exact h'.eq_or_isInteriorPoint τ hτ x
    · exact .inr (h'.isInteriorPoint τ hτ _ h1)
  isInteriorPoint_of_mem τ hτ x hx hxM := by
    have hτ' := Ioc_subset_Icc_self hτ
    rcases h.eq_or_isInteriorPoint τ hτ' x with h1 | h1
    · rcases hx with hx | hx
      · exact h'.isInteriorPoint τ hτ' _ (h.isInteriorPoint_of_mem τ hτ x hx hxM)
      · rw [h1]
        exact h'.isInteriorPoint_of_mem τ hτ x hx hxM
    · exact h'.isInteriorPoint τ hτ' _ h1
  endVelocity_ne_zero τ hτ _ isArc c hc i hi b hb hV := by
    have h0 := h.marked τ hτ _ (hc.end_mem i hi b)
    refine h'.endVelocity_ne_zero τ hτ (h.isRegular hτ hc) i hi b (h0.symm ▸ hb) ?_
    rcases hV with h1 | ⟨h1, h2 | h2⟩
    · exact .inl (h.endVelocity_ne_zero τ hτ hc i hi b hb (.inl h1))
    · exact .inl (h.endVelocity_ne_zero τ hτ hc i hi b hb (.inr ⟨h1, h2⟩))
    · exact .inr ⟨h1, h0.symm ▸ h2⟩

end IsPush

/-- The velocity at an end is read in the preferred chart there. -/
theorem hasDerivWithinAt_end {c : ℝ → S.carrier} {b : Bool}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (Icc 0 1)) :
    HasDerivWithinAt (extChartAt (𝓡∂ 2) (c (endParam b)) ∘ c)
      (curveVelocityWithin S true c (endParam b)) (Icc 0 1) (endParam b) := by
  have hb : endParam b ∈ paramDomain true := endParam_mem_paramDomain b
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain true) (endParam b) :=
    (hc _ hb).mdifferentiableWithinAt (by simp)
  have h := (hasDerivWithinAt_chart (c (endParam b)) hd (mem_chart_source _ _)
    ).differentiableWithinAt.hasDerivWithinAt
  rwa [← curveVelocityWithin_eq hb hd.continuousWithinAt h] at h

/-- After the push an arc leaves its marked end transversely to the boundary. -/
theorem IsPushProfile.endVelocity_ne_zero {q : S.carrier} {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsPushProfile q h) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (hqb : (𝓡∂ 2).IsBoundaryPoint q)
    {isArc : Fin n → Bool} {c : Fin n → ℝ → S.carrier} (hc : IsRegular S isArc c) {i : Fin n}
    (hi : isArc i = true) {b : Bool} (hcq : c i (endParam b) = q) :
    endVelocity S (fun t => chartPush q h τ (c i t)) b 0 ≠ 0 := by
  have hτ' := Ioc_subset_Icc_self hτ
  have hqM : q ∈ S.marked := hcq ▸ hc.end_mem i hi b
  have hb : endParam b ∈ Icc (0 : ℝ) 1 := endParam_mem_paramDomain b
  have hsm := hc.contMDiffOn i
  have hsm' := ((hh.isRegularFamily hc.isRegularFamily (σ := fun _ => τ) contDiff_const
    fun _ => hτ').isRegular 0).contMDiffOn i
  have hv := hc.velocity_ne_zero i (endParam b)
  rw [hi] at hsm hsm' hv
  have hqe : chartPush q h τ (c i (endParam b)) = q := by rw [hcq, hh.chartPush_marked hqM]
  have h1 := hasDerivWithinAt_end (b := b) hsm
  have h2 := hasDerivWithinAt_end (b := b) hsm'
  rw [hcq] at h1
  rw [hqe] at h2
  set v := curveVelocityWithin S true (c i) (endParam b)
  set w := curveVelocityWithin S true (fun t => chartPush q h τ (c i t)) (endParam b) with hw
  set e := extChartAt (𝓡∂ 2) q with he
  intro h0
  have hw0 : w 0 = 0 := by
    rw [endVelocity, ← hw] at h0
    cases b <;> simpa using h0
  -- the first coordinate after the push
  have h3 : HasDerivWithinAt (fun t => e (chartPush q h τ (c i t)) 0) (w 0) (Icc 0 1)
      (endParam b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt _ h2
  rw [hw0] at h3
  obtain ⟨k, hk, hcone⟩ := hh.cone hqM
  have hcont := (hsm.continuousOn _ hb).tendsto
  rw [hcq] at hcont
  have hq0 : e q 0 = 0 := by
    have h4 := (isInteriorPoint_iff_chart (mem_extChartAt_source (I := 𝓡∂ 2) q)).not.1
      (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint q).1 hqb)
    exact le_antisymm (not_lt.1 h4) (chartAt (EuclideanHalfSpace 2) q q).2
  have hO : (fun t => e (c i t) - e q) =O[𝓝[Icc 0 1] endParam b]
      fun t => e (chartPush q h τ (c i t)) 0 := by
    refine .of_bound (τ * k)⁻¹ ?_
    filter_upwards [hcont.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 2) q),
      hcont.eventually ((continuousAt_extChartAt (I := 𝓡∂ 2) q).eventually hcone)] with t ht ht'
    have h5 : 0 ≤ e (c i t) 0 := (chartAt (EuclideanHalfSpace 2) q (c i t)).2
    rw [hh.extChartAt_chartPush hτ' ht, ht', inv_mul_eq_div, le_div_iff₀ (mul_pos hτ.1 hk)]
    have h6 : 0 ≤ τ * (k * ‖e (c i t) - e q‖) := by have := hτ.1; positivity
    simp only [PiLp.add_apply, PiLp.smul_apply, inwardUnit_zero, smul_eq_mul, mul_one,
      Real.norm_eq_abs]
    rw [abs_of_nonneg (add_nonneg h5 h6)]
    linarith
  have h4 : HasDerivWithinAt (e ∘ c i) 0 (Icc 0 1) (endParam b) := by
    rw [hasDerivWithinAt_iff_isLittleO] at h3 ⊢
    simp only [smul_zero, sub_zero, hcq, hh.chartPush_marked hqM, hq0, Function.comp_apply] at h3 ⊢
    exact hO.trans_isLittleO h3
  exact hv hb (UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc zero_lt_one _ hb) h1 h4)

/-- Where the push does nothing near the end of an arc, the velocity there does not change. -/
theorem endVelocity_of_eventually_eq {R : S.carrier → S.carrier} {c : ℝ → S.carrier} {b : Bool}
    (hc : ContinuousOn c (Icc 0 1)) (hR : ∀ᶠ x in 𝓝 (c (endParam b)), R x = x) :
    endVelocity S (fun t => R (c t)) b = endVelocity S c b := by
  have hb : endParam b ∈ Icc (0 : ℝ) 1 := endParam_mem_paramDomain b
  have h : (fun t => R (c t)) =ᶠ[𝓝[paramDomain true] endParam b] c :=
    (hc _ hb).tendsto.eventually hR
  have h1 : curveVelocityWithin S true (fun t => R (c t)) (endParam b) =
      curveVelocityWithin S true c (endParam b) :=
    DFunLike.congr_fun (h.mfderivWithin_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) hR.self_of_nhds) (1 : ℝ)
  rw [endVelocity, endVelocity, h1]

/-- The points near any point can be pushed off the boundary. -/
theorem exists_isPush_nhds (q : S.carrier) : ∃ V ∈ 𝓝 q, ∃ Q, IsPush V Q := by
  classical
  obtain ⟨h, hh⟩ := exists_isPushProfile q
  set e := extChartAt (𝓡∂ 2) q with he
  have hint : ∀ {τ} (_ : τ ∈ Icc (0 : ℝ) 1) {x} (_ : x ∈ e.source),
      (𝓡∂ 2).IsInteriorPoint (chartPush q h τ x) ↔ 0 < e x 0 + τ * h (e x) := fun hτ x hx => by
    rw [isInteriorPoint_iff_chart (hh.chartPush_mem_source hτ hx), hh.extChartAt_chartPush hτ hx,
      PiLp.add_apply, PiLp.smul_apply, inwardUnit_zero, smul_eq_mul, mul_one]
  have hnonneg : ∀ x, 0 ≤ e x 0 := fun x => (chartAt (EuclideanHalfSpace 2) q x).2
  refine ⟨{x | x ∈ e.source ∧ (x ∉ S.marked → 0 < h (e x)) ∧ (x ∈ S.marked → x = q)}, ?_,
    chartPush q h, fun x => IsPushProfile.chartPush_zero, fun τ hτ => hh.injective_chartPush hτ,
    fun τ _ p hp => hh.chartPush_marked hp, fun hc _ hσ hσ' => hh.isRegularFamily hc hσ hσ',
    fun τ hτ x hx => ?_, fun τ hτ x => ?_, fun τ hτ x hx hxM => ?_,
    fun τ hτ _ isArc c hc i hi b hb hV => ?_⟩
  · have h1 : ∀ᶠ x in 𝓝 q, x ∈ S.marked → x = q := by
      have h2 : (S.marked.erase q : Set S.carrier)ᶜ ∈ 𝓝 q :=
        (S.marked.erase q).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [h2] with x hx hxM
      by_contra hne
      exact hx (by simp [hne, hxM])
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 2) q, hh.pos, h1] with x a b c
      using ⟨a, b, c⟩
  · by_cases hxs : x ∈ e.source
    · rw [hint hτ hxs]
      exact add_pos_of_pos_of_nonneg ((isInteriorPoint_iff_chart hxs).1 hx)
        (mul_nonneg hτ.1 (hh.nonneg _))
    · rwa [IsPushProfile.chartPush_of_notMem hxs]
  · by_cases hxs : x ∈ e.source
    · rcases (mul_nonneg hτ.1 (hh.nonneg (e x))).eq_or_lt with h0 | h0
      · refine .inl ?_
        rw [chartPush, if_pos hxs, ← h0, zero_smul, add_zero]
        exact e.left_inv hxs
      · exact .inr ((hint hτ hxs).2 (add_pos_of_nonneg_of_pos (hnonneg x) h0))
    · exact .inl (IsPushProfile.chartPush_of_notMem hxs)
  · exact (hint (Ioc_subset_Icc_self hτ) hx.1).2
      (add_pos_of_nonneg_of_pos (hnonneg x) (mul_pos hτ.1 (hx.2.1 hxM)))
  · have hcc := (hc.contMDiffOn i).continuousOn
    rw [hi] at hcc
    have hM := hc.end_mem i hi b
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · rw [endVelocity_of_eventually_eq hcc (.of_forall fun x => IsPushProfile.chartPush_zero)]
      exact hV.resolve_right fun h => lt_irrefl _ h.1
    by_cases hcq : c i (endParam b) = q
    · exact hh.endVelocity_ne_zero ⟨hτ0, hτ.2⟩ (hcq ▸ hb) hc hi hcq
    · rw [endVelocity_of_eventually_eq hcc]
      · exact hV.resolve_right fun h => hcq (h.2.2.2 hM)
      · by_cases hxs : c i (endParam b) ∈ e.source
        · filter_upwards [(isOpen_extChartAt_source (I := 𝓡∂ 2) q).mem_nhds hxs,
            (continuousAt_extChartAt' hxs).eventually (hh.marked _ hM hcq hxs)] with x hx hx'
          exact IsPushProfile.chartPush_of_eq_zero fun _ => hx'
        · filter_upwards [hh.eventually_chartPush_eq hxs] with x hx using hx τ

variable (S) in
/-- **All points which are not marked can be pushed off the boundary.** -/
theorem exists_isPush : ∃ Q, IsPush (univ : Set S.carrier) Q :=
  isCompact_univ.induction_on (p := fun V => ∃ Q, IsPush V Q) ⟨_, IsPush.empty⟩
    (fun _ _ h ⟨Q, hQ⟩ => ⟨Q, hQ.mono h⟩) (fun _ _ ⟨_, hQ⟩ ⟨_, hQ'⟩ => ⟨_, hQ.comp hQ'⟩)
    fun q _ => by
      obtain ⟨V, hV, hQ⟩ := exists_isPush_nhds q
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, hQ⟩

/-- The pushed multicurve is transverse, if some time has passed or if it was so before. -/
theorem IsPush.isTransverseMulticurve {Q : ℝ → S.carrier → S.carrier} (h : IsPush univ Q) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {isArc : Fin n → Bool} {c : Fin n → ℝ → S.carrier}
    (hc : IsRegular S isArc c) (h0 : 0 < τ ∨ IsTransverseMulticurve S isArc c) :
    IsTransverseMulticurve S isArc fun i t => Q τ (c i t) := by
  refine isTransverseMulticurve_iff.2 ⟨h.isRegular hτ hc, fun i t ht => ?_, fun i hi b hb => ?_⟩
  · rcases h0 with h0 | h0
    · exact h.isInteriorPoint_of_mem τ ⟨h0, hτ.2⟩ _ trivial (hc.notMem i t ht)
    · exact h.isInteriorPoint τ hτ _ (h0.isInteriorPoint ht)
  · have hp : Q τ (c i (endParam b)) = c i (endParam b) := h.marked τ hτ _ (hc.end_mem i hi b)
    rw [hp] at hb
    refine h.endVelocity_ne_zero τ hτ hc i hi b hb ?_
    rcases h0 with h0 | h0
    · exact .inr ⟨h0, trivial⟩
    · exact .inl ((isTransverseMulticurve_iff.1 h0).2.2 i hi b hb)

end Published3.Links.MarkedLink
