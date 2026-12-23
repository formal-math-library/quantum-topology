/-
Pushing a level below the middle level of a height flow.
-/
import Canon.Lemmas.FloerAnalysis.BP.PlaneSeparable
import Canon.Lemmas.Sutured.DiagramOfField.SlabPush

/-!
# Pushing a lower level

An isotopy of compact support of a level `c ≤ 0` without zeros is carried out by a change of the
field just below `c`.  The orbits that come from a zero above `c` to the middle level stay; a
point of the middle level comes from a zero below `c` for the new field exactly when its crossing
of the level `c` is the moved image of a point that comes from this zero for the old one.

## Main results

* `Sutured.IsHeightFlow.comp_increasing`: a change of the scale of the height.
* `Sutured.IsHeightFlow.exists_pushBelow`: the field.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.IsHeightFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {Θ : ℝ → M → M}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The rate of a height in a new scale. -/
theorem mfderiv_comp_scale {f : M → ℝ} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (q : M) (X : TangentSpace (𝓡∂ 3) q) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (ψ ∘ f) q X) =
      deriv ψ (f q) * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q X) := by
  rw [mfderiv_comp q (hψ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    ((hf q).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  show fderiv ℝ ψ (f q) (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q X) = _
  rw [← toSpanSingleton_deriv]
  show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q X) * deriv ψ (f q) = _
  exact mul_comm _ _

/-- An increasing change of scale that keeps the values of absolute value at least one gives a
height of the same flow. -/
theorem comp_increasing (h : IsHeightFlow v f Θ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ x, 0 < deriv ψ x) (hfix : ∀ x, 1 ≤ |x| → ψ x = x) :
    IsHeightFlow v (ψ ∘ f) Θ := by
  have hm : StrictMono ψ := strictMono_of_deriv_pos hψ'
  have hlt : ∀ x, |x| < 1 → |ψ x| < 1 := fun x hx => by
    rw [abs_lt] at hx ⊢
    have h1 := hm hx.1
    have h2 := hm hx.2
    rw [hfix (-1) (by norm_num)] at h1
    rw [hfix 1 (by norm_num)] at h2
    exact ⟨h1, h2⟩
  exact ⟨h.contMDiff_field, hψ.contMDiff.comp h.contMDiff_height, h.continuous_flow, h.map_zero,
    h.map_add, h.isMIntegralCurve,
    fun q hq => h.field_eq_zero q (not_lt.1 fun hx => hq.not_gt (hlt _ hx)),
    fun q hq => by rw [mfderiv_comp_scale h.contMDiff_height hψ]
                   exact mul_pos (hψ' _) (h.mfderiv_pos q hq),
    fun q hq => hlt _ (h.abs_lt_one q hq)⟩

variable [T2Space M] [CompactSpace M]

/-- **Pushing a lower level.** -/
theorem exists_pushBelow (h : IsHeightFlow v f Θ) {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    {s c : ℝ} (hs : s < 1) (hcs : -s < c) (hc : c ≤ 0) (hvw : ∀ q, |f q| ≤ s → v q = w q)
    (hne : ∀ q, f q = c → v q ≠ 0)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ι : S → M}
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι) (hιe : Topology.IsEmbedding ι)
    (hιr : range ι = {q | q ∈ (𝓡∂ 3).interior M ∧ f q = c})
    (hπ : ∀ z, ∃ π : M → ℂ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (ι z) ∧
      ∀ᶠ x in 𝓝 z, π (ι x) = chartAt ℂ z x)
    {L : Set S} (hL : IsCompact L) (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) :
    ∃ (C : Set M) (u : ∀ q : M, TangentSpace (𝓡∂ 3) q), IsCompact C ∧
      C ⊆ {q | q ∈ (𝓡∂ 3).interior M ∧ f q ∈ Ioo (-s) c} ∧ (∀ q ∈ C, v q ≠ 0) ∧
      (∀ q ∈ C, ∃ t, Θ t q ∈ ι '' L) ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      (∀ q ∉ C, u q = w q) ∧
      (∀ q ∈ C, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (u q)) =
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q))) ∧
      ∀ (v' : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Ξ : ℝ → M → M), IsHeightFlow v' f Ξ →
        (∀ q, |f q| ≤ s → v' q = u q) → ∀ q ∈ (𝓡∂ 3).interior M, f q = 0 →
          ∀ p, v p = 0 → -s ≤ f p → f p < 0 →
            (c < f p → (Tendsto (fun t => Ξ t q) atBot (𝓝 p) ↔
              Tendsto (fun t => Θ t q) atBot (𝓝 p))) ∧
            (f p < c → (Tendsto (fun t => Ξ t q) atBot (𝓝 p) ↔
              ∃ τ x, Θ τ q = ι (Φ.map 1 x) ∧ Tendsto (fun t => Θ t (ι x)) atBot (𝓝 p))) := by
  have hfc := h.contMDiff_height.continuous
  have hs0 : 0 < s := by linarith
  have hrev : ∀ (A : ℝ → M → M) y p, Tendsto (fun t => A t y) atBot (𝓝 p) ↔
      Tendsto (fun t => A (-t) y) atTop (𝓝 p) := fun A y p =>
    ⟨fun ht => ht.comp tendsto_neg_atTop_atBot, fun ht => by
      simpa [comp_def] using ht.comp (tendsto_neg_atBot_atTop (G := ℝ))⟩
  -- the level in a new scale
  set m := s / (2 * (c + s)) with hmdef
  have hm : 0 < m := div_pos hs0 (by linarith)
  have hms : m * (c + s) = s / 2 := by
    have hne0 : c + s ≠ 0 := by linarith
    rw [hmdef]; field_simp
  obtain ⟨ψ, hψ, hψ', hψa, hψfix⟩ := FloerAnalysis.BP.exists_increasing_fix (lo := -1) (hi := s)
    (a := -s) (b := c) (d := -(m * c)) hm hcs.le (by linarith) (by linarith)
    (by rw [mul_neg]; linarith [hms]) (by linarith)
  have hψm : StrictMono ψ := strictMono_of_deriv_pos hψ'
  have hψs : ψ s = s := hψfix s (by simp)
  have hψc : ψ c = 0 := by rw [hψa c (right_mem_Icc.2 hcs.le)]; ring
  have hψl : ψ (-s) = -(s / 2) := by rw [hψa _ (left_mem_Icc.2 hcs.le)]; linarith [hms]
  set g := ψ ∘ f
  have hψone : ∀ x, 1 ≤ |x| → ψ x = x := fun x hx => hψfix x fun hx' => by
    rcases le_abs.1 hx with h1 | h1
    · linarith [hx'.2]
    · linarith [hx'.1]
  have hg : IsHeightFlow v g Θ := h.comp_increasing hψ hψ' hψone
  have hgrange : ∀ q, |g q| ≤ s / 2 → |f q| ≤ s := fun q hq => by
    obtain ⟨h1, h2⟩ := abs_le.1 hq
    refine abs_le.2 ⟨hψm.le_iff_le.1 ?_, hψm.le_iff_le.1 ?_⟩
    · rw [hψl]; exact h1
    · rw [hψs]; exact h2.trans (by linarith)
  -- a slab without zeros about the level
  obtain ⟨ε, hε, hεs, hεne⟩ : ∃ ε > 0, ε ≤ s / 2 ∧ ∀ q, g q ∈ Icc (-ε) ε → v q ≠ 0 := by
    have hev : ∀ q ∈ (univ : Set M), ∀ᶠ x : ℝ × M in 𝓝 ((0 : ℝ), q), |g x.2| ≤ |x.1| → v x.2 ≠ 0 :=
      fun q _ => by
        by_cases hq : f q = c
        · exact ((continuous_snd.tendsto ((0 : ℝ), q)).eventually
            (h.eventually_field_ne_zero (hne q hq))).mono fun x hx _ => hx
        · have hg0 : 0 < |g q| := abs_pos.2 fun h0 => hq (hψm.injective (h0.trans hψc.symm))
          have h1 : ∀ᶠ x : ℝ × M in 𝓝 ((0 : ℝ), q), |x.1| < |g x.2| := by
            have hc1 : Continuous fun x : ℝ × M => |g x.2| - |x.1| :=
              (hg.contMDiff_height.continuous.comp continuous_snd).abs.sub continuous_fst.abs
            exact (hc1.continuousAt.eventually (eventually_gt_nhds (show (0 : ℝ) <
              |g q| - |(0 : ℝ)| by simpa using hg0))).mono fun x hx => sub_pos.1 hx
          exact h1.mono fun x hx hle => absurd hle hx.not_ge
    obtain ⟨e, he, he'⟩ := Metric.eventually_nhds_iff.1
      (isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun (x : ℝ) (y : M) => |g y| ≤ |x| → v y ≠ 0) hev)
    refine ⟨min (e / 2) (s / 2), lt_min (half_pos he) (half_pos hs0), min_le_right _ _,
      fun q hq => he' (show dist (min (e / 2) (s / 2)) 0 < e by
        rw [Real.dist_0_eq_abs, abs_of_pos (lt_min (half_pos he) (half_pos hs0))]
        linarith [min_le_left (e / 2) (s / 2)]) q (mem_univ q) ?_⟩
    rw [abs_of_pos (lt_min (half_pos he) (half_pos hs0))]
    exact abs_le.2 hq
  have hw' : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      fun q => (⟨q, -w q⟩ : TangentBundle (𝓡∂ 3) M) := by
    simpa using hw.const_smul_section (a := (-1 : ℝ))
  obtain ⟨C, u, hC, hCsub, hCL, hus, huoff, hrate, hfwd⟩ := hg.neg.exists_pushedField hw' hε hεs
    (fun q hq => congrArg Neg.neg (hvw q (hgrange q (by simpa using hq))))
    (fun q hq => neg_ne_zero.2 (hεne q ⟨by linarith [hq.2], by linarith [hq.1]⟩))
    hι hιe (hιr.trans (Set.ext fun q => and_congr_right fun _ => by
      show f q = c ↔ -ψ (f q) = 0
      rw [neg_eq_zero]
      exact ⟨fun e => e ▸ hψc, fun e => hψm.injective (e.trans hψc.symm)⟩)) hπ hL Φ
  have hCf : ∀ q ∈ C, f q ∈ Ioo (-s) c := fun q hq => by
    obtain ⟨h1, h2⟩ := (hCsub hq).2
    refine ⟨hψm.lt_iff_lt.1 ?_, hψm.lt_iff_lt.1 ?_⟩
    · rw [hψl]; show -(s / 2) < g q; linarith
    · rw [hψc]; show g q < 0; linarith
  refine ⟨C, fun q => -u q, hC, fun q hq => ⟨(hCsub hq).1, hCf q hq⟩,
    fun q hq => hεne q ⟨by linarith [(hCsub hq).2.2], by linarith [(hCsub hq).2.1]⟩,
    fun q hq => (hCL q hq).elim fun t ht => ⟨-t, ht⟩,
    by simpa using hus.const_smul_section (a := (-1 : ℝ)),
    fun q hq => by simp [huoff q hq], fun q hq => ?_, ?_⟩
  · have h1 := hrate q hq
    have key : ∀ X : TangentSpace (𝓡∂ 3) q,
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => -g y) q X) =
          -(deriv ψ (f q) * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q X)) := fun X => by
      rw [show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => -g y) q =
        -mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q from mfderiv_neg, ← mfderiv_comp_scale h.contMDiff_height hψ]
      rfl
    rw [key, key] at h1
    have h2 := mul_left_cancel₀ (hψ' (f q)).ne' (neg_injective h1)
    show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (-u q)) = _
    rw [map_neg]
    show -(show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (u q)) = _
    rw [h2, map_neg]
    exact neg_neg _
  intro v' Ξ h' hv' q hqi hq0 p hp hps hp0
  have hgp : f p < c → ε ≤ -g p ∧ -g p ≤ s / 2 := fun hpc => by
    refine ⟨le_of_not_gt fun hlt => hεne p ⟨by linarith, ?_⟩ hp, ?_⟩
    · linarith [show g p < 0 from hψc ▸ hψm hpc]
    · have : ψ (-s) ≤ g p := hψm.monotone hps
      rw [hψl] at this
      linarith
  -- the two flows agree between the level and the middle level
  have hagree : ∀ y, c ≤ f y → f y ≤ 0 → v' y = v y := fun y h1 h2 => by
    have hys : |f y| ≤ s := abs_le.2 ⟨by linarith, by linarith⟩
    rw [hv' y hys, hvw y hys]
    show -u y = w y
    rw [huoff y fun hy => (hCf y hy).2.not_ge h1, neg_neg]
  refine ⟨fun hcp => ?_, fun hpc => ⟨fun hlim => ?_, ?_⟩⟩
  · rw [hrev, hrev]
    refine h.neg.tendsto_congr_above h'.neg fun x h1 h2 => ?_
    rw [hagree x (by linarith) (by linarith)]
  · obtain ⟨T, hT⟩ := eventually_atBot.1 (((hfc.tendsto p).comp hlim).eventually
      (eventually_lt_nhds hpc))
    obtain ⟨τ, hτ, hτc⟩ := intermediate_value_Icc (min_le_right T 0)
      (hfc.comp (h'.continuous_orbit q)).continuousOn
      ⟨(hT _ (min_le_left T 0)).le, by simpa [h'.map_zero, hq0] using hc⟩
    have hcurve : IsMIntegralCurveOn (fun r => Ξ r q) v (Icc τ 0) := fun r hr => by
      have h1 : c ≤ f (Ξ r q) := hτc.symm.trans_le (h'.monotone_height q hr.1)
      have h2 : f (Ξ r q) ≤ 0 := by simpa [h'.map_zero, hq0] using h'.monotone_height q hr.2
      rw [← hagree _ h1 h2]
      exact (h'.isMIntegralCurve q r).hasMFDerivWithinAt
    have he : Θ τ q = Ξ τ q := by
      have h1 := h.eq_flow_of_Icc hcurve (right_mem_Icc.2 hτ.2)
      rw [h'.map_zero, zero_sub] at h1
      conv_lhs => rw [h1]
      exact h.flow_flow_neg _ _
    obtain ⟨y, hy⟩ := hιr.symm.subset
      (show Ξ τ q ∈ _ from ⟨(h'.mem_interior_iff τ q).2 hqi, hτc⟩)
    obtain ⟨x, rfl⟩ := (Φ.map 1).surjective y
    have hy' : ι (Φ.map 1 x) = Ξ τ q := hy
    refine ⟨τ, x, by rw [he, hy'], (hrev Θ _ p).2 ?_⟩
    refine (hfwd _ _ (h'.comp_increasing hψ hψ' hψone).neg (fun z hz => ?_) p (hgp hpc).1
      (hgp hpc).2 x).1 ((hrev Ξ _ p).1 ?_)
    · rw [hv' z (hgrange z (by simpa using hz)), neg_neg]
    · rw [hy']
      simpa [comp_def, h'.map_add] using
        hlim.comp (tendsto_atBot_add_const_right atBot τ tendsto_id)
  · rintro ⟨τ, x, hτ, hlim⟩
    have hτc : f (Θ τ q) = c := by rw [hτ]; exact (hιr.subset (mem_range_self _)).2
    have hv0 : v q ≠ 0 := fun h0 => by
      rw [h.flow_of_eq_zero h0, hq0] at hτc
      exact hne q (hq0.trans hτc) h0
    have hτ0 : τ ≤ 0 := (h.strictMono_height hv0).le_iff_le.1 (by
      simp only [hτc, h.map_zero, hq0]; exact hc)
    have hcurve : IsMIntegralCurveOn (fun r => Θ r q) v' (Icc τ 0) := fun r hr => by
      have h1 : c ≤ f (Θ r q) := hτc.symm.trans_le (h.monotone_height q hr.1)
      have h2 : f (Θ r q) ≤ 0 := by simpa [h.map_zero, hq0] using h.monotone_height q hr.2
      rw [hagree _ h1 h2]
      exact (h.isMIntegralCurve q r).hasMFDerivWithinAt
    have he : Ξ τ q = ι (Φ.map 1 x) := by
      have h1 := h'.eq_flow_of_Icc hcurve (right_mem_Icc.2 hτ0)
      rw [h.map_zero, zero_sub] at h1
      conv_lhs => rw [h1]
      rw [h'.flow_flow_neg, hτ]
    have hkey : Tendsto (fun t => Ξ t (ι (Φ.map 1 x))) atBot (𝓝 p) := (hrev Ξ _ p).2
      ((hfwd _ _ (h'.comp_increasing hψ hψ' hψone).neg (fun z hz => by
          rw [hv' z (hgrange z (by simpa using hz)), neg_neg]) p (hgp hpc).1 (hgp hpc).2
        x).2 ((hrev Θ _ p).1 hlim))
    rw [← he] at hkey
    simpa [comp_def, ← h'.map_add] using
      hkey.comp (tendsto_atBot_add_const_right atBot (-τ) tendsto_id)

end Sutured.IsHeightFlow

end
