/-
Morse functions with a given level.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Links5.Proofs.Cerf.FieldNodes
import Canon.Lemmas.Links5.Proofs.Cerf.GradientLike

/-!
# Morse functions with a given level

A level which a pseudo-gradient crosses upwards is the zero level of a Morse function with the same
pseudo-gradient.  Near the level this is a multiple of the function that defines the level, and near
the critical points it differs from the given Morse function by constants.

## Main results

* `Links5.Cerf.exists_isPseudoGradient_of_cut`: the Morse function with the given level.
-/

open Set Filter Function Metric Canon
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.Cerf

/-- A bump about zero and a step whose slope is positive where the bump is not constant. -/
theorem exists_bump_step : ∃ b c : ℝ → ℝ, ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ c ∧
    (∀ t, b t ∈ Icc (0 : ℝ) 1) ∧ (∀ t, |t| ≤ 1 / 3 → b t = 1) ∧ (∀ t, 1 / 2 ≤ |t| → b t = 0) ∧
    Monotone c ∧ c 0 = 0 ∧ (∀ t, |t| < 1 → 0 < deriv c t) ∧ (∀ t, 1 ≤ t → c t = c 1) ∧
    (∀ t, t ≤ -1 → c t = c (-1)) ∧ (∀ t, 0 < t → 0 < c t) ∧ ∀ t, t < 0 → c t < 0 := by
  set S := Real.smoothTransition
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  set c : ℝ → ℝ := fun t => S ((1 + t) / 2) - S (1 / 2) with hc
  have h1 : ∀ {t}, 1 ≤ t → S t = 1 := Real.smoothTransition.one_of_one_le
  have h0 : ∀ {t}, t ≤ 0 → S t = 0 := Real.smoothTransition.zero_of_nonpos
  refine ⟨fun t => S (2 - 8 * t ^ 2), c,
    hS.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))),
    (hS.comp ((contDiff_const.add contDiff_id).div_const _)).sub contDiff_const,
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun t ht => h1 ?_,
    fun t ht => h0 ?_,
    fun s t h => sub_le_sub_right (Real.smoothTransition.monotone (by linarith)) _, by simp [hc],
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at this
    linarith
  · have := pow_le_pow_left₀ (by norm_num) ht 2
    rw [sq_abs] at this
    linarith
  · obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
    have hd := ((hS.differentiable (by simp) ((1 + t) / 2)).hasDerivAt.comp t
      (((hasDerivAt_id t).const_add 1).div_const 2)).sub_const (S (1 / 2))
    rw [show deriv c t = _ from hd.deriv]
    have := Real.deriv_smoothTransition_pos (t := (1 + t) / 2) (by linarith) (by linarith)
    positivity
  · simp only [hc, h1 (show (1 : ℝ) ≤ (1 + t) / 2 by linarith),
      h1 (show (1 : ℝ) ≤ (1 + 1) / 2 by norm_num)]
  · simp only [hc, h0 (show (1 + t) / 2 ≤ 0 by linarith),
      h0 (show (1 + -1 : ℝ) / 2 ≤ 0 by norm_num)]
  · exact sub_pos.2 (Real.smoothTransition_half.trans_lt (Real.half_lt_smoothTransition
      (show 1 / 2 < (1 + t) / 2 by linarith)))
  · exact sub_neg.2 ((Real.smoothTransition_lt_half
      (show (1 + t) / 2 < 1 / 2 by linarith)).trans_eq Real.smoothTransition_half.symm)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f h : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

/-- A function which rises along a flow wherever the field does not vanish can be changed into one
with a given level, if the flow crosses this level upwards. -/
theorem exists_rising_of_cut (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hpos : ∀ x, X x ≠ 0 → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x)) (hφ : IsFlowOf φ X)
    (hh : IsFlowCut X h) :
    ∃ g : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x, g x < 0 ↔ h x < 0) ∧
      (∀ x, g x = 0 ↔ h x = 0) ∧ (∀ x, X x ≠ 0 → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) g x (X x)) ∧
      ∀ p, X p = 0 → ∃ a, ∀ᶠ x in 𝓝 p, g x = f x + a := by
  obtain ⟨b, c, hb, hc, hb01, hb1, hb0, hcm, hc0, hcd, hc1, hc1', hcp, hcn⟩ := exists_bump_step
  -- near the level the function `h` rises along the flow
  obtain ⟨ε, hε, hD⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x, |h x| ≤ ε →
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x) := by
    have hDc := continuous_differential_apply hX hh.contMDiff
    have hK : IsCompact {x | differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x) ≤ 0} :=
      (isClosed_le hDc continuous_const).isCompact
    rcases eq_empty_or_nonempty {x | differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x) ≤ 0} with h0 | hne
    · exact ⟨1, one_pos, fun x _ => not_le.1 fun hx => eq_empty_iff_forall_notMem.1 h0 x hx⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hh.contMDiff.continuous.abs.continuousOn
      have hpos : 0 < |h x₀| := abs_pos.2 fun h0 => (hh.pos x₀ h0).not_ge hx₀
      exact ⟨|h x₀| / 2, half_pos hpos, fun x hx => not_le.1 fun hx' =>
        (half_lt_self hpos).not_ge ((isMinOn_iff.1 hmin x hx').trans hx)⟩
  set u : M → ℝ := fun x => h x / ε with hu
  have hus : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u := hh.contMDiff.div_const ε
  have hD' : ∀ x, |u x| ≤ 1 → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x) / ε := fun x hx => by
    rw [hu, abs_div, abs_of_pos hε, div_le_one hε] at hx
    exact div_pos (hD x hx) hε
  -- a large multiple of the step outweighs the function `f`
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  simp only [mem_univ, true_implies, Real.norm_eq_abs] at hB
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
    (hb.continuous_deriv (by simp)).continuousOn
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)).exists_isMinOn
    (nonempty_Icc.2 (by norm_num)) (hc.continuous_deriv (by simp)).continuousOn
  have hm : 0 < deriv c t₀ := hcd t₀ (abs_lt.2 ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩)
  obtain ⟨C, ⟨hC1, hC2⟩, hC3, hC0⟩ : ∃ C : ℝ, (L * B < C * deriv c t₀ ∧ B < C * c (1 / 3)) ∧
      B < C * -c (-1 / 3) ∧ 0 < C := by
    have h1 : ∀ {a d : ℝ}, 0 < d → ∀ᶠ C : ℝ in atTop, a < C * d := fun hd =>
      (tendsto_id.atTop_mul_const hd).eventually_gt_atTop _
    exact (((h1 hm).and (h1 (hcp _ (by norm_num)))).and ((h1 (neg_pos.2 (hcn _ (by norm_num)))).and
      (eventually_gt_atTop 0))).exists
  set g : M → ℝ := fun x => (1 - b (u x)) * f x + C * c (u x) with hg
  have hgs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g :=
    ((contMDiff_const.sub (hb.contMDiff.comp hus)).mul hf).add
      (contMDiff_const.mul (hc.contMDiff.comp hus))
  have hbf : ∀ x, |(1 - b (u x)) * f x| ≤ B := fun x => by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hb01 (u x)).2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hb01 (u x)).1])).trans (hB x)
  have hg0 : ∀ x, u x = 0 → g x = 0 := fun x hx => by
    simp [hg, hx, hc0, hb1 0 (by norm_num)]
  have hgp : ∀ x, 0 < u x → 0 < g x := fun x hx => by
    rcases le_or_gt (u x) (1 / 3) with h1 | h1
    · simp only [hg, hb1 (u x) ((abs_of_pos hx).trans_le h1), sub_self, zero_mul, zero_add]
      exact mul_pos hC0 (hcp _ hx)
    · have := mul_le_mul_of_nonneg_left (hcm h1.le) hC0.le
      linarith [(abs_le.1 (hbf x)).1]
  have hgn : ∀ x, u x < 0 → g x < 0 := fun x hx => by
    rcases le_or_gt (-1 / 3) (u x) with h1 | h1
    · simp only [hg, hb1 (u x) (abs_le.2 ⟨by linarith, by linarith⟩), sub_self, zero_mul, zero_add]
      exact mul_neg_of_pos_of_neg hC0 (hcn _ hx)
    · have := mul_le_mul_of_nonneg_left (hcm h1.le) hC0.le
      linarith [(abs_le.1 (hbf x)).2]
  have hun : ∀ x, u x < 0 ↔ h x < 0 := fun x => by rw [hu, div_lt_iff₀ hε, zero_mul]
  have hu0 : ∀ x, u x = 0 ↔ h x = 0 := fun x => by rw [hu, div_eq_zero_iff, or_iff_left hε.ne']
  have hbz : ∀ t, 1 / 2 < |t| → b =ᶠ[𝓝 t] fun _ => 0 := fun t ht => by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds ht)] with s hs
    exact hb0 s (mem_Ioi.1 hs).le
  have hcz : ∀ t, 1 < |t| → c =ᶠ[𝓝 t] fun _ => c t := fun t ht => by
    rcases lt_abs.1 ht with h1 | h1
    · filter_upwards [lt_mem_nhds h1] with s hs
      rw [hc1 s hs.le, hc1 t h1.le]
    · filter_upwards [gt_mem_nhds (lt_neg.1 h1)] with s hs
      rw [hc1' s hs.le, hc1' t (lt_neg.1 h1).le]
  refine ⟨g, hgs, fun x => ?_, fun x => ?_, fun x hx => ?_, fun p hp => ?_⟩
  · rw [← hun]
    refine ⟨fun hx => not_le.1 fun h1 => ?_, hgn x⟩
    rcases h1.eq_or_lt with h1 | h1
    exacts [hx.ne (hg0 x h1.symm), hx.not_gt (hgp x h1)]
  · rw [← hu0]
    refine ⟨fun hx => ?_, hg0 x⟩
    rcases lt_trichotomy (u x) 0 with h1 | h1 | h1
    exacts [absurd hx (hgn x h1).ne, h1, absurd hx (hgp x h1).ne']
  · have h1 := hφ.hasDerivAt_comp (hh.contMDiff.mdifferentiable (by simp)) x 0
    have h2 := hφ.hasDerivAt_comp (hf.mdifferentiable (by simp)) x 0
    simp only [hφ.map_zero] at h1 h2
    have h3 : HasDerivAt (fun t => u (φ t x)) (differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x) / ε) 0 :=
      h1.div_const ε
    have e : u (φ 0 x) = u x := by rw [hφ.map_zero]
    have hcomp : ∀ {k : ℝ → ℝ}, ContDiff ℝ ∞ k → HasDerivAt (fun t => k (u (φ t x)))
        (deriv k (u x) * (differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x) / ε)) 0 := fun {k} hk =>
      HasDerivAt.comp (h₂ := k) 0 (e.symm ▸ (hk.differentiable (by simp) (u x)).hasDerivAt) h3
    rw [hφ.differential_eq_of_hasDerivAt hgs ((((hcomp hb).const_sub 1).mul h2).add
      ((hcomp hc).const_mul C)), e, hφ.map_zero]
    set d := differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x) / ε
    set F := differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x)
    have hF : 0 < F := hpos x hx
    have hb1 := (hb01 (u x)).2
    rcases le_or_gt |u x| (1 / 2) with hux | hux
    · have hd : 0 < d := hD' x (hux.trans (by norm_num))
      have hmem : u x ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
        ⟨by linarith [(abs_le.1 hux).1], (abs_le.1 hux).2⟩
      have h4 := mul_le_mul_of_nonneg_left (isMinOn_iff.1 hmin _ hmem) hC0.le
      have h5 : |deriv b (u x) * f x| ≤ L * B := by
        rw [abs_mul]
        exact mul_le_mul (hL _ hmem) (hB x) (abs_nonneg _) ((norm_nonneg _).trans (hL _ hmem))
      have h6 := (abs_le.1 h5).2
      have h7 : 0 < d * (C * deriv c (u x) - deriv b (u x) * f x) := mul_pos hd (by linarith)
      have h8 : 0 ≤ (1 - b (u x)) * F := mul_nonneg (by linarith) hF.le
      linarith
    · have h4 : deriv b (u x) = 0 := by
        rw [(hbz _ hux).deriv_eq]
        exact deriv_const _ _
      have h5 : 0 ≤ C * (deriv c (u x) * d) := by
        rcases le_or_gt |u x| 1 with h6 | h6
        · exact mul_nonneg hC0.le (mul_nonneg hcm.deriv_nonneg (hD' x h6).le)
        · rw [(hcz _ h6).deriv_eq, deriv_const, zero_mul, mul_zero]
      rw [h4, hb0 _ hux.le]
      linarith
  · have hup : 1 < |u p| := not_le.1 fun h1 => by
      have := hD' p h1
      rw [hp, map_zero, zero_div] at this
      exact lt_irrefl _ this
    have hcont := hus.continuous.continuousAt (x := p)
    refine ⟨C * c (u p), ?_⟩
    filter_upwards [hcont.eventually (hbz _ (lt_trans (by norm_num) hup)),
      hcont.eventually (hcz _ hup)] with x h1 h2
    simp only [hg, h1, h2]
    ring

/-- A level which a pseudo-gradient in normal form crosses upwards is the zero level of a Morse
function with this pseudo-gradient, and the function has the same sign as the one which defines the
level. -/
theorem exists_isPseudoGradient_of_cut {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] {f h : M → ℝ}
    {X : ∀ x : M, TangentSpace (𝓡 4) x} {φ : ℝ → M → M}
    (hX : Export.Manifold.IsPseudoGradient 4 f X) (hφ : IsFlowOf φ (half X))
    (hh : IsFlowCut (half X) h) :
    ∃ g : M → ℝ, Export.Manifold.IsPseudoGradient 4 g X ∧ (∀ x, g x < 0 ↔ h x < 0) ∧
      ∀ x, g x = 0 ↔ h x = 0 := by
  have hpg := isPseudoGradient_half hX
  have hcrit : ∀ x, half X x = 0 ↔ IsCriticalPoint (𝓡 4) f x := fun x =>
    ⟨Manifold.isCriticalPoint_of_eq_zero hpg.pos, hpg.eq_zero x⟩
  obtain ⟨g, hg, hneg, hzero, hpos, hloc⟩ := exists_rising_of_cut hX.isMorseFunction.contMDiff
    hpg.contMDiff_field (fun x hx => hpg.pos x ((hcrit x).not.1 hx)) hφ hh
  have hX0 : ∀ x, IsCriticalPoint (𝓡 4) g x → half X x = 0 := fun x hx => by
    by_contra h0
    have := hpos x h0
    rw [differential, hx.2] at this
    exact lt_irrefl _ this
  have hmorse : ∀ p, half X p = 0 → ∃ (i : ℕ)
      (χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))), IsMorseChart g p i χ ∧
        ∀ x ∈ χ.source, ∀ l,
          differential (𝓡 4) (𝓡 4) χ x (half X x) l = morseSign i l * χ x l := fun p hp => by
    obtain ⟨i, χ, ⟨h1, h2, h3, h4⟩, hl⟩ :=
      Manifold.exists_isMorseChart_of_normalForm hX ((hcrit p).1 hp)
    obtain ⟨a, ha⟩ := hloc p hp
    obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 ha
    have hs : (χ.restr O).source = χ.source ∩ O := by
      rw [OpenPartialHomeomorph.restr_source, hOo.interior_eq]
    refine ⟨i, χ.restr O, ⟨restr_mem_maximalAtlas _ h1 hOo, hs ▸ ⟨h2, hpO⟩, h3, fun x hx => ?_⟩,
      fun x hx l => ?_⟩
    · rw [hs] at hx
      rw [hO x hx.2, hO p hpO, h4 x hx.1, add_right_comm]
      rfl
    · rw [hs] at hx
      show differential (𝓡 4) (𝓡 4) χ x ((2⁻¹ : ℝ) • toModel X x) l = _
      rw [map_smul, PiLp.smul_apply, show differential (𝓡 4) (𝓡 4) χ x (toModel X x) l = _ from
        hl x hx.1 l, smul_eq_mul, mul_assoc 2, inv_mul_cancel_left₀ two_ne_zero]
      rfl
  have hgl : IsGradientLike g (half X) := by
    refine ⟨hpg.contMDiff_field, fun x hx => hpos x fun h0 => hx ?_,
      fun p hp => hmorse p (hX0 p hp)⟩
    obtain ⟨i, χ, hχ, -⟩ := hmorse x h0
    exact (hχ.isNondegenerateCriticalPoint
      (hg.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt).2.2.1
  have e : (fun x => (2 : ℝ) • (half X x : TangentSpace (𝓡 4) x)) = X :=
    funext fun x => smul_inv_smul₀ (two_ne_zero (α := ℝ)) (toModel X x)
  exact ⟨g, e ▸ isPseudoGradient_of_isGradientLike hg hgl, hneg, hzero⟩

end Links5.Cerf
