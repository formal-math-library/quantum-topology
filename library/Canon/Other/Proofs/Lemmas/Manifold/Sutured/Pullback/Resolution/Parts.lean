import Mathlib.Topology.Order.IntermediateValue
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Resolution.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Resolution.Level

/-!
# The two parts of a resolution

Above a small height the resolution is, far from one, a graph over the level, and near one a graph
over the sheet where the level function is not small. The parts of the level and of the sheet
near their crossing are its product with an interval.

## Main definitions

* `Canon.Sutured.Piece.resolved`, `Canon.Sutured.Piece.crossing`
* `Canon.Sutured.Piece.farRegion`, `Canon.Sutured.Piece.nearRegion`

## Main results

* `Canon.Sutured.Piece.CrossingFrame.IsFine.exists_homeomorph_far`,
  `Canon.Sutured.Piece.CrossingFrame.IsFine.exists_homeomorph_near`
* `Canon.Sutured.Piece.CrossingFrame.IsFine.nonempty_homeomorph_level_strip`,
  `Canon.Sutured.Piece.CrossingFrame.IsFine.nonempty_homeomorph_sheet_strip`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

/-- A continuous function on an interval whose derivative is positive at each zero has at most one
zero there. -/
theorem subsingleton_zeros_of_deriv_pos {q : ℝ → ℝ} {a b : ℝ} (hq : ContinuousOn q (Icc a b))
    (hd : ∀ x ∈ Icc a b, q x = 0 → ∃ d, HasDerivAt q d x ∧ 0 < d) :
    {x ∈ Icc a b | q x = 0}.Subsingleton := by
  intro x hx y hy
  by_contra hne
  wlog hxy : x < y generalizing x y with H
  · exact H hy hx (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hxy) (Ne.symm hne))
  have hside : ∀ z ∈ Icc a b, q z = 0 →
      (∀ᶠ t in 𝓝[>] z, 0 < q t) ∧ ∀ᶠ t in 𝓝[<] z, q t < 0 := fun z hz h0 => by
    obtain ⟨d, hd', hd0⟩ := hd z hz h0
    have h := (hasDerivAt_iff_tendsto_slope.1 hd').eventually_const_lt hd0
    have h1 := h.filter_mono (nhdsWithin_mono z fun t (ht : z < t) => ne_of_gt ht)
    have h2 := h.filter_mono (nhdsWithin_mono z fun t (ht : t < z) => ne_of_lt ht)
    refine ⟨?_, ?_⟩
    · filter_upwards [h1, self_mem_nhdsWithin] with t ht (htz : z < t)
      rw [slope_def_field, h0, sub_zero] at ht
      exact (div_pos_iff_of_pos_right (sub_pos.2 htz)).1 ht
    · filter_upwards [h2, self_mem_nhdsWithin] with t ht (htz : t < z)
      rw [slope_def_field, h0, sub_zero] at ht
      rcases div_pos_iff.1 ht with h' | h'
      · linarith [h'.2]
      · exact h'.1
  obtain ⟨c, ⟨hc, hcy⟩, hcx⟩ := (((hside x hx.1 hx.2).1.and
    ((eventually_lt_nhds hxy).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  replace hcx : x < c := hcx
  have hsub : Icc c y ⊆ Icc a b := Icc_subset_Icc (hx.1.1.trans hcx.le) hy.1.2
  set K := Icc c y ∩ {t | q t ≤ 0}
  have hKc : IsCompact K := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact (hq.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨s, ⟨hs, hs0⟩, hmin⟩ :=
    hKc.exists_isLeast ⟨y, ⟨hcy.le, le_rfl⟩, hy.2.le⟩
  have hcs : c < s := hs.1.lt_of_ne fun h => hc.not_ge (h ▸ hs0)
  have hq0 : q s = 0 := by
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hs.1
      (hq.mono (Subset.trans (Icc_subset_Icc_right hs.2) hsub))
      (show (0 : ℝ) ∈ Icc (q s) (q c) from ⟨hs0, hc.le⟩)
    have := hmin ⟨⟨ht.1, ht.2.trans hs.2⟩, ht0.le⟩
    rwa [le_antisymm ht.2 this] at ht0
  obtain ⟨t, ⟨ht, htc⟩, hts⟩ := (((hside s (hsub hs) hq0).2.and
    ((eventually_gt_nhds hcs).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  replace hts : t < s := hts
  exact hts.not_ge (hmin ⟨⟨htc.le, hts.le.trans hs.2⟩, ht.le⟩)

namespace Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The zeros of the resolution off the sheet at heights at least `η`. -/
def resolved (P : Piece N) (φ : N → ℂ) (g : N → ℝ) (η ε : ℝ) : Set N :=
  {z | η ≤ P.height z ∧ 0 < cutGauge φ z ∧ P.resolution φ g ε z = 0}

/-- The zeros of the level on the sheet at heights at least `η`. -/
def crossing (P : Piece N) (φ : N → ℂ) (g : N → ℝ) (η : ℝ) : Set N :=
  {z | z ∈ P.sheet φ ∧ η ≤ P.height z ∧ g z = 0}

/-- Where the value is not as near one as `w`. -/
def farRegion (φ : N → ℂ) (w : ℝ) : Set N := {z | (φ z).re < 0 ∨ w < |(φ z).im|}

/-- Where the value is nearer one than `w`. -/
def nearRegion (φ : N → ℂ) (w : ℝ) : Set N := {z | 0 < (φ z).re ∧ |(φ z).im| < w}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem isOpen_farRegion {φ : N → ℂ} (hφ : Continuous φ) (w : ℝ) : IsOpen (farRegion φ w) :=
  (isOpen_lt (Complex.continuous_re.comp hφ) continuous_const).union
    (isOpen_lt continuous_const (Complex.continuous_im.comp hφ).abs)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem isOpen_nearRegion {φ : N → ℂ} (hφ : Continuous φ) (w : ℝ) : IsOpen (nearRegion φ w) :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp hφ)).inter
    (isOpen_lt (Complex.continuous_im.comp hφ).abs continuous_const)

variable [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ} {g : N → ℝ}
  {F : P.CrossingFrame φ g} {B η ε : ℝ}

namespace CrossingFrame.IsFine

variable (hF : F.IsFine B η ε)
include hF

theorem subset_side : P.resolved φ g η ε ⊆ P.side := fun _ h => hF.height_pos.le.trans h.1

omit hF [IsManifold (𝓡 3) ∞ N] in
theorem sq_re_add_sq_im (hφ : P.IsSheet φ) {z : N} (hz : z ∈ P.side) :
    (φ z).re * (φ z).re + (φ z).im * (φ z).im = 1 := by
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one z hz, one_pow]

omit hF in
/-- Short moves along the level flow keep the two regions. -/
theorem levelFlow_regions (hφ : P.IsSheet φ) {z : N} (hz : z ∈ P.side)
    (hg : |g z| ≤ F.reach) {t : ℝ} (ht : |t| ≤ F.reach) {w : ℝ} (hw : w ≤ F.reach) :
    (F.levelFlow t z ∈ farRegion φ w ↔ z ∈ farRegion φ w) ∧
      (F.levelFlow t z ∈ nearRegion φ w ↔ z ∈ nearRegion φ w) ∧
      ((0 < (φ (F.levelFlow t z)).re → w ≤ |(φ (F.levelFlow t z)).im|) ↔
        (0 < (φ z).re → w ≤ |(φ z).im|)) := by
  have hr := F.reach_pos
  obtain ⟨hz', -, hsame, hu, hre, -, -⟩ :=
    F.level_orbit z hz (by linarith) t (by linarith)
  set z' := F.levelFlow t z
  by_cases hwin : |(φ z).im| ≤ F.radius / 2 ∧ 0 ≤ (φ z).re
  · have e := hsame hwin.1 hwin.2
    simp only [farRegion, nearRegion, mem_ofPred_eq, e, and_self]
  -- both points are outside the window
  have key : ∀ y ∈ P.side, ∀ a ≤ F.radius / 4, ¬(|(φ y).im| ≤ a ∧ 0 ≤ (φ y).re) →
      w ≤ a → y ∈ farRegion φ w ∧ y ∉ nearRegion φ w ∧ (0 < (φ y).re → w ≤ |(φ y).im|) :=
    fun y _ a _ hy hwa => by
      rw [not_and_or, not_le, not_le] at hy
      refine ⟨hy.symm.imp id fun h => hwa.trans_lt h, fun h => hy.elim
        (fun h' => (h.2.trans_le hwa).not_gt h') fun h' => h.1.not_gt h',
        fun h => hy.elim (fun h' => hwa.trans h'.le) fun h' => absurd h h'.not_gt⟩
  have hwin' : ¬(|(φ z').im| ≤ F.radius / 4 ∧ 0 ≤ (φ z').re) := fun ⟨h1, h2⟩ => by
    rw [not_and_or, not_le, not_le] at hwin
    rcases hwin with h | h
    · linarith [abs_sub_abs_le_abs_sub (φ z).im (φ z').im, abs_sub_comm (φ z).im (φ z').im]
    · nlinarith [sq_re_add_sq_im hφ hz', abs_le.1 h1, (abs_le.1 hre).2, F.radius_le]
  have hw4 : w ≤ F.radius / 4 := by linarith [F.reach_le]
  obtain ⟨a1, a2, a3⟩ := key z' hz' _ le_rfl hwin' hw4
  obtain ⟨b1, b2, b3⟩ := key z hz (F.radius / 4) le_rfl
    (fun h => hwin ⟨h.1.trans (by linarith [F.radius_pos]), h.2⟩) hw4
  exact ⟨iff_of_true a1 b1, iff_of_false a2 b2, iff_of_true a3 b3⟩

/-- Short moves along either flow keep the heights at least `η`. -/
theorem height_le_iff {h h' : ℝ} (heq : h ≤ F.radius / 2 → h' = h)
    (hd : |h' - h| ≤ F.radius / 4) : η ≤ h' ↔ η ≤ h := by
  rcases le_or_gt h (F.radius / 2) with hle | hgt
  · rw [heq hle]
  · have := hF.height_le
    have := F.reach_le
    have := F.reach_pos
    exact iff_of_true (by linarith [(abs_le.1 hd).1]) (by linarith)

omit hF in
/-- The derivative of a function along an orbit. -/
theorem hasDerivAt_flow {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)} (hΦ : IsFlowOf Φ X)
    {q : N → ℝ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) (p : N) (t : ℝ) :
    HasDerivAt (fun s => q (Φ s p)) (mvfderiv (𝓡 3) q (Φ t p) (X (Φ t p))) t :=
  hasDerivAt_comp_integralCurve (hΦ.isIntegralCurve p) ((hq _).mdifferentiableAt (by simp))

omit hF in
theorem continuous_levelFlow (p : N) : Continuous fun s : ℝ => F.levelFlow s p :=
  F.isFlowOf_levelFlow.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)

variable [T2Space N]

/-- Far from one the resolution is a graph over the level: the flow across the level carries it
there. -/
theorem exists_homeomorph_far (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
    ∃ e : ↥(P.resolved φ g η ε ∩ farRegion φ (F.reach / 2)) ≃ₜ
        ↥(P.side ∩ g ⁻¹' {0} ∩ {z | η ≤ P.height z} ∩ farRegion φ (F.reach / 2)),
      (∀ x, (e x).1 ∈ nearRegion φ F.reach ↔ x.1 ∈ nearRegion φ F.reach) ∧
        ∀ x, (e x).1 = F.levelFlow (-g x.1) x.1 := by
  have hε := hF.eps_pos
  have hr := F.reach_pos
  have hw : F.reach / 2 ≤ F.reach := by linarith
  have hφc := hφ.contMDiff.continuous
  have hres := contMDiff_resolution (ε := ε) hφ hg
  set Fc : Set N := {z | (φ z).re ≤ 0} ∪ {z | F.reach / 2 ≤ |(φ z).im|}
  have hFc : IsClosed Fc := (isClosed_le (Complex.continuous_re.comp hφc) continuous_const).union
    (isClosed_le continuous_const (Complex.continuous_im.comp hφc).abs)
  have hFiff : ∀ z, z ∈ Fc ↔ (0 < (φ z).re → F.reach / 2 ≤ |(φ z).im|) := fun z =>
    ⟨fun h hre => h.resolve_left fun h' : (φ z).re ≤ 0 => h'.not_gt hre,
      fun h => (le_or_gt (φ z).re 0).imp id h⟩
  set K := P.resolved φ g η ε ∩ Fc
  set L := P.side ∩ g ⁻¹' {0} ∩ {z | η ≤ P.height z} ∩ Fc
  have hK : IsCompact K := by
    rw [show K = P.side ∩ ({z | η ≤ P.height z} ∩ {z | (F.reach / 2) ^ 2 ≤ cutGauge φ z} ∩
      {z | P.resolution φ g ε z = 0} ∩ Fc) from Set.ext fun z =>
      ⟨fun h => ⟨hF.subset_side h.1, ⟨⟨h.1.1, (hF.gauge_and_level_of_far hφ (hF.subset_side h.1)
        ((hFiff z).1 h.2) h.1.2.2).1⟩, h.1.2.2⟩, h.2⟩,
      fun ⟨_, ⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨h1, (pow_pos (half_pos hr) 2).trans_le h2, h3⟩, h4⟩⟩]
    exact P.isCompact_side.inter_right ((((isClosed_le continuous_const P.continuous_height).inter
      (isClosed_le continuous_const (contMDiff_cutGauge hφ.contMDiff).continuous)).inter
      (isClosed_eq hres.continuous continuous_const)).inter hFc)
  have hK0 : ∀ z ∈ K, |g z| ≤ F.reach := fun z hz =>
    have h := hF.gauge_and_level_of_far hφ (hF.subset_side hz.1) ((hFiff z).1 hz.2) hz.1.2.2
    h.2.1.trans h.2.2
  let fwd : N → N := fun z => F.levelFlow (-g z) z
  have hfwd : ∀ z ∈ K, fwd z ∈ L ∧ F.levelFlow (g z) (fwd z) = z := fun z hz => by
    have hzs := hF.subset_side hz.1
    have hgz := hK0 z hz
    obtain ⟨hs, hg0, -, -, -, hH1, hH2⟩ :=
      F.level_orbit z hzs (by linarith) (-g z) (by rw [abs_neg]; linarith)
    refine ⟨⟨⟨⟨hs, show g (fwd z) = 0 by rw [hg0, add_neg_cancel]⟩,
      (hF.height_le_iff hH1 hH2).2 hz.1.1⟩, ?_⟩, ?_⟩
    · exact (hFiff _).2 ((levelFlow_regions hφ hzs hgz (by rwa [abs_neg]) hw).2.2.2
        ((hFiff z).1 hz.2))
    · show F.levelFlow (g z) (F.levelFlow (-g z) z) = z
      rw [← F.isFlowOf_levelFlow.map_add, add_neg_cancel, F.isFlowOf_levelFlow.map_zero]
  -- on each orbit from the level there is one zero
  have horb : ∀ p ∈ L, ∀ t ∈ Icc (-F.reach) F.reach, F.levelFlow t p ∈ P.side ∧
      g (F.levelFlow t p) = t ∧ η ≤ P.height (F.levelFlow t p) ∧ F.levelFlow t p ∈ Fc := by
    intro p hp t ht
    obtain ⟨⟨⟨hps, hp0⟩, hpη⟩, hpF⟩ := hp
    have hp0' : g p = 0 := hp0
    have htr : |t| ≤ F.reach := abs_le.2 ht
    obtain ⟨hs, hgt, -, -, -, hH1, hH2⟩ :=
      F.level_orbit p hps (by rw [hp0', abs_zero]; linarith) t (by linarith)
    exact ⟨hs, by rw [hgt, hp0', zero_add], (hF.height_le_iff hH1 hH2).2 hpη,
      (hFiff _).2 ((levelFlow_regions hφ hps (by rw [hp0', abs_zero]; linarith) htr hw).2.2.2
        ((hFiff p).1 hpF))⟩
  have hcont : ∀ p, Continuous fun t => P.resolution φ g ε (F.levelFlow t p) := fun p =>
    hres.continuous.comp (continuous_levelFlow p)
  have huniq : ∀ p ∈ L,
      {t ∈ Icc (-F.reach) F.reach | P.resolution φ g ε (F.levelFlow t p) = 0}.Subsingleton :=
    fun p hp => subsingleton_zeros_of_deriv_pos (hcont p).continuousOn fun t ht h0 => by
      obtain ⟨hs, -, -, hc⟩ := horb p hp t ht
      exact ⟨_, hasDerivAt_flow F.isFlowOf_levelFlow hres p t,
        lt_of_lt_of_le (half_pos ((pow_pos (half_pos hr) 2).trans_le
          (hF.gauge_and_level_of_far hφ hs ((hFiff _).1 hc) h0).1))
          (hF.deriv_levelField hφ hg hs ((hFiff _).1 hc) h0)⟩
  have hex : ∀ p ∈ L, ∃ z ∈ K, fwd z = p := fun p hp => by
    have hsign : ∀ t ∈ Icc (-F.reach) F.reach, |t| = F.reach →
        0 ≤ t * P.resolution φ g ε (F.levelFlow t p) := by
      intro t ht habs
      obtain ⟨hs, hgt, hη', hc⟩ := horb p hp t ht
      set z := F.levelFlow t p
      have hμ : heightProfile ε (P.height z) = 2 * ε :=
        heightProfile_of_ge hε (by linarith [hF.eps_le])
      have hDu : (φ z).im ^ 2 ≤ cutGauge φ z := sq_im_le_normSq_sub_one _
      have hu1 : |(φ z).im| * (F.reach / 2) ≤ cutGauge φ z := by
        rcases lt_or_ge 0 (φ z).re with hre | hre
        · have := (hFiff z).1 hc hre
          rw [← sq_abs] at hDu
          nlinarith [abs_nonneg (φ z).im]
        · rw [cutGauge, normSq_sub_one_eq (hφ.norm_eq_one z hs)]
          nlinarith [Complex.abs_im_le_norm (φ z), hφ.norm_eq_one z hs, F.reach_le,
            F.radius_le]
      rw [show P.resolution φ g ε z = cutGauge φ z * t - 2 * ε * (φ z).im by
        rw [resolution, hgt, hμ]]
      have h2 : |t * (2 * ε * (φ z).im)| ≤ t * t * cutGauge φ z := by
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε), ← abs_mul_abs_self t,
          habs, mul_assoc F.reach F.reach]
        refine mul_le_mul_of_nonneg_left ?_ hr.le
        have hb := (div_le_iff₀ (half_pos hr)).1 (show 2 * ε / (F.reach / 2) ≤ F.reach from by
          rw [div_le_iff₀ (half_pos hr)]
          nlinarith [hF.eps_speed, F.one_le_speed, pow_pos (half_pos hr) 2, F.reach_le,
            F.radius_le, mul_le_mul_of_nonneg_left (show F.reach / 2 ≤ 1 / 2 by
              linarith [F.reach_le, F.radius_le]) (pow_pos (half_pos hr) 2).le])
        nlinarith [abs_nonneg (φ z).im]
      linarith [(abs_le.1 h2).2]
    have h1 := hsign (-F.reach) ⟨le_rfl, by linarith⟩ (by rw [abs_neg, abs_of_pos hr])
    have h2 := hsign F.reach ⟨by linarith, le_rfl⟩ (abs_of_pos hr)
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc (a := -F.reach) (b := F.reach) (by linarith)
      (hcont p).continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by nlinarith [h1], by nlinarith [h2]⟩)
    obtain ⟨hs, hgt, hη', hc⟩ := horb p hp t ht
    have hgauge := hF.gauge_and_level_of_far hφ hs ((hFiff _).1 hc) h0
    refine ⟨_, ⟨⟨hη', (pow_pos (half_pos hr) 2).trans_le hgauge.1, h0⟩, hc⟩, ?_⟩
    show F.levelFlow (-g _) _ = p
    rw [hgt, ← F.isFlowOf_levelFlow.map_add, neg_add_cancel, F.isFlowOf_levelFlow.map_zero]
  let f : K → L := fun z => ⟨fwd z.1, (hfwd z.1 z.2).1⟩
  have hf : Bijective f := by
    refine ⟨fun z z' h => ?_, fun p => ?_⟩
    · have e : fwd z.1 = fwd z'.1 := congrArg Subtype.val h
      have hmem : ∀ y : K, g y.1 ∈ {t ∈ Icc (-F.reach) F.reach |
          P.resolution φ g ε (F.levelFlow t (fwd y.1)) = 0} := fun y =>
        ⟨abs_le.1 (hK0 y.1 y.2), by rw [(hfwd y.1 y.2).2]; exact y.2.1.2.2⟩
      have hz : g z.1 = g z'.1 := huniq _ (hfwd z'.1 z'.2).1 (e ▸ hmem z) (hmem z')
      refine Subtype.ext ?_
      rw [← (hfwd z.1 z.2).2, ← (hfwd z'.1 z'.2).2, e, hz]
    · obtain ⟨z, hz, he⟩ := hex p.1 p.2
      exact ⟨⟨z, hz⟩, Subtype.ext he⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let E : K ≃ₜ L := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((F.isFlowOf_levelFlow.contMDiff.continuous.comp
      ((hg.continuous.comp continuous_subtype_val).neg.prodMk continuous_subtype_val)).subtype_mk _)
  have hreg : ∀ z : K, ((E z).1 ∈ farRegion φ (F.reach / 2) ↔
      z.1 ∈ farRegion φ (F.reach / 2)) ∧
      ((E z).1 ∈ nearRegion φ F.reach ↔ z.1 ∈ nearRegion φ F.reach) := fun z => by
    have hgz := hK0 z.1 z.2
    have hzs := hF.subset_side z.2.1
    exact ⟨(levelFlow_regions hφ hzs hgz (by rwa [abs_neg]) hw).1,
      (levelFlow_regions hφ hzs hgz (by rwa [abs_neg]) le_rfl).2.1⟩
  have hsub : farRegion φ (F.reach / 2) ⊆ Fc := fun z h => h.imp le_of_lt le_of_lt
  refine ⟨{
    toFun := fun z => ⟨(E ⟨z.1, z.2.1, hsub z.2.2⟩).1, (E ⟨z.1, z.2.1, hsub z.2.2⟩).2.1,
      ((hreg _).1).2 z.2.2⟩
    invFun := fun p => ⟨(E.symm ⟨p.1, p.2.1, hsub p.2.2⟩).1,
      (E.symm ⟨p.1, p.2.1, hsub p.2.2⟩).2.1, ((hreg _).1).1 (by
        rw [E.apply_symm_apply]; exact p.2.2)⟩
    left_inv := fun z => Subtype.ext
      (congrArg Subtype.val (E.symm_apply_apply ⟨z.1, z.2.1, hsub z.2.2⟩) :)
    right_inv := fun p => Subtype.ext
      (congrArg Subtype.val (E.apply_symm_apply ⟨p.1, p.2.1, hsub p.2.2⟩) :)
    continuous_toFun := (continuous_subtype_val.comp (E.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp (E.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _ },
    fun z => (hreg ⟨z.1, z.2.1, hsub z.2.2⟩).2, fun _ => rfl⟩

omit hF [IsManifold (𝓡 3) ∞ N] [T2Space N] in
theorem continuous_im (hφ : P.IsSheet φ) : Continuous fun z => (φ z).im :=
  Complex.continuous_im.comp hφ.contMDiff.continuous

/-- Near one the resolution is a graph over the sheet where the level function is not small: the
flow across the sheet carries it there. -/
theorem exists_homeomorph_near (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
    ∃ e : ↥(P.resolved φ g η ε ∩ nearRegion φ F.reach) ≃ₜ
        ↥(P.sheet φ ∩ {z | η ≤ P.height z} ∩ {z | 2 * ε * gaugeRatio F.reach < |g z|}),
      ∀ x, (e x).1 = F.sheetFlow (-(φ x.1).im) x.1 := by
  have hε := hF.eps_pos
  have hr := F.reach_pos
  have hτ := F.radius_pos
  have hr2 : F.reach ≤ 1 / 2 := by linarith [F.reach_le, F.radius_le]
  have hres := contMDiff_resolution (ε := ε) hφ hg
  have hH := P.continuous_height
  set a := 2 * ε * gaugeRatio F.reach
  have hκw : 0 < gaugeRatio F.reach :=
    (gaugeRatio_bounds hr.ne' (by rwa [abs_of_pos hr])).2.2.2 hr
  have ha : 0 < a := by positivity
  have haτ : a < F.radius / 4 := by
    have h := (gaugeRatio_bounds hr.ne' (by rwa [abs_of_pos hr])).2.1
    rw [abs_of_pos hκw, abs_of_pos hr, le_div_iff₀ hr] at h
    have h2 : 2 * ε < F.reach * (F.radius / 4) := by
      nlinarith [hF.eps_speed, F.one_le_speed, F.reach_le, F.radius_le, mul_pos hr hr]
    refine lt_of_mul_lt_mul_right ?_ hr.le
    calc a * F.reach = 2 * ε * (gaugeRatio F.reach * F.reach) := by ring
      _ ≤ 2 * ε * 1 := mul_le_mul_of_nonneg_left h (by linarith)
      _ < F.reach * (F.radius / 4) := by linarith
      _ = F.radius / 4 * F.reach := mul_comm _ _
  have hanti : ∀ s : ℝ, s ≠ 0 → |s| ≤ F.reach →
      gaugeRatio F.reach ≤ |gaugeRatio s| ∧
        (|gaugeRatio s| ≤ gaugeRatio F.reach → |s| = F.reach) := by
    intro s hs0 hs
    have hpos : 0 < |s| := abs_pos.2 hs0
    have e : |gaugeRatio s| = (1 + √(1 - s ^ 2)) / (2 * |s|) := by
      rw [gaugeRatio, abs_div, abs_mul, abs_two, abs_of_pos (by positivity)]
    have hsq : √(1 - F.reach ^ 2) ≤ √(1 - s ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_abs s])
    rw [e, gaugeRatio]
    refine ⟨?_, fun h => ?_⟩
    · gcongr
    · rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
      refine le_antisymm hs ?_
      nlinarith [Real.sqrt_nonneg (1 - F.reach ^ 2), Real.sqrt_nonneg (1 - s ^ 2)]
  set K : Set N := P.resolved φ g η ε ∩ {z | 0 ≤ (φ z).re ∧ |(φ z).im| ≤ F.reach}
  set L : Set N := P.sheet φ ∩ {z | η ≤ P.height z} ∩ {z | a ≤ |g z|}
  have hKfacts : ∀ z ∈ K, z ∈ P.side ∧ 0 < P.height z ∧ 0 < (φ z).re ∧ (φ z).im ≠ 0 ∧
      g z = 2 * ε * gaugeRatio (φ z).im := fun z hz => by
    have hzs := hF.subset_side hz.1
    have hH0 : 0 < P.height z := hF.height_pos.trans_le hz.1.1
    have hre := re_pos_of_im_le hφ hzs hz.2.1 (hz.2.2.trans hr2)
    have hne := im_ne_zero_of_gauge_pos hφ hzs hz.1.2.1 hre.le
    refine ⟨hzs, hH0, hre, hne, ?_⟩
    rw [(hF.deriv_sheetField hφ hg hH0 hre (hz.2.2.trans (by linarith)) hne hz.1.2.2).1,
      heightProfile_of_ge hε (by linarith [hF.eps_le, hz.1.1])]
  have hKc : IsCompact K := by
    obtain ⟨b, hb, hbD⟩ := hF.exists_pos_le_gauge hφ hg
    rw [show K = P.side ∩ ({z | η ≤ P.height z} ∩ {z | b ≤ cutGauge φ z} ∩
      {z | P.resolution φ g ε z = 0} ∩ {z | 0 ≤ (φ z).re ∧ |(φ z).im| ≤ F.reach}) from
      Set.ext fun z => ⟨fun hz => ⟨hF.subset_side hz.1, ⟨⟨hz.1.1,
          hbD z (hF.subset_side hz.1) hz.1.1 hz.1.2.1 hz.1.2.2⟩, hz.1.2.2⟩, hz.2⟩,
        fun ⟨_, ⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨h1, hb.trans_le h2, h3⟩, h4⟩⟩]
    exact P.isCompact_side.inter_right ((((isClosed_le continuous_const hH).inter
      (isClosed_le continuous_const (contMDiff_cutGauge hφ.contMDiff).continuous)).inter
      (isClosed_eq hres.continuous continuous_const)).inter
      ((isClosed_le continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)).inter
        (isClosed_le (continuous_im hφ).abs continuous_const)))
  let fwd : N → N := fun z => F.sheetFlow (-(φ z).im) z
  have hfwd : ∀ z ∈ K, fwd z ∈ L ∧ F.sheetFlow (φ z).im (fwd z) = z ∧
      0 < (φ z).im * g (fwd z) ∧ (|g (fwd z)| ≤ a ↔ |(φ z).im| = F.reach) := by
    intro z hz
    obtain ⟨hzs, -, hre, hne, hgz⟩ := hKfacts z hz
    obtain ⟨hs, hre', hu', hg1, hg2, hH1, hH2⟩ := F.sheet_orbit z hzs hre.le
      (hz.2.2.trans (by linarith)) (-(φ z).im) (by rw [abs_neg]; linarith [hz.2.2])
    have hsheet : fwd z ∈ P.sheet φ :=
      ⟨hs, hφ.eq_one_of_im_eq_zero hs (by rw [hu', add_neg_cancel]) hre'.le⟩
    obtain ⟨hκ1, hκ2⟩ := hanti _ hne hz.2.2
    have hs2 := hz.2.2.trans hr2
    have hmul : 0 < (φ z).im * g z := by
      rw [hgz]
      rcases lt_or_gt_of_ne hne with h | h
      · refine mul_pos_of_neg_of_neg h (mul_neg_of_pos_of_neg (by linarith) ?_)
        exact lt_of_le_of_ne (not_lt.1 fun h' => h.not_gt ((gaugeRatio_bounds hne hs2).2.2.1 h'))
          fun h' => by
            have := (gaugeRatio_bounds hne hs2).1
            rw [h', abs_zero] at this
            exact this.not_gt (by positivity)
      · exact mul_pos h (mul_pos (by linarith) ((gaugeRatio_bounds hne hs2).2.2.2 h))
    have habs : |g z| = 2 * ε * |gaugeRatio (φ z).im| := by
      rw [hgz, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε)]
    have hlow : a ≤ |g z| := habs.symm ▸ mul_le_mul_of_nonneg_left hκ1 (by linarith)
    have hback : F.sheetFlow (φ z).im (fwd z) = z := by
      show F.sheetFlow _ (F.sheetFlow _ z) = z
      rw [← F.isFlowOf_sheetFlow.map_add, add_neg_cancel, F.isFlowOf_sheetFlow.map_zero]
    rcases le_or_gt |g z| (F.radius / 2) with hle | hgt
    · have e : g (fwd z) = g z := hg1 hle
      refine ⟨⟨⟨hsheet, (hF.height_le_iff hH1 hH2).2 hz.1.1⟩, by
          show a ≤ |g (fwd z)|
          rwa [e]⟩, hback, by rwa [e], ?_⟩
      rw [e]
      refine ⟨fun h => hκ2 (le_of_mul_le_mul_left (habs.symm.le.trans h) (by linarith)),
        fun h => ?_⟩
      rw [habs]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [gaugeRatio, gaugeRatio, abs_div, abs_mul, abs_two, h, abs_of_pos (by positivity),
        show (φ z).im ^ 2 = F.reach ^ 2 by rw [← sq_abs, h]]
    · have h1 := abs_le.1 hg2
      have hbig : F.radius / 4 < |g (fwd z)| := by
        linarith [abs_sub_abs_le_abs_sub (g z) (g (fwd z)), abs_sub_comm (g z) (g (fwd z))]
      refine ⟨⟨⟨hsheet, (hF.height_le_iff hH1 hH2).2 hz.1.1⟩,
        show a ≤ |g (fwd z)| by linarith⟩, hback, ?_, iff_of_false (by linarith) fun h => ?_⟩
      · rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hgneg : g z < 0 := neg_of_mul_pos_right hmul hneg.le
          rw [abs_of_neg hgneg] at hgt
          exact mul_pos_of_neg_of_neg hneg (by linarith)
        · have hgpos : 0 < g z := pos_of_mul_pos_right hmul hpos.le
          rw [abs_of_pos hgpos] at hgt
          exact mul_pos hpos (by linarith)
      · have : |g z| = a := by
          rw [habs, gaugeRatio, abs_div, abs_mul, abs_two, h, abs_of_pos (by positivity),
            show (φ z).im ^ 2 = F.reach ^ 2 by rw [← sq_abs, h]]
          rfl
        linarith
  -- on each orbit from the sheet there is one zero on the side of the level function
  have horb : ∀ l ∈ L, ∀ s, |s| ≤ F.reach → F.sheetFlow s l ∈ P.side ∧
      0 < (φ (F.sheetFlow s l)).re ∧ (φ (F.sheetFlow s l)).im = s ∧
      η ≤ P.height (F.sheetFlow s l) ∧ (|g l| ≤ F.radius / 2 → g (F.sheetFlow s l) = g l) ∧
      |g (F.sheetFlow s l) - g l| ≤ F.radius / 4 := by
    intro l hl s hs
    have h1 : φ l = 1 := hl.1.1.2
    have hu0 : (φ l).im = 0 := by rw [h1, Complex.one_im]
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := F.sheet_orbit l hl.1.1.1
      (by rw [h1, Complex.one_re]; exact zero_le_one) (by rw [hu0, abs_zero]; linarith) s
      (by linarith)
    exact ⟨o1, o2, by rw [o3, hu0, zero_add], (hF.height_le_iff o6 o7).2 hl.1.2, o4, o5⟩
  have hval : ∀ l ∈ L, ∀ s, s ≠ 0 → |s| ≤ F.reach → P.resolution φ g ε (F.sheetFlow s l) =
      gaugeOfIm s * (g (F.sheetFlow s l) - 2 * ε * gaugeRatio s) := by
    intro l hl s hs0 hs
    obtain ⟨o1, o2, o3, o4, -, -⟩ := horb l hl s hs
    have hκ := gaugeRatio_mul_gaugeOfIm hs0 (hs.trans hr2)
    rw [resolution, heightProfile_of_ge hε (by linarith [hF.eps_le]), o3,
      show cutGauge φ (F.sheetFlow s l) = gaugeOfIm s from
        (normSq_sub_one_eq_gaugeOfIm (hφ.norm_eq_one _ o1) o2.le).trans (by rw [o3])]
    linear_combination (2 * ε) * hκ
  have hgauge : ∀ s : ℝ, s ≠ 0 → |s| ≤ F.reach → 0 < gaugeOfIm s := fun s hs0 hs => by
    have hs' := hs.trans hr2
    have h := gaugeRatio_mul_gaugeOfIm hs0 hs'
    obtain ⟨-, -, hiff⟩ := gaugeRatio_bounds hs0 hs'
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · refine pos_of_mul_neg_right ?_ (not_lt.1 fun h' => hneg.not_gt (hiff.1 h'))
      rwa [h]
    · exact pos_of_mul_pos_right (h.symm ▸ hpos) (hiff.2 hpos).le
  have hcont : ∀ l (σ : ℝ),
      Continuous fun t => σ * P.resolution φ g ε (F.sheetFlow (σ * t) l) := fun l σ =>
    continuous_const.mul (hres.continuous.comp
      (F.isFlowOf_sheetFlow.contMDiff.continuous.comp
        ((continuous_const.mul continuous_id).prodMk continuous_const)))
  have huniq : ∀ l ∈ L, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ t₀ > (0 : ℝ),
      {t ∈ Icc t₀ F.reach | σ * P.resolution φ g ε (F.sheetFlow (σ * t) l) = 0}.Subsingleton := by
    intro l hl σ hσ t₀ ht₀
    refine subsingleton_zeros_of_deriv_pos (hcont l σ).continuousOn fun t ht h0 => ?_
    have htpos : 0 < t := ht₀.trans_le ht.1
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have habs : |σ * t| = t := by rcases hσ with rfl | rfl <;> simp [abs_of_pos htpos]
    obtain ⟨o1, o2, o3, o4, -, -⟩ := horb l hl (σ * t) (habs.trans_le ht.2)
    set z := F.sheetFlow (σ * t) l
    have hne : (φ z).im ≠ 0 := by rw [o3]; exact mul_ne_zero hσ0 htpos.ne'
    have hHz : 0 < P.height z := hF.height_pos.trans_le o4
    have hz0 : P.resolution φ g ε z = 0 := (mul_eq_zero.1 h0).resolve_left hσ0
    obtain ⟨-, -, m, hm, hmle⟩ := hF.deriv_sheetField hφ hg hHz o2
      (by rw [o3, habs]; linarith [ht.2]) hne hz0
    refine ⟨_, (((hasDerivAt_flow F.isFlowOf_sheetFlow hres l (σ * t)).comp t
      ((hasDerivAt_id' t).const_mul σ)).const_mul σ), ?_⟩
    rw [mul_one, show σ * (mvfderiv (𝓡 3) (P.resolution φ g ε) z (F.sheetField z) * σ) =
      mvfderiv (𝓡 3) (P.resolution φ g ε) z (F.sheetField z) * (σ * σ) by ring, hσσ, mul_one, hm]
    refine mul_pos ?_ (lt_of_lt_of_le ?_ hmle)
    · rw [show cutGauge φ z = gaugeOfIm (σ * t) from
        (normSq_sub_one_eq_gaugeOfIm (hφ.norm_eq_one _ o1) o2.le).trans (by rw [o3])]
      exact hgauge _ (mul_ne_zero hσ0 htpos.ne') (habs.trans_le ht.2)
    · exact div_pos (heightProfile_pos hε hHz) (by positivity)
  have hex : ∀ l ∈ L, ∃ z ∈ K, fwd z = l := by
    intro l hl
    have hgl : 0 < |g l| := ha.trans_le hl.2
    obtain ⟨σ, hσ, hσg⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * g l = |g l| := by
      rcases le_or_gt 0 (g l) with h | h
      · exact ⟨1, .inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
      · exact ⟨-1, .inr rfl, by rw [neg_one_mul, abs_of_neg h]⟩
    set G := |g l| + F.radius
    set t₀ := min F.reach (ε / G)
    have hG : 0 < G := by positivity
    have ht₀ : 0 < t₀ := lt_min hr (by positivity)
    have hq : ∀ t ∈ Icc t₀ F.reach, σ * P.resolution φ g ε (F.sheetFlow (σ * t) l) =
        gaugeOfIm t * (σ * g (F.sheetFlow (σ * t) l) - 2 * ε * gaugeRatio t) := fun t ht => by
      have htpos : 0 < t := ht₀.trans_le ht.1
      have habs : |σ * t| = t := by rcases hσ with rfl | rfl <;> simp [abs_of_pos htpos]
      rw [hval l hl _ (by rcases hσ with rfl | rfl <;> simp [htpos.ne'])
        (habs.trans_le ht.2)]
      rcases hσ with rfl | rfl
      · simp
      · simp only [neg_one_mul, gaugeOfIm, gaugeRatio, neg_sq, mul_neg, div_neg]
        ring
    have habs : ∀ t ∈ Icc t₀ F.reach, |σ * t| ≤ F.reach := fun t ht => by
      rcases hσ with rfl | rfl <;> simp [abs_of_pos (ht₀.trans_le ht.1), ht.2]
    have hlo : t₀ ∈ Icc t₀ F.reach := ⟨le_rfl, min_le_left _ _⟩
    have hhi : F.reach ∈ Icc t₀ F.reach := ⟨min_le_left _ _, le_rfl⟩
    have hσd : ∀ t ∈ Icc t₀ F.reach,
        abs (σ * g (F.sheetFlow (σ * t) l) - |g l|) ≤ F.radius / 4 := fun t ht => by
      rw [← hσg, ← mul_sub, abs_mul,
        show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]
      exact (horb l hl _ (habs t ht)).2.2.2.2.2
    have hneg : σ * P.resolution φ g ε (F.sheetFlow (σ * t₀) l) ≤ 0 := by
      rw [hq t₀ hlo]
      refine mul_nonpos_of_nonneg_of_nonpos
        (hgauge t₀ ht₀.ne' (by rw [abs_of_pos ht₀]; exact hlo.2)).le ?_
      have h1 := (gaugeRatio_bounds ht₀.ne' (by rw [abs_of_pos ht₀]; linarith [hlo.2]))
      have h2 : t₀ * G ≤ ε := (le_div_iff₀ hG).1 (min_le_right _ _)
      have hκ0 := h1.2.2.2 ht₀
      have h3 := h1.1
      rw [abs_of_pos hκ0, abs_of_pos ht₀, div_le_iff₀ (by positivity)] at h3
      have h4 : G ≤ 2 * ε * gaugeRatio t₀ := by
        refine le_of_mul_le_mul_right ?_ ht₀
        nlinarith
      linarith [(abs_le.1 (hσd t₀ hlo)).2]
    have hnn : 0 ≤ σ * P.resolution φ g ε (F.sheetFlow (σ * F.reach) l) := by
      rw [hq _ hhi]
      refine mul_nonneg (hgauge _ hr.ne' (abs_of_pos hr).le).le (sub_nonneg.2 ?_)
      show a ≤ _
      rcases le_or_gt |g l| (F.radius / 2) with h | h
      · rw [(horb l hl _ (habs _ hhi)).2.2.2.2.1 h, hσg]
        exact hl.2
      · linarith [(abs_le.1 (hσd _ hhi)).1]
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc hlo.2 (hcont l σ).continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hneg, hnn⟩)
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨o1, o2, o3, o4, -, -⟩ := horb l hl _ (habs t ht)
    have htpos : 0 < t := ht₀.trans_le ht.1
    refine ⟨_, ⟨⟨o4, ?_, (mul_eq_zero.1 h0).resolve_left hσ0⟩, o2.le,
      show |(φ _).im| ≤ F.reach by rw [o3]; exact habs t ht⟩, ?_⟩
    · rw [show cutGauge φ (F.sheetFlow (σ * t) l) = gaugeOfIm (σ * t) from
        (normSq_sub_one_eq_gaugeOfIm (hφ.norm_eq_one _ o1) o2.le).trans (by rw [o3])]
      exact hgauge _ (mul_ne_zero hσ0 htpos.ne') (habs t ht)
    · show F.sheetFlow (-(φ _).im) _ = l
      rw [o3, ← F.isFlowOf_sheetFlow.map_add, neg_add_cancel, F.isFlowOf_sheetFlow.map_zero]
  let f : K → L := fun z => ⟨fwd z.1, (hfwd z.1 z.2).1⟩
  have hf : Bijective f := by
    refine ⟨fun z z' h => ?_, fun l => ?_⟩
    · have e : fwd z.1 = fwd z'.1 := congrArg Subtype.val h
      obtain ⟨hl, hb, hs, -⟩ := hfwd z.1 z.2
      obtain ⟨hl', hb', hs', -⟩ := hfwd z'.1 z'.2
      rw [← e] at hs'
      set l := fwd z.1 with hldef
      obtain ⟨σ, hσ, hσl⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * g l := by
        rcases lt_or_gt_of_ne (show g l ≠ 0 from fun h0 => by simp [h0] at hs) with h | h
        · exact ⟨-1, .inr rfl, by linarith⟩
        · exact ⟨1, .inl rfl, by linarith⟩
      have hmem : ∀ y : K, fwd y.1 = l → 0 < (φ y.1).im * g l →
          0 < σ * (φ y.1).im ∧ σ * (φ y.1).im ≤ F.reach ∧
            σ * P.resolution φ g ε (F.sheetFlow (σ * (σ * (φ y.1).im)) l) = 0 := by
        intro y hy hpos
        have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
        refine ⟨pos_of_mul_pos_left (a := σ * (φ y.1).im) (b := σ * g l) (by
          rw [show σ * (φ y.1).im * (σ * g l) = (σ * σ) * ((φ y.1).im * g l) by ring, hσσ,
            one_mul]
          exact hpos) hσl.le, ?_, ?_⟩
        · exact (le_abs_self _).trans_eq (by
            rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul])
            |>.trans y.2.2.2
        · rw [← mul_assoc, hσσ, one_mul, ← hy, (hfwd y.1 y.2).2.1, y.2.1.2.2, mul_zero]
      obtain ⟨p1, p2, p3⟩ := hmem z rfl hs
      obtain ⟨q1, q2, q3⟩ := hmem z' e.symm hs'
      have := huniq l hl σ hσ _ (lt_min p1 q1) ⟨⟨min_le_left _ _, p2⟩, p3⟩
        ⟨⟨min_le_right _ _, q2⟩, q3⟩
      have hu : (φ z.1).im = (φ z'.1).im :=
        mul_left_cancel₀ (by rcases hσ with rfl | rfl <;> norm_num) this
      exact Subtype.ext (by rw [← hb, ← hb', hu, e])
    · obtain ⟨z, hz, he⟩ := hex l.1 l.2
      exact ⟨⟨z, hz⟩, Subtype.ext he⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  let E : K ≃ₜ L := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((F.isFlowOf_sheetFlow.contMDiff.continuous.comp
      (((continuous_im hφ).comp continuous_subtype_val).neg.prodMk
        continuous_subtype_val)).subtype_mk _)
  have hiff : ∀ z : K, a < |g (E z).1| ↔ z.1 ∈ nearRegion φ F.reach := fun z => by
    rw [← not_le, show (E z).1 = fwd z.1 from rfl, (hfwd z.1 z.2).2.2.2]
    exact ⟨fun h => ⟨(hKfacts z.1 z.2).2.2.1, lt_of_le_of_ne z.2.2.2 h⟩, fun h => h.2.ne⟩
  have hsub : nearRegion φ F.reach ⊆ {z | 0 ≤ (φ z).re ∧ |(φ z).im| ≤ F.reach} :=
    fun z h => ⟨h.1.le, h.2.le⟩
  have hle : ∀ l : ↥(P.sheet φ ∩ {z | η ≤ P.height z} ∩ {z | a < |g z|}), a ≤ |g l.1| :=
    fun l => (show a < |g l.1| from l.2.2).le
  exact ⟨{
    toFun := fun z => ⟨(E ⟨z.1, z.2.1, hsub z.2.2⟩).1, (E ⟨z.1, z.2.1, hsub z.2.2⟩).2.1,
      (hiff ⟨z.1, z.2.1, hsub z.2.2⟩).2 z.2.2⟩
    invFun := fun l => ⟨(E.symm ⟨l.1, l.2.1, hle l⟩).1,
      (E.symm ⟨l.1, l.2.1, hle l⟩).2.1, (hiff _).1 (by
        rw [E.apply_symm_apply]; exact l.2.2)⟩
    left_inv := fun z => Subtype.ext
      (congrArg Subtype.val (E.symm_apply_apply ⟨z.1, z.2.1, hsub z.2.2⟩) :)
    right_inv := fun l => Subtype.ext
      (congrArg Subtype.val (E.apply_symm_apply ⟨l.1, l.2.1, hle l⟩) :)
    continuous_toFun := (continuous_subtype_val.comp (E.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp (E.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _ }, fun _ => rfl⟩

omit [T2Space N] in
/-- Near one the level is the product of the crossing and an interval. -/
theorem nonempty_homeomorph_level_strip (hφ : P.IsSheet φ) {J : Set ℝ}
    (hJ : ∀ s ∈ J, |s| ≤ F.reach) :
    Nonempty (↥(P.side ∩ g ⁻¹' {0} ∩ {z | η ≤ P.height z} ∩
        {z | 0 < (φ z).re ∧ (φ z).im ∈ J}) ≃ₜ
      ↥(P.crossing φ g η) × J) := by
  set X := P.side ∩ g ⁻¹' {0} ∩ {z | η ≤ P.height z} ∩ {z | 0 < (φ z).re ∧ (φ z).im ∈ J}
  have hr := F.reach_pos
  have hc := F.isFlowOf_sheetFlow.contMDiff.continuous
  have hto : ∀ z : X, F.sheetFlow (-(φ z.1).im) z.1 ∈ P.crossing φ g η := fun z => by
    obtain ⟨⟨⟨hzs, hz0⟩, hzη⟩, hre, hzJ⟩ := z.2
    obtain ⟨o1, o2, o3, o4, -, o6, o7⟩ := F.sheet_orbit z.1 hzs hre.le
      ((hJ _ hzJ).trans (by linarith)) (-(φ z.1).im) (by rw [abs_neg]; linarith [hJ _ hzJ])
    have hz0' : g z.1 = 0 := hz0
    exact ⟨⟨o1, hφ.eq_one_of_im_eq_zero o1 (by rw [o3, add_neg_cancel]) o2.le⟩,
      (hF.height_le_iff o6 o7).2 hzη,
      (o4 (by rw [hz0', abs_zero]; linarith [F.radius_pos])).trans hz0'⟩
  have hinv : ∀ q : ↥(P.crossing φ g η) × J,
      F.sheetFlow q.2.1 q.1.1 ∈ X ∧ (φ (F.sheetFlow q.2.1 q.1.1)).im = q.2.1 := fun q => by
    obtain ⟨⟨hls, hl1⟩, hlη, hl0⟩ := q.1.2
    obtain ⟨o1, o2, o3, o4, -, o6, o7⟩ := F.sheet_orbit q.1.1 hls
      (by rw [hl1, Complex.one_re]; exact zero_le_one)
      (by rw [hl1, Complex.one_im, abs_zero]; linarith) q.2.1 (by linarith [hJ _ q.2.2])
    rw [hl1, Complex.one_im, zero_add] at o3
    exact ⟨⟨⟨⟨o1, (o4 (by rw [hl0, abs_zero]; linarith [F.radius_pos])).trans hl0⟩,
      (hF.height_le_iff o6 o7).2 hlη⟩, o2, by rw [o3]; exact q.2.2⟩, o3⟩
  exact ⟨{
    toFun := fun z => (⟨_, hto z⟩, ⟨(φ z.1).im, z.2.2.2⟩)
    invFun := fun q => ⟨_, (hinv q).1⟩
    left_inv := fun z => Subtype.ext (by
      show F.sheetFlow _ (F.sheetFlow _ _) = _
      rw [← F.isFlowOf_sheetFlow.map_add, add_neg_cancel, F.isFlowOf_sheetFlow.map_zero])
    right_inv := fun q => by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext (hinv q).2)
      show F.sheetFlow (-(φ _).im) _ = q.1.1
      rw [(hinv q).2, ← F.isFlowOf_sheetFlow.map_add, neg_add_cancel,
        F.isFlowOf_sheetFlow.map_zero]
    continuous_toFun := ((hc.comp (((continuous_im hφ).comp continuous_subtype_val).neg.prodMk
      continuous_subtype_val)).subtype_mk _).prodMk
      (((continuous_im hφ).comp continuous_subtype_val).subtype_mk _)
    continuous_invFun := (hc.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _ }⟩

omit [T2Space N] in
/-- Near the level the sheet is the product of the crossing and an interval. -/
theorem nonempty_homeomorph_sheet_strip (hg : Continuous g) {J : Set ℝ}
    (hJ : ∀ s ∈ J, |s| ≤ F.reach) :
    Nonempty (↥(P.sheet φ ∩ {z | η ≤ P.height z} ∩ {z | g z ∈ J}) ≃ₜ
      ↥(P.crossing φ g η) × J) := by
  set X := P.sheet φ ∩ {z | η ≤ P.height z} ∩ {z | g z ∈ J}
  have hr := F.reach_pos
  have hc := F.isFlowOf_levelFlow.contMDiff.continuous
  have hto : ∀ z : X, F.levelFlow (-g z.1) z.1 ∈ P.crossing φ g η := fun z => by
    obtain ⟨⟨⟨hzs, hz1⟩, hzη⟩, hzJ⟩ := z.2
    obtain ⟨o1, o2, o3, -, -, o6, o7⟩ := F.level_orbit z.1 hzs
      ((hJ _ hzJ).trans (by linarith)) (-g z.1) (by rw [abs_neg]; linarith [hJ _ hzJ])
    exact ⟨⟨o1, (o3 (by rw [hz1, Complex.one_im, abs_zero]; linarith [F.radius_pos])
      (by rw [hz1, Complex.one_re]; exact zero_le_one)).trans hz1⟩,
      (hF.height_le_iff o6 o7).2 hzη, by rw [o2, add_neg_cancel]⟩
  have hinv : ∀ q : ↥(P.crossing φ g η) × J,
      F.levelFlow q.2.1 q.1.1 ∈ X ∧ g (F.levelFlow q.2.1 q.1.1) = q.2.1 := fun q => by
    obtain ⟨⟨hls, hl1⟩, hlη, hl0⟩ := q.1.2
    obtain ⟨o1, o2, o3, -, -, o6, o7⟩ := F.level_orbit q.1.1 hls
      (by rw [hl0, abs_zero]; linarith) q.2.1 (by linarith [hJ _ q.2.2])
    rw [hl0, zero_add] at o2
    exact ⟨⟨⟨⟨o1, (o3 (by rw [hl1, Complex.one_im, abs_zero]; linarith [F.radius_pos])
      (by rw [hl1, Complex.one_re]; exact zero_le_one)).trans hl1⟩,
      (hF.height_le_iff o6 o7).2 hlη⟩, show g _ ∈ J by rw [o2]; exact q.2.2⟩, o2⟩
  exact ⟨{
    toFun := fun z => (⟨_, hto z⟩, ⟨g z.1, z.2.2⟩)
    invFun := fun q => ⟨_, (hinv q).1⟩
    left_inv := fun z => Subtype.ext (by
      show F.levelFlow _ (F.levelFlow _ _) = _
      rw [← F.isFlowOf_levelFlow.map_add, add_neg_cancel, F.isFlowOf_levelFlow.map_zero])
    right_inv := fun q => by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext (hinv q).2)
      show F.levelFlow (-g _) _ = q.1.1
      rw [(hinv q).2, ← F.isFlowOf_levelFlow.map_add, neg_add_cancel,
        F.isFlowOf_levelFlow.map_zero]
    continuous_toFun := ((hc.comp ((hg.comp continuous_subtype_val).neg.prodMk
      continuous_subtype_val)).subtype_mk _).prodMk ((hg.comp continuous_subtype_val).subtype_mk _)
    continuous_invFun := (hc.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _ }⟩

end CrossingFrame.IsFine

end Sutured.Piece

end Canon

end
