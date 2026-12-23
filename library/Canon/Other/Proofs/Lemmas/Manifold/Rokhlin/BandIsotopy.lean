import Canon.Other.Proofs.Lemmas.Manifold.Flow.Clock
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.FlowTwist
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelTime
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MorseFilling

/-!
# An isotopy of a level realised by the field in a band

A gradient-like field can be normalised so that its function rises at unit speed in given bands
free of critical values. An isotopy of the bottom level of such a band is then put into the band:
the new field is gradient-like, still normalised, the old one outside the band, and its orbits
cross the band as the old ones after the isotopy.

## Main definitions

* `Canon.IsGradientLike.levelClock`: the clock of a regular level, with section the level.

## Main results

* `Canon.IsGradientLike.exists_unit_on`: normalised fields;
* `Canon.IsGradientLike.exists_bandTwist`: the isotopy put into the band.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon

namespace IsGradientLike

variable {m : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [IsManifold (𝓡 (m + 1)) ∞ X] [T2Space X]
  {f : X → ℝ} {V : X → EuclideanSpace ℝ (Fin (m + 1))} {φ : ℝ → X → X}

/-- Below a proper height a gradient-like field is normalised on a compact set of regular values:
the new one has a flow and the function rises at unit speed along it over that set. Over a given
closed set of values away from that set, and below a height above the critical values, it is the
old field. -/
theorem exists_unit_on (h : IsGradientLike f V) (hf : IsMorseFunction (𝓡 (m + 1)) f) {top : ℝ}
    (hlt : ∀ x, f x < top) (hsub : ∀ b < top, IsCompact {x | f x ≤ b})
    (hfin : {x | IsCriticalPoint (𝓡 (m + 1)) f x}.Finite) {K : Set ℝ} (hK : IsCompact K)
    (hKc : ∀ x, IsCriticalPoint (𝓡 (m + 1)) f x → f x ∉ K) (hKtop : ∀ t ∈ K, t < top)
    {A : Set ℝ} (hA : IsClosed A) (hAK : Disjoint A K) :
    ∃ V' φ', IsGradientLike f V' ∧ IsFlowOf φ' V' ∧
      (∀ x, f x ∈ K → differential (𝓡 (m + 1)) 𝓘(ℝ, ℝ) f x (V' x) = 1) ∧
      ∃ s, (∀ x, IsCriticalPoint (𝓡 (m + 1)) f x → f x < s) ∧
        ∀ x, f x ≤ s → f x ∈ A → V' x = V x := by
  classical
  have hC := hfin.image f
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ)
    (hC.isClosed.union hA) hK.isClosed
    (Disjoint.union_left (disjoint_left.2 fun t ⟨x, hx, e⟩ ht => hKc x hx (e ▸ ht) :
      Disjoint (f '' {x | IsCriticalPoint (𝓡 (m + 1)) f x}) K) hAK)
  set D := fun x => differential (𝓡 (m + 1)) 𝓘(ℝ, ℝ) f x (V x) with hDdef
  have hD : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ D := contMDiff_differential_apply hf.1 h.1
  set g := fun x => 1 - χ (f x) + χ (f x) / D x with hgdef
  have hcrit : ∀ x, IsCriticalPoint (𝓡 (m + 1)) f x → ∀ᶠ y in 𝓝 x, g y = 1 := fun x hx => by
    filter_upwards [hf.1.continuous.continuousAt.eventually
      (hχ0.filter_mono (nhds_le_nhdsSet (mem_union_left A (mem_image_of_mem f hx))))] with y hy
    simp [hgdef, hy]
  have hg : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ g := fun x => by
    by_cases hx : IsCriticalPoint (𝓡 (m + 1)) f x
    · exact contMDiffAt_const.congr_of_eventuallyEq (hcrit x hx)
    · have hc : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ fun y => χ (f y) := χ.contMDiff.comp hf.1
      exact (contMDiffAt_const.sub hc.contMDiffAt).add
        (hc.contMDiffAt.div₀ hD.contMDiffAt (h.2.1 x hx).ne')
  have hpos : ∀ x, 0 < g x := fun x => by
    by_cases hx : IsCriticalPoint (𝓡 (m + 1)) f x
    · rw [(hcrit x hx).self_of_nhds]; exact one_pos
    · obtain ⟨h0, h1⟩ := hχ (f x)
      rcases h1.lt_or_eq with h1 | h1
      · exact add_pos_of_pos_of_nonneg (sub_pos.2 h1) (div_nonneg h0 (h.2.1 x hx).le)
      · simp only [hgdef, h1, sub_self, zero_add]
        exact div_pos one_pos (h.2.1 x hx)
  have h₁ : IsGradientLike f fun x => g x • V x := by
    refine ⟨hg.smul_section h.1, fun x hx => ?_, fun p hp => ?_⟩
    · rw [map_smul]
      exact mul_pos (hpos x) (h.2.1 x hx)
    · obtain ⟨i, e, he, hlin⟩ := h.2.2 p hp
      obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (hcrit p hp)
      refine ⟨i, _, he.restr hUo hpU fun _ _ => rfl, fun x hx l => ?_⟩
      rw [e.restr_source' _ hUo] at hx
      simp only [hU x hx.2, one_smul]
      exact hlin x hx.1 l
  obtain ⟨a, ha, hatop⟩ : ∃ a, (∀ t ∈ K ∪ f '' {x | IsCriticalPoint (𝓡 (m + 1)) f x}, t < a) ∧
      a < top := by
    have hlt' : ∀ t ∈ K ∪ f '' {x | IsCriticalPoint (𝓡 (m + 1)) f x}, t < top := by
      rintro t (ht | ⟨x, -, rfl⟩)
      exacts [hKtop t ht, hlt x]
    rcases (K ∪ f '' {x | IsCriticalPoint (𝓡 (m + 1)) f x}).eq_empty_or_nonempty with he | hne
    · exact ⟨top - 1, fun t ht => absurd ht (he ▸ Set.notMem_empty t), by linarith⟩
    · obtain ⟨t₀, ht₀, hmax⟩ := (hK.union hC.isCompact).exists_isMaxOn hne continuousOn_id
      obtain ⟨a, h1, h2⟩ := exists_between (hlt' t₀ ht₀)
      exact ⟨a, fun t ht => (hmax ht).trans_lt h1, h2⟩
  obtain ⟨V', φ', hV', hφ', heq⟩ := h₁.exists_slowed hf hlt hsub
    (fun x hx => ha _ (Or.inr (mem_image_of_mem f hx))) hatop
  refine ⟨V', φ', hV', hφ', fun x hx => ?_, a, fun x hx => ha _ (Or.inr (mem_image_of_mem f hx)),
    fun x hxa hxA => ?_⟩
  swap
  · simp [heq x hxa, hgdef,
      (hχ0.filter_mono (nhds_le_nhdsSet (mem_union_right _ hxA))).self_of_nhds]
  rw [heq x (ha _ (Or.inl hx)).le, map_smul, smul_eq_mul]
  have hxc : ¬ IsCriticalPoint (𝓡 (m + 1)) f x := fun hc => hKc x hc hx
  simp only [hgdef, (hχ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds, sub_self, zero_add]
  exact one_div_mul_cancel (h.2.1 x hxc).ne'

variable {c : ℝ}

/-- The clock of a regular level: the time since the orbit met it. -/
def levelClock (h : IsGradientLike f V) (hφ : IsFlowOf φ V)
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hc : ∀ p, IsCriticalPoint (𝓡 (m + 1)) f p → f p ≠ c) : FlowClock φ V where
  domain := levelReach f φ c
  time x := -levelTime f φ c x
  isFlow := hφ
  isOpen_domain := h.isOpen_levelReach hφ hf hc
  mapsTo _ hx t := (hφ.flow_mem_levelReach_iff t).2 hx
  contMDiffOn_time := (h.contMDiffOn_levelTime hφ hf hc).neg
  time_flow x hx t := by rw [h.levelTime_flow hφ hf hc hx]; ring

variable (h : IsGradientLike f V) (hφ : IsFlowOf φ V)
  (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (hc : ∀ p, IsCriticalPoint (𝓡 (m + 1)) f p → f p ≠ c)

/-- The points of the section are those of the level. -/
theorem apply_incl_levelClock (y : (h.levelClock hφ hf hc).Section) :
    f (FlowClock.incl y) = c := by
  have h1 : φ (levelTime f φ c (FlowClock.incl y)) (FlowClock.incl y) = FlowClock.incl y := by
    rw [show levelTime f φ c (FlowClock.incl y) = 0 from neg_eq_zero.1 y.2.2, hφ.map_zero]
  rw [← h1]
  exact apply_levelTime y.2.1

/-- A point of the level is in the section. -/
theorem exists_incl_levelClock_eq {x : X} (hx : f x = c) :
    ∃ y : (h.levelClock hφ hf hc).Section, FlowClock.incl y = x :=
  ⟨⟨x, hφ.mem_levelReach hx, neg_eq_zero.2 (h.levelTime_eq hφ hf hc (by rw [hφ.map_zero, hx]))⟩,
    rfl⟩

/-- The section of a compact level is compact. -/
theorem compactSpace_levelClock (hK : IsCompact (f ⁻¹' {c})) :
    CompactSpace (h.levelClock hφ hf hc).Section :=
  FlowClock.compactSpace_section hK (fun _ hx => hφ.mem_levelReach hx)
    fun _ ⟨t, ht⟩ => ⟨t, ht⟩

variable {c' : ℝ} (hunit : ∀ x, f x ∈ Icc c c' → differential (𝓡 (m + 1)) 𝓘(ℝ, ℝ) f x (V x) = 1)

include h hφ hf hunit in
omit hc in
/-- In a normalised band the height along an orbit from the bottom is the time. -/
theorem height_eq_add_of_unit {x : X} (hx : f x = c) {s : ℝ} (hs : s ∈ Icc 0 (c' - c)) :
    f (φ s x) = c + s := by
  have hd := hφ.hasDerivAt_comp (hf.mdifferentiable (by simp)) x
  have hm := h.monotone_height hφ hf x
  have hcont : Continuous fun t => f (φ t x) :=
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have key : ∀ u, 0 ≤ u → f (φ u x) ≤ c' → f (φ u x) = c + u := fun u hu hle => by
    have hconst := constant_of_derivWithin_zero (f := fun t => f (φ t x) - t)
      (a := 0) (b := u)
        (fun t _ => ((hd t).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hdd : HasDerivAt (fun t => f (φ t x) - t) _ t := (hd t).sub (hasDerivAt_id t)
        rw [hdd.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (ht.1.trans_lt ht.2) t (Ico_subset_Icc_self ht)),
          hunit _ ⟨by simpa [hφ.map_zero, hx] using hm ht.1, (hm ht.2.le).trans hle⟩, sub_self])
      u (right_mem_Icc.2 hu)
    simp only [hφ.map_zero, hx, sub_zero] at hconst
    linarith
  refine key s hs.1 (le_of_not_gt fun hgt => ?_)
  have hcc : c ≤ c' := by linarith [hs.1, hs.2]
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hs.1 hcont.continuousOn
    (show c' ∈ Icc (f (φ 0 x)) (f (φ s x)) from ⟨by rw [hφ.map_zero, hx]; exact hcc, hgt.le⟩)
  rcases hu.2.lt_or_eq with hlt | rfl
  · linarith [key u hu.1 hu'.le, show f (φ u x) = c' from hu', hs.2]
  · exact absurd (show f (φ u x) = c' from hu') hgt.ne'

include hunit in
/-- An isotopy of the bottom level of a normalised band is put into the band: the new
gradient-like field is the old one outside the band and still normalised in it, and the orbit from
a point of the level crosses the band to where the old orbit from its preimage does. -/
theorem exists_bandTwist (hcc : c < c')
    (hband : ∀ p, IsCriticalPoint (𝓡 (m + 1)) f p → f p ∉ Icc c c')
    [CompactSpace (h.levelClock hφ hf hc).Section] [Nonempty (h.levelClock hφ hf hc).Section]
    (Φ : ℝ → (h.levelClock hφ hf hc).Section ≃ₘ⟮𝓡 m, 𝓡 m⟯ (h.levelClock hφ hf hc).Section)
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞
      fun p : ℝ × (h.levelClock hφ hf hc).Section => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞
      fun p : ℝ × (h.levelClock hφ hf hc).Section => (Φ p.1).symm p.2)
    (h0 : ∀ y, Φ 0 y = y) :
    ∃ V' φ', IsGradientLike f V' ∧ IsFlowOf φ' V' ∧ (∀ x, f x ∉ Ioo c c' → V' x = V x) ∧
      (∀ x, f x ∈ Icc c c' → differential (𝓡 (m + 1)) 𝓘(ℝ, ℝ) f x (V' x) = 1) ∧
      ∀ y, φ' (c' - c) (FlowClock.incl y) = φ (c' - c) (FlowClock.incl ((Φ 1).symm y)) := by
  set C : (h.levelClock hφ hf hc).Section × ℝ → X := (h.levelClock hφ hf hc).flowOut with hCdef
  set η := c' - c with hη
  have hη0 : 0 < η := sub_pos.2 hcc
  set T := productTwist Φ hΦ hΦ' (η / 4) (3 * η / 4) with hTdef
  have hheight : ∀ p, ∀ s ∈ Icc 0 η, f (C (p, s)) = c + s := fun p s hs =>
    h.height_eq_add_of_unit hφ hf hunit (h.apply_incl_levelClock hφ hf hc p) hs
  set B := C '' (univ ×ˢ Icc (η / 4) (3 * η / 4)) with hBdef
  have hCd : IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ)) (𝓡 (m + 1)) ∞ C :=
    FlowClock.isLocalDiffeomorph_flowOut
  have hBc : IsCompact B := (isCompact_univ.prod isCompact_Icc).image hCd.contMDiff.continuous
  have hBf : ∀ x ∈ B, f x ∈ Ioo c c' := by
    rintro _ ⟨⟨p, s⟩, ⟨-, hs⟩, rfl⟩
    rw [hheight p s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨V', φ', hφ', hV's, htr, hoff, -⟩ := IsFlowOf.exists_twist (Φ := Φ) (hΦ := hΦ)
    (hΦ' := hΦ') (C := C) FlowClock.injective_flowOut
    (fun p s t => FlowClock.flow_flowOut p s t) (K := univ)
    (fun t p hp => absurd (mem_univ p) hp) hφ isCompact_univ hCd
    (show η / 4 < 3 * η / 4 by linarith)
  have hunit' : ∀ x ∈ B, differential (𝓡 (m + 1)) 𝓘(ℝ, ℝ) f x (V' x) = 1 := by
    rintro _ ⟨⟨q, s⟩, ⟨-, hs⟩, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, T (p, s) = (q, s) := by
      refine ⟨(T.symm (q, s)).1, ?_⟩
      have e := T.apply_symm_apply (q, s)
      exact e
    rw [← hp]
    have hd := hφ'.hasDerivAt_comp (hf.mdifferentiable (by simp)) (C (T (p, s))) 0
    rw [hφ'.map_zero] at hd
    refine hd.unique (((hasDerivAt_id (0 : ℝ)).const_add (c + s)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds (show -(η / 8) < (0 : ℝ) by linarith)
      (show (0 : ℝ) < η / 8 by linarith)] with t ht
    rw [htr, show T (p, t + s) = ((T (p, t + s)).1, t + s) from rfl,
      hheight _ _ ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩, id_eq]
    ring
  have hgrad : IsGradientLike f V' := by
    have e : V' = fun x => V x + (V' x - V x) := funext fun x => (add_sub_cancel _ _).symm
    rw [e]
    refine h.add (hV's.sub_section h.1) hBc (fun x hx => sub_eq_zero.2 (hoff x hx))
      (fun x hx hp => hband x hp (Ioo_subset_Icc_self (hBf x hx))) fun x hx => ?_
    rw [map_sub, hunit' x hx, hunit x (Ioo_subset_Icc_self (hBf x hx)), sub_self, abs_zero]
    exact one_pos
  refine ⟨V', φ', hgrad, hφ', fun x hx => hoff x fun hm => hx (hBf x hm), fun x hx => ?_,
    fun y => ?_⟩
  · by_cases hm : x ∈ B
    · exact hunit' x hm
    · rw [hoff x hm, hunit x hx]
  · have e := htr y 0 η
    rw [add_zero, productTwist_of_le (by linarith) h0 (z := (y, 0)) (by simp; linarith),
      productTwist_of_ge (by linarith) (z := (y, η)) (by simp; linarith)] at e
    rw [show FlowClock.incl y = C (y, 0) from (hφ.map_zero _).symm]
    exact e

end IsGradientLike

end Canon

end
