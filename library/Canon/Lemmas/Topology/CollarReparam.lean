/-
Replacing the collar of a compact region by the part of a wider collar above a graph.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Reparametrising a collar

Let `c` embed `B × [-1, 1]` in a Hausdorff space, `B` compact, with open image of `B × (-1, 1)`,
and let the compact set `X` meet the collar in the part `s ≥ 0`.  If `G` is a continuous
function on `B × [-1/2, 1/2]`, strictly increasing in the collar coordinate, negative at `-1/2`
and positive at `1/2`, then `X` is homeomorphic to the set obtained from it by replacing the
part `0 ≤ s ≤ 1/2` of the collar with the part of `-1/2 ≤ s ≤ 1/2` where `G ≥ 0`: on each
collar line the interval `[0, 1/2]` is stretched affinely onto `[γ, 1/2]`, where `γ` is the
zero of `G` on that line.

## Main results

* `nonempty_homeomorph_collar_reparam`: the statement above.
-/

open Set Filter Topology

/-- A map that is given, on the image of a compact set under a continuous map to a Hausdorff
space, by a continuous formula in the parameter is continuous on that image. -/
theorem continuousOn_image_of_comp_eq {P E F : Type*} [TopologicalSpace P] [TopologicalSpace E]
    [T2Space E] [TopologicalSpace F] {S : Set P} (hS : IsCompact S) {c : P → E}
    (hc : ContinuousOn c S) {Φ : E → F} {f : P → F} (hf : ContinuousOn f S)
    (h : ∀ p ∈ S, Φ (c p) = f p) : ContinuousOn Φ (c '' S) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let q : S → c '' S := fun p => ⟨c p, mem_image_of_mem c p.2⟩
  have hq : Continuous q := (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _
  have hqs : Function.Surjective q := by
    rintro ⟨y, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  have hQ : IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hqs
  rw [continuousOn_iff_continuous_domRestrict, hQ.continuous_iff]
  have hcomp : (c '' S).domRestrict Φ ∘ q = S.domRestrict f := funext fun p => h p p.2
  rw [hcomp]
  exact continuousOn_iff_continuous_domRestrict.1 hf

/-- The zero of a continuous function of a point and a real number, strictly increasing in the
number, negative at the lower end of an interval and positive at its upper end, is a continuous
function of the point. -/
theorem exists_continuous_zero_of_strictMonoOn {B : Type*} [TopologicalSpace B] {G : B × ℝ → ℝ}
    {l u : ℝ} (hlu : l ≤ u) (hG : ContinuousOn G (univ ×ˢ Icc l u))
    (hmono : ∀ b, StrictMonoOn (fun s => G (b, s)) (Icc l u))
    (hneg : ∀ b, G (b, l) < 0) (hpos : ∀ b, 0 < G (b, u)) :
    ∃ γ : B → ℝ, Continuous γ ∧ ∀ b, γ b ∈ Ioo l u ∧ G (b, γ b) = 0 := by
  have hline : ∀ b, ContinuousOn (fun s => G (b, s)) (Icc l u) := fun b =>
    hG.comp (by fun_prop : Continuous fun s : ℝ => (b, s)).continuousOn
      fun s hs => ⟨mem_univ _, hs⟩
  have hex : ∀ b, ∃ s ∈ Ioo l u, G (b, s) = 0 := fun b =>
    intermediate_value_Ioo hlu (hline b) ⟨hneg b, hpos b⟩
  choose γ hγ hγ0 using hex
  have hcol : ∀ s ∈ Icc l u, Continuous fun b => G (b, s) := fun s hs =>
    hG.comp_continuous (by fun_prop) fun b => ⟨mem_univ _, hs⟩
  refine ⟨γ, continuous_iff_continuousAt.2 fun b₀ => ?_, fun b => ⟨hγ b, hγ0 b⟩⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hm : max a l ∈ Icc l u :=
      ⟨le_max_right _ _, (max_lt ha (hγ b₀).1).le.trans (hγ b₀).2.le⟩
    have hlt : G (b₀, max a l) < 0 := by
      rw [← hγ0 b₀]
      exact hmono b₀ hm (Ioo_subset_Icc_self (hγ b₀)) (max_lt ha (hγ b₀).1)
    filter_upwards [(hcol _ hm).continuousAt.eventually_lt continuousAt_const hlt] with b hb
    have h1 : (fun s => G (b, s)) (max a l) < (fun s => G (b, s)) (γ b) := by
      show G (b, max a l) < G (b, γ b)
      rw [hγ0 b]
      exact hb
    exact (le_max_left _ _).trans_lt
      (((hmono b).lt_iff_lt hm (Ioo_subset_Icc_self (hγ b))).1 h1)
  · have hm : min a u ∈ Icc l u :=
      ⟨(hγ b₀).1.le.trans (lt_min ha (hγ b₀).2).le, min_le_right _ _⟩
    have hlt : 0 < G (b₀, min a u) := by
      rw [← hγ0 b₀]
      exact hmono b₀ (Ioo_subset_Icc_self (hγ b₀)) hm (lt_min ha (hγ b₀).2)
    filter_upwards [continuousAt_const.eventually_lt (hcol _ hm).continuousAt hlt] with b hb
    have h1 : (fun s => G (b, s)) (γ b) < (fun s => G (b, s)) (min a u) := by
      show G (b, γ b) < G (b, min a u)
      rw [hγ0 b]
      exact hb
    exact (((hmono b).lt_iff_lt (Ioo_subset_Icc_self (hγ b)) hm).1 h1).trans_le
      (min_le_left _ _)

/-- Reparametrising a collar.  Let `c` embed `B × [-1, 1]` with open image of `B × (-1, 1)`, let
the compact set `X` meet the collar in the part `s ≥ 0`, and let `G` be continuous on
`B × [-1/2, 1/2]`, strictly increasing in the collar coordinate, negative at `-1/2` and positive
at `1/2`.  Then `X` is homeomorphic to the set obtained by replacing the part `0 ≤ s ≤ 1/2` of
the collar by the part of `-1/2 ≤ s ≤ 1/2` where `G ≥ 0`. -/
theorem nonempty_homeomorph_collar_reparam {E B : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace B] [CompactSpace B] {X : Set E} (hX : IsCompact X) {c : B × ℝ → E}
    (hc : ContinuousOn c (Set.univ ×ˢ Set.Icc (-1) 1))
    (hinj : Set.InjOn c (Set.univ ×ˢ Set.Icc (-1) 1))
    (hU : IsOpen (c '' (Set.univ ×ˢ Set.Ioo (-1) 1)))
    (hcX : ∀ b, ∀ s ∈ Set.Icc (-1 : ℝ) 1, c (b, s) ∈ X ↔ 0 ≤ s)
    {G : B × ℝ → ℝ} (hG : ContinuousOn G (Set.univ ×ˢ Set.Icc (-1 / 2) (1 / 2)))
    (hmono : ∀ b, StrictMonoOn (fun s => G (b, s)) (Set.Icc (-1 / 2) (1 / 2)))
    (hneg : ∀ b, G (b, -1 / 2) < 0) (hpos : ∀ b, 0 < G (b, 1 / 2)) :
    Nonempty (↥X ≃ₜ ↥((X \ c '' (Set.univ ×ˢ Set.Ico 0 (1 / 2))) ∪
      c '' {p : B × ℝ | p.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ 0 ≤ G p})) := by
  classical
  obtain ⟨γ, hγc, hγ⟩ :=
    exists_continuous_zero_of_strictMonoOn (by norm_num) hG hmono hneg hpos
  -- the sign of `G` on a collar line
  have hsign : ∀ b, ∀ s ∈ Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ G (b, s) ↔ γ b ≤ s := by
    intro b s hs
    have h2 : G (b, γ b) ≤ G (b, s) ↔ γ b ≤ s :=
      (hmono b).le_iff_le (Ioo_subset_Icc_self (hγ b).1) hs
    rw [← h2, (hγ b).2]
  have hcomp : ∀ l u : ℝ, IsCompact ((univ : Set B) ×ˢ Icc l u) := fun l u =>
    isCompact_univ.prod isCompact_Icc
  have hsub : ∀ {l u : ℝ}, -1 ≤ l → u ≤ 1 →
      (univ : Set B) ×ˢ Icc l u ⊆ univ ×ˢ Icc (-1) 1 := fun hl hu =>
    Set.prod_mono Subset.rfl (Icc_subset_Icc hl hu)
  -- the stretch of the collar lines
  let ψ : B × ℝ → B × ℝ := fun p => (p.1, γ p.1 + 2 * p.2 * (1 / 2 - γ p.1))
  have hψc : Continuous ψ := by fun_prop
  have hψ : ∀ p ∈ (univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2),
      γ p.1 ≤ (ψ p).2 ∧ (ψ p).2 ≤ 1 / 2 := by
    rintro ⟨b, s⟩ ⟨-, hs0, hs1⟩
    have hg := (hγ b).1
    constructor
    · show γ b ≤ γ b + 2 * s * (1 / 2 - γ b)
      nlinarith [mul_nonneg hs0 (sub_nonneg.2 hg.2.le)]
    · show γ b + 2 * s * (1 / 2 - γ b) ≤ 1 / 2
      nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hg.2.le)]
  have hψK : ∀ p ∈ (univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2),
      ψ p ∈ (univ : Set B) ×ˢ Icc (-1 : ℝ) 1 := by
    intro p hp
    obtain ⟨h1, h2⟩ := hψ p hp
    have hg := (hγ p.1).1
    exact ⟨mem_univ _, by linarith [hg.1], by linarith⟩
  -- the map
  let Φ : E → E := fun y =>
    if h : ∃ p ∈ (univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2), c p = y then c (ψ h.choose) else y
  have hΦc : ∀ p ∈ (univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2), Φ (c p) = c (ψ p) := by
    intro p hp
    have h : ∃ p' ∈ (univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2), c p' = c p := ⟨p, hp, rfl⟩
    have h1 : h.choose = p :=
      hinj (hsub (by norm_num) (by norm_num) h.choose_spec.1)
        (hsub (by norm_num) (by norm_num) hp) h.choose_spec.2
    show (if h : ∃ p' ∈ (univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2), c p' = c p then
      c (ψ h.choose) else c p) = c (ψ p)
    rw [dif_pos h, h1]
  have hΦn : ∀ y, y ∉ c '' ((univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2)) → Φ y = y :=
    fun y hy => dif_neg hy
  have hΦhalf : ∀ b, Φ (c (b, 1 / 2)) = c (b, 1 / 2) := by
    intro b
    rw [hΦc (b, 1 / 2) ⟨mem_univ _, by norm_num, le_rfl⟩]
    show c (b, γ b + 2 * (1 / 2) * (1 / 2 - γ b)) = c (b, 1 / 2)
    rw [show γ b + 2 * (1 / 2) * (1 / 2 - γ b) = 1 / 2 by ring]
  -- continuity
  have hcC : ContinuousOn Φ (c '' ((univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2))) :=
    continuousOn_image_of_comp_eq (hcomp _ _) (hc.mono (hsub (by norm_num) (by norm_num)))
      (hc.comp hψc.continuousOn hψK) hΦc
  have hA1 : IsClosed (X \ c '' ((univ : Set B) ×ˢ Ioo (-1 : ℝ) 1)) := hX.isClosed.sdiff hU
  have hA2 : IsClosed (c '' ((univ : Set B) ×ˢ Icc (1 / 2 : ℝ) 1)) :=
    ((hcomp _ _).image_of_continuousOn (hc.mono (hsub (by norm_num) le_rfl))).isClosed
  have hCcl : IsClosed (c '' ((univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2))) :=
    ((hcomp _ _).image_of_continuousOn
      (hc.mono (hsub (by norm_num) (by norm_num)))).isClosed
  have hid1 : ContinuousOn Φ (X \ c '' ((univ : Set B) ×ˢ Ioo (-1 : ℝ) 1)) := by
    refine continuousOn_id.congr fun y hy => hΦn y fun hyC => hy.2 ?_
    exact Set.image_mono (Set.prod_mono Subset.rfl
      (Icc_subset_Ioo (by norm_num) (by norm_num))) hyC
  have hid2 : ContinuousOn Φ (c '' ((univ : Set B) ×ˢ Icc (1 / 2 : ℝ) 1)) := by
    refine continuousOn_id.congr ?_
    rintro y ⟨⟨b, s⟩, ⟨-, hs⟩, rfl⟩
    by_cases hyC : c (b, s) ∈ c '' ((univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2))
    · obtain ⟨⟨b', s'⟩, ⟨-, hs'⟩, he⟩ := hyC
      have hpp : ((b', s') : B × ℝ) = (b, s) :=
        hinj ⟨mem_univ _, by linarith [hs'.1], by linarith [hs'.2]⟩
          ⟨mem_univ _, by linarith [hs.1], hs.2⟩ he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpp
      have hs2 : s' = 1 / 2 := le_antisymm hs'.2 hs.1
      rw [hs2]
      exact hΦhalf b'
    · exact hΦn _ hyC
  have hcont : ContinuousOn Φ X := by
    refine ((hid1.union_of_isClosed hid2 hA1 hA2).union_of_isClosed hcC (hA1.union hA2)
      hCcl).mono ?_
    intro y hy
    by_cases h1 : y ∈ c '' ((univ : Set B) ×ˢ Ioo (-1 : ℝ) 1)
    · obtain ⟨⟨b, s⟩, ⟨-, hs⟩, rfl⟩ := h1
      have hs0 : 0 ≤ s := (hcX b s ⟨hs.1.le, hs.2.le⟩).1 hy
      rcases le_total s (1 / 2) with h2 | h2
      · exact Or.inr ⟨(b, s), ⟨mem_univ _, hs0, h2⟩, rfl⟩
      · exact Or.inl (Or.inr ⟨(b, s), ⟨mem_univ _, h2, hs.2.le⟩, rfl⟩)
    · exact Or.inl (Or.inl ⟨hy, h1⟩)
  -- the image
  have hmaps : MapsTo Φ X ((X \ c '' (univ ×ˢ Ico 0 (1 / 2))) ∪
      c '' {p : B × ℝ | p.2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ 0 ≤ G p}) := by
    intro y hy
    by_cases hyC : y ∈ c '' ((univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2))
    · obtain ⟨p, hp, rfl⟩ := hyC
      rw [hΦc p hp]
      obtain ⟨h1, h2⟩ := hψ p hp
      have hg := (hγ p.1).1
      have hmem : (ψ p).2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hg.1], h2⟩
      exact Or.inr ⟨ψ p, ⟨hmem, (hsign p.1 _ hmem).2 h1⟩, rfl⟩
    · rw [hΦn y hyC]
      exact Or.inl ⟨hy, fun h =>
        hyC (Set.image_mono (Set.prod_mono Subset.rfl Ico_subset_Icc_self) h)⟩
  have hinjΦ : InjOn Φ X := by
    have key : ∀ p ∈ (univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2), ∀ y ∈ X,
        y ∉ c '' ((univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2)) → c (ψ p) ≠ y := by
      intro p hp y hy hyC he
      obtain ⟨h1, h2⟩ := hψ p hp
      have hg := (hγ p.1).1
      have h0 : 0 ≤ (ψ p).2 :=
        (hcX p.1 (ψ p).2 ⟨by linarith [hg.1], by linarith⟩).1 (by rw [← he] at hy; exact hy)
      exact hyC ⟨ψ p, ⟨mem_univ _, h0, h2⟩, he⟩
    intro y₁ hy₁ y₂ hy₂ he
    by_cases h1 : y₁ ∈ c '' ((univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2))
    · by_cases h2 : y₂ ∈ c '' ((univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2))
      · obtain ⟨⟨b₁, s₁⟩, hp₁, rfl⟩ := h1
        obtain ⟨⟨b₂, s₂⟩, hp₂, rfl⟩ := h2
        rw [hΦc _ hp₁, hΦc _ hp₂] at he
        obtain ⟨hb, hs⟩ := Prod.mk.inj (hinj (hψK _ hp₁) (hψK _ hp₂) he)
        have hb' : b₁ = b₂ := hb
        subst hb'
        have hs' : γ b₁ + 2 * s₁ * (1 / 2 - γ b₁) = γ b₁ + 2 * s₂ * (1 / 2 - γ b₁) := hs
        have hg := (hγ b₁).1
        have h3 : (1 - 2 * γ b₁) * (s₁ - s₂) = 0 := by linarith
        have h4 : 1 - 2 * γ b₁ ≠ 0 := by linarith [hg.2]
        have h5 : s₁ = s₂ := by linarith [(mul_eq_zero.1 h3).resolve_left h4]
        rw [h5]
      · obtain ⟨p, hp, rfl⟩ := h1
        rw [hΦc p hp, hΦn y₂ h2] at he
        exact absurd he (key p hp y₂ hy₂ h2)
    · by_cases h2 : y₂ ∈ c '' ((univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2))
      · obtain ⟨p, hp, rfl⟩ := h2
        rw [hΦn y₁ h1, hΦc p hp] at he
        exact absurd he.symm (key p hp y₁ hy₁ h1)
      · rwa [hΦn y₁ h1, hΦn y₂ h2] at he
  have hsurj : SurjOn Φ X ((X \ c '' (univ ×ˢ Ico 0 (1 / 2))) ∪
      c '' {p : B × ℝ | p.2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ 0 ≤ G p}) := by
    rintro z (⟨hzX, hz⟩ | ⟨⟨b, s'⟩, ⟨hs', hG0⟩, rfl⟩)
    · by_cases hzC : z ∈ c '' ((univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2))
      · obtain ⟨⟨b, s⟩, ⟨-, hs⟩, rfl⟩ := hzC
        have hs2 : s = 1 / 2 := by
          by_contra hne
          exact hz ⟨(b, s), ⟨mem_univ _, hs.1, lt_of_le_of_ne hs.2 hne⟩, rfl⟩
        rw [hs2] at hzX ⊢
        exact ⟨_, hzX, hΦhalf b⟩
      · exact ⟨z, hzX, hΦn z hzC⟩
    · have hg := (hγ b).1
      have hle : γ b ≤ s' := (hsign b s' hs').1 hG0
      have hden : 0 < 1 - 2 * γ b := by linarith [hg.2]
      have hs0 : 0 ≤ (s' - γ b) / (1 - 2 * γ b) := div_nonneg (sub_nonneg.2 hle) hden.le
      have hs1 : (s' - γ b) / (1 - 2 * γ b) ≤ 1 / 2 := by
        rw [div_le_iff₀ hden]
        linarith [hs'.2]
      refine ⟨c (b, (s' - γ b) / (1 - 2 * γ b)),
        (hcX b _ ⟨by linarith, by linarith⟩).2 hs0, ?_⟩
      rw [hΦc _ ⟨mem_univ _, hs0, hs1⟩]
      show c (b, γ b + 2 * ((s' - γ b) / (1 - 2 * γ b)) * (1 / 2 - γ b)) = c (b, s')
      have hval : γ b + 2 * ((s' - γ b) / (1 - 2 * γ b)) * (1 / 2 - γ b) = s' := by
        have h2 : 2 * ((s' - γ b) / (1 - 2 * γ b)) * (1 / 2 - γ b) =
            (s' - γ b) / (1 - 2 * γ b) * (1 - 2 * γ b) := by ring
        rw [h2, div_mul_cancel₀ _ hden.ne']
        ring
      rw [hval]
  -- a continuous bijection of a compact space onto a Hausdorff space
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX
  have hec : Continuous ((BijOn.mk hmaps hinjΦ hsurj).equiv Φ) :=
    (continuousOn_iff_continuous_domRestrict.1 hcont).subtype_mk _
  exact ⟨hec.homeoOfEquivCompactToT2⟩
