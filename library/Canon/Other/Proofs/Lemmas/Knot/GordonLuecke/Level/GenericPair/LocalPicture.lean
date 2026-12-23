import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Tangency

/-!
# The pairs near a pair of heights

Near a pair over which a surgery pair is generic either one quadrant about it is free of
tangencies and joins a horizontal to a vertical half axis, or two nondegenerate tangencies lie
over the pair with graphs of opposite slopes, which cut a square about it into four preconnected
regions of regular pairs, one on each half axis.

## Main definitions

* `Canon.crossingRegion`
* `Canon.GordonLuecke.SurgeryPair.IsCrossing`

## Main results

* `Canon.isPreconnected_crossingRegion`
* `Canon.GordonLuecke.SurgeryPair.exists_free_quadrant_or_isCrossing`
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

attribute [local instance] finrank_real_complex_fact'

namespace Canon

/-- The part of a square about `p` above the graph of `ψ` if `a`, below it otherwise, and
likewise for `χ` and `b`. -/
def crossingRegion (p : ℝ × ℝ) (ψ χ : ℝ → ℝ) (δ : ℝ) (a b : Bool) : Set (ℝ × ℝ) :=
  {r ∈ closedBall p δ | (bif a then ψ r.1 < r.2 else r.2 < ψ r.1) ∧
    bif b then χ r.1 < r.2 else r.2 < χ r.1}

/-- A set whose points are joined to a preconnected part of it by segments is preconnected. -/
theorem isPreconnected_of_segment {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {R A : Set E} (hA : IsPreconnected A)
    (hAR : A ⊆ R) (h : ∀ r ∈ R, ∃ a ∈ A, segment ℝ r a ⊆ R) : IsPreconnected R := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩
  · exact isPreconnected_empty
  obtain ⟨a₀, ha₀, -⟩ := h r₀ hr₀
  refine isPreconnected_of_forall a₀ fun r hr => ?_
  obtain ⟨a, ha, hseg⟩ := h r hr
  exact ⟨segment ℝ r a ∪ A, union_subset hseg hAR, .inr ha₀, .inl (left_mem_segment ℝ r a),
    (convex_segment r a).isPreconnected.union a (right_mem_segment ℝ r a) ha hA⟩

variable {p : ℝ × ℝ} {ψ χ : ℝ → ℝ} {δ : ℝ}

/-- The signs at the half axes: the region above both graphs holds the upper one, the one below
both the lower, the one between them above `χ` the right one, the other the left one. -/
theorem mem_crossingRegion_axes (hψ : StrictMonoOn ψ (closedBall p.1 δ))
    (hχ : StrictAntiOn χ (closedBall p.1 δ)) (hψ0 : ψ p.1 = p.2) (hχ0 : χ p.1 = p.2) {t : ℝ}
    (ht : t ∈ Ioc 0 δ) :
    (p.1, p.2 + t) ∈ crossingRegion p ψ χ δ true true ∧
      (p.1, p.2 - t) ∈ crossingRegion p ψ χ δ false false ∧
      (p.1 + t, p.2) ∈ crossingRegion p ψ χ δ false true ∧
      (p.1 - t, p.2) ∈ crossingRegion p ψ χ δ true false := by
  have h0 : p.1 ∈ closedBall p.1 δ := mem_closedBall_self (ht.1.le.trans ht.2)
  have hr : p.1 + t ∈ closedBall p.1 δ := by simp [abs_of_pos ht.1, ht.2]
  have hl : p.1 - t ∈ closedBall p.1 δ := by simp [abs_of_pos ht.1, ht.2]
  have hψr := hψ h0 hr (lt_add_of_pos_right _ ht.1)
  have hψl := hψ hl h0 (sub_lt_self _ ht.1)
  have hχr := hχ h0 hr (lt_add_of_pos_right _ ht.1)
  have hχl := hχ hl h0 (sub_lt_self _ ht.1)
  simp only [hψ0, hχ0] at hψr hψl hχr hχl
  simp [crossingRegion, Prod.dist_eq, abs_of_pos ht.1, ht.2, hψ0, hχ0, ht.1,
    (ht.1.le.trans ht.2), hψr, hψl, hχr, hχl]

/-- Each of the four regions of a crossing is preconnected. -/
theorem isPreconnected_crossingRegion (hψ : StrictMonoOn ψ (closedBall p.1 δ))
    (hχ : StrictAntiOn χ (closedBall p.1 δ)) (hψ0 : ψ p.1 = p.2) (hχ0 : χ p.1 = p.2) (a b : Bool) :
    IsPreconnected (crossingRegion p ψ χ δ a b) := by
  have hax := fun t (ht : t ∈ Ioc 0 δ) => mem_crossingRegion_axes hψ hχ hψ0 hχ0 ht
  have hsegh : ∀ u u' v : ℝ, segment ℝ (u, v) (u', v) ⊆ uIcc u u' ×ˢ {v} := fun u u' v => by
    refine (Prod.segment_subset (𝕜 := ℝ) _ _).trans (prod_mono (segment_eq_uIcc u u').subset ?_)
    simp
  have hsegv : ∀ u v v' : ℝ, segment ℝ (u, v) (u, v') ⊆ {u} ×ˢ uIcc v v' := fun u v v' => by
    refine (Prod.segment_subset (𝕜 := ℝ) _ _).trans (prod_mono ?_ (segment_eq_uIcc v v').subset)
    simp
  have hball : ∀ r : ℝ × ℝ, r ∈ closedBall p δ ↔ |r.1 - p.1| ≤ δ ∧ |r.2 - p.2| ≤ δ := fun r => by
    simp [Prod.dist_eq, Real.dist_eq]
  have hI : ∀ u : ℝ, |u - p.1| ≤ δ → u ∈ closedBall p.1 δ := fun u hu => by
    simpa [Real.dist_eq] using hu
  cases a <;> cases b
  -- below both
  · refine isPreconnected_of_segment (A := (fun t => (p.1, p.2 - t)) '' Ioc 0 δ)
      (isPreconnected_Ioc.image _ (by fun_prop)) (image_subset_iff.2 fun t ht => (hax t ht).2.1)
      fun r ⟨hr, h1, h2⟩ => ?_
    simp only [cond_false] at h1 h2
    obtain ⟨hu, hv⟩ := (hball r).1 hr
    have h0 : p.1 ∈ closedBall p.1 δ := hI _ (by simpa using (abs_nonneg _).trans hu)
    have hlt : r.2 < p.2 := by
      rcases le_total r.1 p.1 with h | h
      · exact h1.trans_le (hψ0 ▸ hψ.monotoneOn (hI _ hu) h0 h)
      · exact h2.trans_le (hχ0 ▸ hχ.antitoneOn h0 (hI _ hu) h)
    refine ⟨(p.1, r.2), ⟨p.2 - r.2, ⟨by linarith, by linarith [(abs_le.1 hv).1]⟩, by simp⟩,
      fun q hq => ?_⟩
    obtain ⟨hq1, hq2 : q.2 = r.2⟩ := hsegh _ _ _ hq
    have hqu : |q.1 - p.1| ≤ δ := (abs_sub_left_of_mem_uIcc
      (uIcc_comm r.1 p.1 ▸ hq1)).trans hu
    refine ⟨(hball q).2 ⟨hqu, hq2 ▸ hv⟩, ?_, ?_⟩ <;> simp only [cond_false, hq2]
    · rcases le_total r.1 p.1 with h | h
      · rw [uIcc_of_le h] at hq1
        exact h1.trans_le (hψ.monotoneOn (hI _ hu) (hI _ hqu) hq1.1)
      · rw [uIcc_of_ge h] at hq1
        exact hlt.trans_le (hψ0 ▸ hψ.monotoneOn h0 (hI _ hqu) hq1.1)
    · rcases le_total r.1 p.1 with h | h
      · rw [uIcc_of_le h] at hq1
        exact hlt.trans_le (hχ0 ▸ hχ.antitoneOn (hI _ hqu) h0 hq1.2)
      · rw [uIcc_of_ge h] at hq1
        exact h2.trans_le (hχ.antitoneOn (hI _ hqu) (hI _ hu) hq1.2)
  -- right
  · refine isPreconnected_of_segment (A := (fun t => (p.1 + t, p.2)) '' Ioc 0 δ)
      (isPreconnected_Ioc.image _ (by fun_prop)) (image_subset_iff.2 fun t ht => (hax t ht).2.2.1)
      fun r ⟨hr, h1, h2⟩ => ?_
    simp only [cond_false, cond_true] at h1 h2
    obtain ⟨hu, hv⟩ := (hball r).1 hr
    have h0 : p.1 ∈ closedBall p.1 δ := hI _ (by simpa using (abs_nonneg _).trans hu)
    have hlt : p.1 < r.1 := by
      by_contra! h
      linarith [hψ0 ▸ hψ.monotoneOn (hI _ hu) h0 h, hχ0 ▸ hχ.antitoneOn (hI _ hu) h0 h]
    have hm := hψ0 ▸ hψ h0 (hI _ hu) hlt
    have hn := hχ0 ▸ hχ h0 (hI _ hu) hlt
    refine ⟨(r.1, p.2), ⟨r.1 - p.1, ⟨by linarith, by linarith [(abs_le.1 hu).2]⟩, by simp⟩,
      fun q hq => ?_⟩
    obtain ⟨hq1 : q.1 = r.1, hq2⟩ := hsegv _ _ _ hq
    have hqv : |q.2 - p.2| ≤ δ := (abs_sub_left_of_mem_uIcc
      (uIcc_comm r.2 p.2 ▸ hq2)).trans hv
    refine ⟨(hball q).2 ⟨hq1 ▸ hu, hqv⟩, ?_, ?_⟩ <;> simp only [cond_false, cond_true, hq1] <;>
      rcases le_total r.2 p.2 with h | h <;>
      first
        | (rw [uIcc_of_le h] at hq2; linarith [hq2.1, hq2.2])
        | (rw [uIcc_of_ge h] at hq2; linarith [hq2.1, hq2.2])
  -- left
  · refine isPreconnected_of_segment (A := (fun t => (p.1 - t, p.2)) '' Ioc 0 δ)
      (isPreconnected_Ioc.image _ (by fun_prop)) (image_subset_iff.2 fun t ht => (hax t ht).2.2.2)
      fun r ⟨hr, h1, h2⟩ => ?_
    simp only [cond_false, cond_true] at h1 h2
    obtain ⟨hu, hv⟩ := (hball r).1 hr
    have h0 : p.1 ∈ closedBall p.1 δ := hI _ (by simpa using (abs_nonneg _).trans hu)
    have hlt : r.1 < p.1 := by
      by_contra! h
      linarith [hψ0 ▸ hψ.monotoneOn h0 (hI _ hu) h, hχ0 ▸ hχ.antitoneOn h0 (hI _ hu) h]
    have hm := hψ0 ▸ hψ (hI _ hu) h0 hlt
    have hn := hχ0 ▸ hχ (hI _ hu) h0 hlt
    refine ⟨(r.1, p.2), ⟨p.1 - r.1, ⟨by linarith, by linarith [(abs_le.1 hu).1]⟩, by simp⟩,
      fun q hq => ?_⟩
    obtain ⟨hq1 : q.1 = r.1, hq2⟩ := hsegv _ _ _ hq
    have hqv : |q.2 - p.2| ≤ δ := (abs_sub_left_of_mem_uIcc
      (uIcc_comm r.2 p.2 ▸ hq2)).trans hv
    refine ⟨(hball q).2 ⟨hq1 ▸ hu, hqv⟩, ?_, ?_⟩ <;> simp only [cond_false, cond_true, hq1] <;>
      rcases le_total r.2 p.2 with h | h <;>
      first
        | (rw [uIcc_of_le h] at hq2; linarith [hq2.1, hq2.2])
        | (rw [uIcc_of_ge h] at hq2; linarith [hq2.1, hq2.2])
  -- above both
  · refine isPreconnected_of_segment (A := (fun t => (p.1, p.2 + t)) '' Ioc 0 δ)
      (isPreconnected_Ioc.image _ (by fun_prop)) (image_subset_iff.2 fun t ht => (hax t ht).1)
      fun r ⟨hr, h1, h2⟩ => ?_
    simp only [cond_true] at h1 h2
    obtain ⟨hu, hv⟩ := (hball r).1 hr
    have h0 : p.1 ∈ closedBall p.1 δ := hI _ (by simpa using (abs_nonneg _).trans hu)
    have hlt : p.2 < r.2 := by
      rcases le_total r.1 p.1 with h | h
      · exact (hχ0 ▸ hχ.antitoneOn (hI _ hu) h0 h).trans_lt h2
      · exact (hψ0 ▸ hψ.monotoneOn h0 (hI _ hu) h).trans_lt h1
    refine ⟨(p.1, r.2), ⟨r.2 - p.2, ⟨by linarith, by linarith [(abs_le.1 hv).2]⟩, by simp⟩,
      fun q hq => ?_⟩
    obtain ⟨hq1, hq2 : q.2 = r.2⟩ := hsegh _ _ _ hq
    have hqu : |q.1 - p.1| ≤ δ := (abs_sub_left_of_mem_uIcc
      (uIcc_comm r.1 p.1 ▸ hq1)).trans hu
    refine ⟨(hball q).2 ⟨hqu, hq2 ▸ hv⟩, ?_, ?_⟩ <;> simp only [cond_true, hq2]
    · rcases le_total r.1 p.1 with h | h
      · rw [uIcc_of_le h] at hq1
        exact (hψ0 ▸ hψ.monotoneOn (hI _ hqu) h0 hq1.2).trans_lt hlt
      · rw [uIcc_of_ge h] at hq1
        exact (hψ.monotoneOn (hI _ hqu) (hI _ hu) hq1.2).trans_lt h1
    · rcases le_total r.1 p.1 with h | h
      · rw [uIcc_of_le h] at hq1
        exact (hχ.antitoneOn (hI _ hu) (hI _ hqu) hq1.1).trans_lt h2
      · rw [uIcc_of_ge h] at hq1
        exact (hχ0 ▸ hχ.antitoneOn h0 (hI _ hqu) hq1.1).trans_lt hlt

namespace GordonLuecke.SurgeryPair

open ThinPosition BirthJet

variable (S : SurgeryPair)

/-- The tangencies over `p` are two nondegenerate ones, `x` with pairs on the rising graph of `ψ`
and `y` with pairs on the falling graph of `χ`; the other pairs of the square are regular. -/
structure IsCrossing (p : ℝ × ℝ) (x y : SphereThree) (ψ χ : ℝ → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  ne : x ≠ y
  mem_x : x ∈ S.tangencies
  mem_y : y ∈ S.tangencies
  heights_x : S.heights x = p
  heights_y : S.heights y = p
  eq_or_eq : ∀ z ∈ S.tangencies, S.heights z = p → z = x ∨ z = y
  nondegenerate : ∀ z ∈ ({x, y} : Set SphereThree), ∃ b q, levelPoint b q = z ∧
    spaceD (S.levelFamily b) q = 0 ∧ ∀ v, ¬IsDegenerateJet (S.levelFamily b) q v
  rising : StrictMonoOn ψ (closedBall p.1 δ)
  falling : StrictAntiOn χ (closedBall p.1 δ)
  rising_self : ψ p.1 = p.2
  falling_self : χ p.1 = p.2
  eventually_x : ∀ᶠ z in 𝓝 x, z ∈ S.tangencies → (S.heights z).2 = ψ (S.heights z).1
  eventually_y : ∀ᶠ z in 𝓝 y, z ∈ S.tangencies → (S.heights z).2 = χ (S.heights z).1
  mem_graph : ∀ z ∈ S.tangencies, S.heights z ∈ closedBall p δ →
    (S.heights z).2 = ψ (S.heights z).1 ∨ (S.heights z).2 = χ (S.heights z).1

variable {S}

/-- The pairs in the four regions of a crossing are regular. -/
theorem IsCrossing.isRegularPair {x y : SphereThree} (h : S.IsCrossing p x y ψ χ δ) {a b : Bool}
    {r : ℝ × ℝ} (hr : r ∈ crossingRegion p ψ χ δ a b) : S.IsRegularPair r := by
  rw [isRegularPair_iff]
  rintro ⟨z, hz, rfl⟩
  obtain ⟨hball, h1, h2⟩ := hr
  rcases h.mem_graph z hz hball with e | e
  · cases a <;> simp [e] at h1
  · cases b <;> simp [e] at h2

/-- Each of the four regions of a crossing is preconnected. -/
theorem IsCrossing.isPreconnected {x y : SphereThree} (h : S.IsCrossing p x y ψ χ δ) (a b : Bool) :
    IsPreconnected (crossingRegion p ψ χ δ a b) :=
  isPreconnected_crossingRegion h.rising h.falling h.rising_self h.falling_self a b

/-- Near a pair over which the surgery pair is generic, either a preconnected set of regular pairs
meets a horizontal and a vertical half axis, or two nondegenerate tangencies cross. -/
theorem exists_free_quadrant_or_isCrossing {W : Set (ℝ × ℝ)} (hW : S.IsGenericOver W)
    (hWp : W ∈ 𝓝 p) (hd : p.2 ^ 2 ≠ 1) :
    (∃ R : Set (ℝ × ℝ), IsPreconnected R ∧ R ⊆ W ∧ (∀ r ∈ R, S.IsRegularPair r) ∧
      (∃ r ∈ R, r.2 = p.2 ∧ r.1 ≠ p.1) ∧ ∃ r ∈ R, r.1 = p.1 ∧ r.2 ≠ p.2) ∨
    ∃ x y ψ χ δ, S.IsCrossing p x y ψ χ δ ∧ closedBall p δ ⊆ W := by
  obtain ⟨δ₀, hδ₀, hδW⟩ := nhds_basis_closedBall.mem_iff.1 hWp
  have hC : IsCompact (S.tangencies ∩ S.heights ⁻¹' closedBall p δ₀) :=
    (hW.mono hδW isClosed_closedBall).isCompact
  have hΦ : ContinuousOn S.heights S.tangencies :=
    S.contMDiffOn_heights.continuousOn.mono fun z hz => hz.1
  have hfree : ∀ (k : Bool × Bool) (Q : SphereThree → Set (Bool × Bool)),
      (∀ z ∈ S.tangencies, S.heights z = p → ∀ᶠ w in 𝓝[S.tangencies] z,
        S.heights w = p ∨ ∃ k ∈ Q z, S.heights w ∈ openQuadrantAt p k) →
      (∀ z ∈ S.tangencies, S.heights z = p → k ∉ Q z) →
      ∃ R : Set (ℝ × ℝ), IsPreconnected R ∧ R ⊆ W ∧ (∀ r ∈ R, S.IsRegularPair r) ∧
        (∃ r ∈ R, r.2 = p.2 ∧ r.1 ≠ p.1) ∧ ∃ r ∈ R, r.1 = p.1 ∧ r.2 ≠ p.2 := by
    intro k Q hgerm hk
    obtain ⟨R, hR, hRball, hdisj, hh, hv⟩ := exists_free_quadrant hδ₀ hC hΦ hgerm hk
    exact ⟨R, hR, hRball.trans hδW,
      fun r hr => isRegularPair_iff.2 (disjoint_left.1 hdisj hr), hh, hv⟩
  have hpW : p ∈ W := mem_of_mem_nhds hWp
  have hd' : ∀ {b : Bool} {q : ℝ × ℂ}, S.heights (levelPoint b q) = p →
      (S.map (levelPoint b q)).1 3 ^ 2 ≠ 1 := fun hp => by
    rwa [show (S.map (levelPoint _ _)).1 3 = p.2 from congrArg Prod.snd hp]
  by_cases hbirth : ∃ b q, levelPoint b q ∈ S.tangencies ∧ S.heights (levelPoint b q) = p ∧
      IsBirthJet (S.levelFamily b) q ∧
      ∀ z ∈ S.tangencies, S.heights z = p → z = levelPoint b q
  · obtain ⟨b, q, ht, hp, hb, honly⟩ := hbirth
    obtain ⟨s, k, hk, hev⟩ := exists_quadrant_of_isBirthJet ht.1 (hd' hp) hb
    refine .inl (hfree (!k.1, k.2) (fun _ => {k}) (fun z hz hzp => ?_) fun z _ _ e => by
      simp [Prod.ext_iff] at e)
    obtain rfl := honly z hz hzp
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with w hw hwt
    exact (hw hwt).imp (·.trans hp) fun h => ⟨k, rfl, hp ▸ h⟩
  have hnd : ∀ z ∈ S.tangencies, S.heights z = p → ∃ b q, levelPoint b q = z ∧
      spaceD (S.levelFamily b) q = 0 ∧ ∀ v, ¬IsDegenerateJet (S.levelFamily b) q v :=
    fun z hz hzp => by
      obtain ⟨b, q, rfl, hbad, honly⟩ := hW.exists_chart z hz (hzp ▸ hpW)
      exact ⟨b, q, rfl, (levelPoint_mem_tangencies_iff hz.1).1 hz, fun v hv =>
        hbirth ⟨b, q, hz, hzp, ⟨⟨v, hv⟩, hbad⟩, fun y hy hyp =>
          honly v hv y hy (hyp.trans hzp.symm)⟩⟩
  have hgraph : ∀ z ∈ S.tangencies, S.heights z = p → ∃ s : Bool, ∃ ψ : ℝ → ℝ, ∃ δ > 0,
      ψ p.1 = p.2 ∧ ContinuousOn ψ (closedBall p.1 δ) ∧
      (bif s then StrictMonoOn ψ (closedBall p.1 δ) else StrictAntiOn ψ (closedBall p.1 δ)) ∧
      ∀ᶠ w in 𝓝 z, w ∈ S.tangencies → (S.heights w).2 = ψ (S.heights w).1 := fun z hz hzp => by
    obtain ⟨b, q, rfl, h0, hq⟩ := hnd z hz hzp
    have := exists_graph_of_nondegenerate hz.1 (hd' hzp) h0 hq
    rwa [hzp] at this
  choose s ψ δ hδ hψ0 _ hψm hψev using hgraph
  by_cases hboth : (∃ z hz hzp, s z hz hzp = true) ∧ ∃ z hz hzp, s z hz hzp = false
  swap
  · obtain ⟨s₀, hs₀⟩ : ∃ s₀, ∀ z hz hzp, s z hz hzp = s₀ := by
      rcases not_and_or.1 hboth with h | h
      · exact ⟨false, fun z hz hzp => Bool.eq_false_iff.2 fun e => h ⟨z, hz, hzp, e⟩⟩
      · exact ⟨true, fun z hz hzp => Bool.not_eq_false _ ▸ fun e => h ⟨z, hz, hzp, e⟩⟩
    refine .inl (hfree (true, !s₀) (fun _ => slopeQuadrants s₀) (fun z hz hzp => ?_)
      fun z _ _ e => by cases s₀ <;> simp [slopeQuadrants] at e)
    have hd1 : (fun w => (S.heights w).1) ⁻¹' closedBall p.1 (δ z hz hzp) ∈ 𝓝[S.tangencies] z :=
      (continuous_fst.continuousAt.comp_continuousWithinAt (hΦ z hz)).preimage_mem_nhdsWithin
        (by rw [comp_apply, hzp]; exact closedBall_mem_nhds _ (hδ z hz hzp))
    filter_upwards [nhdsWithin_le_nhds (hψev z hz hzp), hd1, self_mem_nhdsWithin]
      with w hw hw1 hwt
    have := graph_mem_slopeQuadrants (hψm z hz hzp) (hψ0 z hz hzp)
      (mem_closedBall_self (hδ z hz hzp).le) hw1
    rwa [show ((S.heights w).1, ψ z hz hzp (S.heights w).1) = S.heights w from
      Prod.ext rfl (hw hwt).symm, hs₀] at this
  obtain ⟨⟨x, hx, hxp, hsx⟩, y, hy, hyp, hsy⟩ := hboth
  have hxy : x ≠ y := by rintro rfl; simp [hsx] at hsy
  have heq : ∀ z ∈ S.tangencies, S.heights z = p → z = x ∨ z = y := fun z hz hzp => by
    rcases hW.eq_or_eq_or_eq x hx y hy z hz (hxp ▸ hpW) (hxp.trans hyp.symm)
      (hyp.trans hzp.symm) with e | e | e
    exacts [absurd e hxy, .inr e.symm, .inl e.symm]
  obtain ⟨δ₁, hδ₁, hδ₁₀, hnear⟩ := exists_forall_near_of_eventually
    (P := fun w => (S.heights w).2 = ψ x hx hxp (S.heights w).1 ∨
      (S.heights w).2 = ψ y hy hyp (S.heights w).1) hδ₀ hC hΦ fun z hz hzp => by
      rcases heq z hz hzp with rfl | rfl
      · filter_upwards [nhdsWithin_le_nhds (hψev z hx hxp), self_mem_nhdsWithin] with w hw hwt
        exact .inl (hw hwt)
      · filter_upwards [nhdsWithin_le_nhds (hψev z hy hyp), self_mem_nhdsWithin] with w hw hwt
        exact .inr (hw hwt)
  set η := min δ₁ (min (δ x hx hxp) (δ y hy hyp))
  have hη₁ : η ≤ δ₁ := min_le_left _ _
  have hηx : closedBall p.1 η ⊆ closedBall p.1 (δ x hx hxp) :=
    closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))
  have hηy : closedBall p.1 η ⊆ closedBall p.1 (δ y hy hyp) :=
    closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _))
  refine .inr ⟨x, y, ψ x hx hxp, ψ y hy hyp, η, ?_,
    (closedBall_subset_closedBall (hη₁.trans hδ₁₀)).trans hδW⟩
  exact {
    pos := lt_min hδ₁ (lt_min (hδ x hx hxp) (hδ y hy hyp))
    ne := hxy
    mem_x := hx
    mem_y := hy
    heights_x := hxp
    heights_y := hyp
    eq_or_eq := heq
    nondegenerate := fun z hz => by
      rcases hz with rfl | rfl
      exacts [hnd _ hx hxp, hnd _ hy hyp]
    rising := by
      have h := hψm x hx hxp
      simp only [hsx, cond_true] at h
      exact h.mono hηx
    falling := by
      have h := hψm y hy hyp
      simp only [hsy, cond_false] at h
      exact h.mono hηy
    rising_self := hψ0 x hx hxp
    falling_self := hψ0 y hy hyp
    eventually_x := hψev x hx hxp
    eventually_y := hψev y hy hyp
    mem_graph := fun z hz hball => hnear z hz (closedBall_subset_closedBall hη₁ hball) }

end GordonLuecke.SurgeryPair

end Canon

end
