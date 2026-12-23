/-
Bicollars of a boundary that follow a flow over a compact part.
-/
import Canon.Lemmas.Manifold.SideFlow
import Canon.Lemmas.TopManifold.CollarEqOn

/-!
# Bicollars that follow a flow over a part of the boundary

Let `P` be a closed set whose boundary is flat.  A compact part `Y` of the boundary has a bicollar.
Where some flow crosses the boundary at unit speed the bicollar can be changed to follow the flow,
over any compact set in the interior of that part: each half is changed alone.

## Main definitions and results

* `TopManifold.IsSideFlow P f Θ O ε`: on `O` the flow `Θ` crosses the boundary of `P`.
* `TopManifold.IsSideFlow.exists_bicollar`: a bicollar that follows the flow.
-/

open Set Topology Function Filter

namespace TopManifold

variable {M : Type*} [TopologicalSpace M]

/-- On the open set `O` the flow `Θ` raises the function `f` at unit speed for times less than `ε`,
and `f` tells the sides of the boundary of `P`. -/
structure IsSideFlow (P : Set M) (f : M → ℝ) (Θ : ℝ → M → M) (O : Set M) (ε : ℝ) : Prop where
  continuous_fun : Continuous f
  continuous_flow : Continuous fun p : ℝ × M => Θ p.1 p.2
  map_zero : ∀ x, Θ 0 x = x
  map_add : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)
  isOpen : IsOpen O
  pos : 0 < ε
  apply_eq : ∀ x ∈ O, ∀ s, |s| < ε → f (Θ s x) = f x + s
  mem_iff : ∀ x ∈ O, ∀ s, |s| < ε → (Θ s x ∈ P ↔ 0 ≤ f x + s)
  mem_frontier_iff : ∀ x ∈ O, ∀ s, |s| < ε → (Θ s x ∈ frontier P ↔ f x + s = 0)

namespace IsSideFlow

variable {P Y K N G O : Set M} {f : M → ℝ} {Θ : ℝ → M → M} {ε : ℝ}

theorem apply_eq_zero (h : IsSideFlow P f Θ O ε) {x : M} (hx : x ∈ O) :
    x ∈ frontier P ↔ f x = 0 := by
  have := h.mem_frontier_iff x hx 0 (by simpa using h.pos)
  rwa [h.map_zero, add_zero] at this

variable [T2Space M] [LocallyCompactSpace M]

/-- A collar of a part of the boundary is changed to follow the flow over a compact set. -/
theorem exists_collar (h : IsSideFlow P f Θ O ε) (hY : IsCompact Y) (hYP : Y ⊆ frontier P)
    {c : Y × Icc (0 : ℝ) 1 → M} (hc : Continuous c) (hci : Injective c) (hc0 : ∀ y, c (y, 0) = y)
    (hcP : ∀ q, c q ∈ P) (hcF : ∀ q, c q ∈ frontier P → q.2 = 0) (hG : IsOpen G)
    (hGc : P ∩ G ⊆ range c) (hK : IsCompact K) (hKG : K ⊆ G) (hKO : K ⊆ O) :
    ∃ ε' > 0, ∀ μ > 0, μ ≤ ε' → ∃ (c' : Y × Icc (0 : ℝ) 1 → M) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      Continuous c' ∧ Injective c' ∧ (∀ q, c' q ∈ P) ∧ (∀ q, c' q ∈ frontier P → q.2 = 0) ∧
      (∀ y, c' (y, 0) = y) ∧
      ∀ y : Y, (y : M) ∈ K → ∀ r : Icc (0 : ℝ) 1, (r : ℝ) ≤ δ → c' (y, r) = Θ (μ * r) y := by
  have hOG : IsOpen (O ∩ G) := h.isOpen.inter hG
  obtain ⟨N, hN, hKN, hNO⟩ := exists_compact_between hK hOG fun x hx => ⟨hKO hx, hKG hx⟩
  obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    hN (hG.preimage h.continuous_flow) (by
      rintro ⟨t, x⟩ ⟨rfl, hx⟩
      show Θ 0 x ∈ G
      rw [h.map_zero]
      exact (hNO hx).2)
  obtain ⟨ε₁, hε₁, hεu⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
  refine ⟨min ε ε₁ / 2, by have := h.pos; positivity, fun μ hμ hμε => ?_⟩
  have hμ1 : μ < ε := hμε.trans_lt ((half_lt_self (lt_min h.pos hε₁)).trans_le (min_le_left _ _))
  have hμ2 : μ < ε₁ := hμε.trans_lt ((half_lt_self (lt_min h.pos hε₁)).trans_le (min_le_right _ _))
  have habs : ∀ r ∈ Icc (0 : ℝ) 1, |μ * r| ≤ μ := fun r hr => by
    rw [abs_of_nonneg (mul_nonneg hμ.le hr.1)]
    exact mul_le_of_le_one_right hμ.le hr.2
  have hf0 : ∀ y ∈ Y, y ∈ N → f y = 0 := fun y hy hyN =>
    (h.apply_eq_zero (hNO hyN).1).1 (hYP hy)
  have hfk : ∀ y ∈ Y, y ∈ N → ∀ r ∈ Icc (0 : ℝ) 1, f (Θ (μ * r) y) = μ * r := by
    intro y hy hyN r hr
    rw [h.apply_eq y (hNO hyN).1 _ ((habs r hr).trans_lt hμ1), hf0 y hy hyN, zero_add]
  have hback : ∀ s x, Θ (-s) (Θ s x) = x := fun s x => by
    rw [← h.map_add, neg_add_cancel, h.map_zero]
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY
  have hki : InjOn (fun p : Y × ℝ => Θ (μ * p.2) p.1) ((Subtype.val ⁻¹' N) ×ˢ Icc 0 1) := by
    rintro ⟨y, r⟩ ⟨hy, hr⟩ ⟨y', r'⟩ ⟨hy', hr'⟩ he
    have he : Θ (μ * r) y = Θ (μ * r') y' := he
    have h1 : μ * r = μ * r' := by
      rw [← hfk y y.2 hy r hr, ← hfk y' y'.2 hy' r' hr', he]
    rw [h1] at he
    have h2 := congrArg (Θ (-(μ * r'))) he
    rw [hback, hback] at h2
    exact Prod.ext (Subtype.ext h2) (mul_left_cancel₀ hμ.ne' h1)
  have hkr : ∀ y : Y, (y : M) ∈ N → ∀ r ∈ Icc (0 : ℝ) 1, ∃ q, c q = Θ (μ * r) y ∧
      (q.2 = 0 → r = 0) := by
    intro y hy r hr
    have h1 := (h.mem_iff y (hNO hy).1 _ ((habs r hr).trans_lt hμ1)).2 (by
      rw [hf0 y y.2 hy, zero_add]; exact mul_nonneg hμ.le hr.1)
    obtain ⟨q, hq⟩ := hGc ⟨h1, huv (show (μ * r, (y : M)) ∈ u ×ˢ v from
      ⟨hεu (by simpa using (habs r hr).trans_lt hμ2), hv hy⟩)⟩
    refine ⟨q, hq, fun hq0 => ?_⟩
    have h2 : Θ (μ * r) y ∈ frontier P := by
      rw [← hq, show q = (q.1, 0) from Prod.ext rfl hq0, hc0]
      exact hYP q.1.2
    rw [h.mem_frontier_iff y (hNO hy).1 _ ((habs r hr).trans_lt hμ1), hf0 y y.2 hy, zero_add] at h2
    exact (mul_eq_zero.1 h2).resolve_left hμ.ne'
  have hD : IsOpen {p | |f p| < μ ∧ Θ (-f p) p ∈ interior N} :=
    (isOpen_lt h.continuous_fun.abs continuous_const).inter (isOpen_interior.preimage
      (h.continuous_flow.comp (h.continuous_fun.neg.prodMk continuous_id)))
  have hkD : ∀ q, c q ∈ {p | |f p| < μ ∧ Θ (-f p) p ∈ interior N} ↔
      ∃ y : Y, (y : M) ∈ interior N ∧ ∃ r ∈ Ico (0 : ℝ) 1, Θ (μ * r) y = c q := by
    intro q
    constructor
    · rintro ⟨h1, h2⟩
      set x := Θ (-f (c q)) (c q) with hx
      have hxq : Θ (f (c q)) x = c q := by simpa using hback (-f (c q)) (c q)
      have hxO := (hNO (interior_subset h2)).1
      have h3 := h.apply_eq x hxO _ (h1.trans hμ1)
      rw [hxq, right_eq_add] at h3
      have h4 := (h.mem_iff x hxO _ (h1.trans hμ1)).1 (by rw [hxq]; exact hcP q)
      rw [h3, zero_add] at h4
      have hxF := (h.apply_eq_zero hxO).2 h3
      have hxP := (h.mem_iff x hxO 0 (by simpa using h.pos)).2 (by rw [h3, add_zero])
      rw [h.map_zero] at hxP
      obtain ⟨q', hq'⟩ := hGc ⟨hxP, (hNO (interior_subset h2)).2⟩
      have hxY : x ∈ Y := by
        rw [← hq', show q' = (q'.1, 0) from Prod.ext rfl (hcF q' (hq' ▸ hxF)), hc0]
        exact q'.1.2
      refine ⟨⟨x, hxY⟩, h2, f (c q) / μ, ⟨by positivity, (div_lt_one hμ).2 ?_⟩, ?_⟩
      · exact (le_abs_self _).trans_lt h1
      · rw [mul_div_cancel₀ _ hμ.ne']
        exact hxq
    · rintro ⟨y, hy, r, hr, he⟩
      have hr' := Ico_subset_Icc_self hr
      rw [← he]
      refine ⟨?_, ?_⟩
      · rw [hfk y y.2 (interior_subset hy) r hr', abs_of_nonneg (mul_nonneg hμ.le hr.1)]
        exact mul_lt_of_lt_one_right hμ hr.2
      · rw [hfk y y.2 (interior_subset hy) r hr', hback]
        exact hy
  obtain ⟨c', δ, hδ, hδ1, hc', hci', hr', hc0', hK'⟩ := exists_collar_eqOn hc hci
    (hN.isClosed.preimage continuous_subtype_val).isCompact
    (isOpen_interior.preimage continuous_subtype_val) (preimage_mono interior_subset)
    (hK.isClosed.preimage continuous_subtype_val).isCompact (preimage_mono hKN)
    (h.continuous_flow.comp (by fun_prop : Continuous fun p : Y × ℝ => (μ * p.2, (p.1 : M)))
      ).continuousOn hki (fun y _ => by simp only [comp_apply, mul_zero, h.map_zero, hc0]) hkr hD
      hkD
  have hr : ∀ q, ∃ q', c q' = c' q := fun q => hr'.subset (mem_range_self q)
  refine ⟨c', δ, hδ, hδ1, hc', hci', fun q => ?_, fun q hq => ?_,
    fun y => (hc0' y).trans (hc0 y), hK'⟩
  · obtain ⟨q', hq'⟩ := hr q
    exact hq' ▸ hcP q'
  · obtain ⟨q', hq'⟩ := hr q
    have h0 := hcF q' (hq' ▸ hq)
    rw [show q' = (q'.1, 0) from Prod.ext rfl h0, ← hc0'] at hq'
    exact (congrArg Prod.snd (hci' hq')).symm

omit [T2Space M] [LocallyCompactSpace M] in
private theorem mem_closure_compl_iff (hP : IsClosed P) (x : M) :
    x ∈ closure Pᶜ ↔ x ∉ P ∨ x ∈ frontier P := by
  rw [closure_compl, mem_compl_iff, frontier, hP.closure_eq, Set.mem_sdiff]
  have : x ∈ interior P → x ∈ P := fun h => interior_subset h
  tauto

omit [T2Space M] [LocallyCompactSpace M] in
/-- The reversed flow crosses the boundary of the other side. -/
theorem reverse (h : IsSideFlow P f Θ O ε) (hP : IsClosed P)
    (hfr : frontier (closure Pᶜ) = frontier P) :
    IsSideFlow (closure Pᶜ) (-f) (fun s => Θ (-s)) O ε := by
  refine ⟨h.continuous_fun.neg, h.continuous_flow.comp (continuous_fst.neg.prodMk continuous_snd),
    fun x => by rw [neg_zero, h.map_zero], fun s t x => by rw [neg_add, h.map_add], h.isOpen, h.pos,
    fun x hx s hs => ?_, fun x hx s hs => ?_, fun x hx s hs => ?_⟩
  · rw [Pi.neg_apply, Pi.neg_apply, h.apply_eq x hx _ (by rwa [abs_neg]), neg_add, neg_neg]
  · rw [mem_closure_compl_iff hP, h.mem_iff x hx _ (by rwa [abs_neg]),
      h.mem_frontier_iff x hx _ (by rwa [abs_neg]), Pi.neg_apply, not_le, ← le_iff_lt_or_eq]
    constructor <;> intro <;> linarith
  · rw [hfr, h.mem_frontier_iff x hx _ (by rwa [abs_neg]), Pi.neg_apply]
    constructor <;> intro <;> linarith

/-- **A bicollar along a flow.**  A bicollar of a compact part of the boundary is changed to follow
the flow over a compact set. -/
theorem exists_bicollar (h : IsSideFlow P f Θ O ε) (hP : IsClosed P)
    (hfr : frontier (closure Pᶜ) = frontier P) (hY : IsCompact Y) (hYP : Y ⊆ frontier P)
    {c : Y × ℝ → M} (hc : Continuous c) (hci : Injective c) (hc0 : ∀ y, c (y, 0) = y)
    (hcP : ∀ q, c q ∈ P ↔ 0 ≤ q.2) (hcF : ∀ q, c q ∈ frontier P ↔ q.2 = 0) (hG : IsOpen G)
    (hGc : G ⊆ c '' (univ ×ˢ Icc (-1) 1)) (hK : IsCompact K) (hKG : K ⊆ G) (hKO : K ⊆ O) :
    ∃ (b : M × ℝ → M) (μ δ : ℝ), 0 < μ ∧ 0 < δ ∧ ContinuousOn b (Y ×ˢ univ) ∧
      InjOn b (Y ×ˢ Icc (-1) 1) ∧ (∀ y ∈ Y, b (y, 0) = y) ∧
      (∀ y ∈ Y, ∀ r ∈ Icc (-1 : ℝ) 1, b (y, r) ∈ P ↔ 0 ≤ r) ∧
      ∀ y ∈ Y, y ∈ K → ∀ r, |r| ≤ δ → b (y, r) = Θ (μ * r) y := by
  classical
  suffices ∃ (b : Y × ℝ → M) (μ δ : ℝ), 0 < μ ∧ 0 < δ ∧ Continuous b ∧
      InjOn b (univ ×ˢ Icc (-1) 1) ∧ (∀ y, b (y, 0) = y) ∧
      (∀ y, ∀ r ∈ Icc (-1 : ℝ) 1, b (y, r) ∈ P ↔ 0 ≤ r) ∧
      ∀ y : Y, (y : M) ∈ K → ∀ r, |r| ≤ δ → b (y, r) = Θ (μ * r) y by
    obtain ⟨b, μ, δ, hμ, hδ, hb, hbi, hb0, hbP, hbK⟩ := this
    let b' : M × ℝ → M := fun q => if h : q.1 ∈ Y then b (⟨q.1, h⟩, q.2) else q.1
    have hb' : ∀ y (hy : y ∈ Y) r, b' (y, r) = b (⟨y, hy⟩, r) := fun y hy r => dif_pos hy
    refine ⟨b', μ, δ, hμ, hδ, continuousOn_iff_continuous_domRestrict.2 ?_, ?_, fun y hy => ?_,
      fun y hy r hr => ?_, fun y hy hyK r hr => ?_⟩
    · exact (hb.comp (by fun_prop : Continuous fun q : ↥(Y ×ˢ (univ : Set ℝ)) =>
        ((⟨q.1.1, q.2.1⟩ : Y), q.1.2))).congr fun q => (hb' _ q.2.1 _).symm
    · rintro ⟨y, r⟩ ⟨hy, hr⟩ ⟨y', r'⟩ ⟨hy', hr'⟩ h
      rw [hb' y hy, hb' y' hy'] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hbi ⟨mem_univ _, hr⟩ ⟨mem_univ _, hr'⟩ h)
      exact Prod.ext (congrArg Subtype.val h1) h2
    · rw [hb' y hy, hb0]
    · rw [hb' y hy, hbP _ r hr]
    · rw [hb' y hy, hbK _ hyK r hr]
  obtain ⟨ε₁, hε₁, H₁⟩ := h.exists_collar hY hYP (c := fun q => c (q.1, q.2)) (by fun_prop)
    (fun q q' hq => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hci hq)
      exact Prod.ext h1 (Subtype.ext h2))
    hc0 (fun q => (hcP _).2 q.2.2.1) (fun q hq => Subtype.ext ((hcF _).1 hq)) hG
    (fun x hx => by
      obtain ⟨⟨y, r⟩, ⟨-, hr⟩, rfl⟩ := hGc hx.2
      exact ⟨(y, ⟨r, (hcP _).1 hx.1, hr.2⟩), rfl⟩) hK hKG hKO
  obtain ⟨ε₂, hε₂, H₂⟩ := (h.reverse hP hfr).exists_collar hY (hfr ▸ hYP)
    (c := fun q => c (q.1, -q.2)) (by fun_prop)
    (fun q q' hq => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hci hq)
      exact Prod.ext h1 (Subtype.ext (neg_injective h2)))
    (fun y => by simpa using hc0 y) (fun q => by
      rw [mem_closure_compl_iff hP, hcP, hcF, neg_eq_zero, not_le, Left.neg_neg_iff, eq_comm,
        ← le_iff_lt_or_eq]
      exact q.2.2.1) (fun q hq => Subtype.ext (neg_eq_zero.1 ((hcF _).1 (hfr ▸ hq)))) hG
    (fun x hx => by
      obtain ⟨⟨y, r⟩, ⟨-, hr⟩, rfl⟩ := hGc hx.2
      have h1 := (mem_closure_compl_iff hP _).1 hx.1
      rw [hcP, hcF, not_le, ← le_iff_lt_or_eq] at h1
      exact ⟨(y, ⟨-r, neg_nonneg.2 h1, neg_le.1 hr.1⟩), by simp⟩) hK hKG hKO
  obtain ⟨c₁, δ₁, hδ₁, hδ₁1, hc₁, hi₁, hP₁, hF₁, h0₁, hK₁⟩ :=
    H₁ (min ε₁ ε₂) (lt_min hε₁ hε₂) (min_le_left _ _)
  obtain ⟨c₂, δ₂, hδ₂, hδ₂1, hc₂, hi₂, hP₂, hF₂, h0₂, hK₂⟩ :=
    H₂ (min ε₁ ε₂) (lt_min hε₁ hε₂) (min_le_right _ _)
  rw [hfr] at hF₂
  let b : Y × ℝ → M := fun q => if 0 ≤ q.2 then c₁ (q.1, projIcc 0 1 zero_le_one q.2)
    else c₂ (q.1, projIcc 0 1 zero_le_one (-q.2))
  have hpos : ∀ y r, ∀ hr : r ∈ Icc (0 : ℝ) 1, b (y, r) = c₁ (y, ⟨r, hr⟩) := fun y r hr => by
    simp only [b, if_pos hr.1, projIcc_of_mem _ hr]
  have hneg : ∀ y r, ∀ hr : -r ∈ Icc (0 : ℝ) 1, b (y, r) = c₂ (y, ⟨-r, hr⟩) := fun y r hr => by
    rcases hr.1.eq_or_lt with h0 | h0
    · obtain rfl : r = 0 := by linarith
      rw [hpos y 0 (by simp)]
      exact (h0₁ y).trans ((h0₂ y).symm.trans (congrArg c₂ (Prod.ext rfl (Subtype.ext (by simp)))))
    · simp only [b, if_neg (not_le.2 (neg_pos.1 h0)), projIcc_of_mem _ hr]
  have hF : ∀ y, ∀ r ∈ Icc (-1 : ℝ) 1, b (y, r) ∈ frontier P ↔ r = 0 := by
    intro y r hr
    refine ⟨fun hb => ?_, ?_⟩
    · rcases le_total 0 r with h0 | h0
      · rw [hpos y r ⟨h0, hr.2⟩] at hb
        exact congrArg Subtype.val (hF₁ _ hb)
      · rw [hneg y r ⟨neg_nonneg.2 h0, neg_le.1 hr.1⟩] at hb
        exact neg_eq_zero.1 (congrArg Subtype.val (hF₂ _ hb))
    · rintro rfl
      rw [hpos y 0 (by simp)]
      exact (h0₁ y).symm ▸ hYP y.2
  have hbP : ∀ y, ∀ r ∈ Icc (-1 : ℝ) 1, b (y, r) ∈ P ↔ 0 ≤ r := by
    refine fun y r hr => ⟨fun hb => not_lt.1 fun h0 => h0.ne ?_, fun h0 => ?_⟩
    · refine (hF y r hr).1 (((mem_closure_compl_iff hP _).1 ?_).resolve_left (not_not.2 hb))
      rw [hneg y r ⟨neg_nonneg.2 h0.le, neg_le.1 hr.1⟩]
      exact hP₂ _
    · rw [hpos y r ⟨h0, hr.2⟩]
      exact hP₁ _
  refine ⟨b, min ε₁ ε₂, min δ₁ δ₂, lt_min hε₁ hε₂, lt_min hδ₁ hδ₂, ?_, ?_, fun y => ?_, hbP,
    fun y hy r hr => ?_⟩
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_snd
      fun q hq => ?_
    rw [← hq, neg_zero, projIcc_left]
    exact (h0₁ q.1).trans (h0₂ q.1).symm
  · have hcross : ∀ y y' r r', r ∈ Icc (0 : ℝ) 1 → -r' ∈ Icc (0 : ℝ) 1 → b (y, r) = b (y', r') →
        r = 0 ∧ r' = 0 := by
      intro y y' r r' hr hr' hb
      have h1 : b (y, r) ∈ frontier P := by
        refine ((mem_closure_compl_iff hP _).1 ?_).resolve_left (not_not.2 ?_)
        · rw [hb, hneg y' r' hr']
          exact hP₂ _
        · rw [hpos y r hr]
          exact hP₁ _
      exact ⟨(hF y r ⟨by linarith [hr.1], hr.2⟩).1 h1,
        (hF y' r' ⟨by linarith [hr'.2], by linarith [hr'.1]⟩).1 (hb ▸ h1)⟩
    have hup : ∀ y y' r r', r ∈ Icc (0 : ℝ) 1 → r' ∈ Icc (0 : ℝ) 1 → b (y, r) = b (y', r') →
        (y, r) = (y', r') := by
      intro y y' r r' hr hr' hb
      rw [hpos y r hr, hpos y' r' hr'] at hb
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hi₁ hb)
      exact Prod.ext h1 (congrArg Subtype.val h2)
    rintro ⟨y, r⟩ ⟨-, hr⟩ ⟨y', r'⟩ ⟨-, hr'⟩ hb
    rcases le_total 0 r with h0 | h0 <;> rcases le_total 0 r' with h0' | h0'
    · exact hup y y' r r' ⟨h0, hr.2⟩ ⟨h0', hr'.2⟩ hb
    · obtain ⟨rfl, rfl⟩ := hcross y y' r r' ⟨h0, hr.2⟩ ⟨by linarith, by linarith [hr'.1]⟩ hb
      exact hup y y' 0 0 (by simp) (by simp) hb
    · obtain ⟨rfl, rfl⟩ := hcross y' y r' r ⟨h0', hr'.2⟩ ⟨by linarith, by linarith [hr.1]⟩ hb.symm
      exact hup y y' 0 0 (by simp) (by simp) hb
    · rw [hneg y r ⟨by linarith, by linarith [hr.1]⟩,
        hneg y' r' ⟨by linarith, by linarith [hr'.1]⟩] at hb
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hi₂ hb)
      exact Prod.ext h1 (neg_injective (congrArg Subtype.val h2))
  · exact (hpos y 0 (by simp)).trans (h0₁ y)
  · have h1 := hr.trans (min_le_left _ _)
    have h2 := hr.trans (min_le_right _ _)
    rcases le_total 0 r with h0 | h0
    · rw [abs_of_nonneg h0] at h1
      rw [hpos y r ⟨h0, h1.trans hδ₁1⟩]
      exact hK₁ y hy ⟨r, _⟩ h1
    · rw [abs_of_nonpos h0] at h2
      rw [hneg y r ⟨by linarith, h2.trans hδ₂1⟩]
      refine (hK₂ y hy ⟨-r, _⟩ h2).trans ?_
      show Θ (-(min ε₁ ε₂ * -r)) y = _
      rw [mul_neg, neg_neg]

end IsSideFlow

end TopManifold
