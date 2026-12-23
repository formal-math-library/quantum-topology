/-
The cap at a joint of a plane graph.
-/
import Canon.Lemmas.Jordan.LineShift
import Canon.Lemmas.Jordan.TentGraph
import Canon.Lemmas.Skein.Spider.StarGraph.Step

/-!
# The cap at a joint of a plane graph

A joint of a plane graph which is joined to the real axis by a short hair off the graph is the top
of a cap.

## Main results

* `Skein.IsStarGraph.isDrawn_of_cap`
-/

open Set Complex Jordan

namespace Skein.IsStarGraph

open PlanarWebSignature

variable {Λ : Type*} {s₁ s₂ : List Unit} {V : Set ℂ} {a : Λ → Set ℂ} {c f : Λ → ℂ}

/-- The two legs of a joint are cut along a graph just below the joint. -/
theorem isDrawn_of_cap_of_lt
    (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) (s₁ ++ s₂).length V a c f)
    {l m : Λ} (hml : m ≠ l)
    {y : ℂ} (hfl : f l = y) (hfm : f m = y) (hy : s₁.length - 1 < y.re) (hy' : y.re < s₁.length)
    (hy0 : y.im < 0) {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, g t < 0) (hyg : g y.re < y.im)
    {q₀ q₁ : ℂ}
    (hq : q₀.re < q₁.re) (hq₀ : s₁.length - 1 < q₀.re) (hq₁ : q₁.re < s₁.length)
    (hgq₀ : q₀.im = g q₀.re) (hgq₁ : q₁.im = g q₁.re)
    (hl : a l ∩ {z | g z.re ≤ z.im} = segment ℝ y q₀)
    (hm : a m ∩ {z | g z.re ≤ z.im} = segment ℝ y q₁)
    (hs₀ : ∀ z ∈ segment ℝ y q₀, z ≠ q₀ → g z.re < z.im)
    (hs₁ : ∀ z ∈ segment ℝ y q₁, z ≠ q₁ → g z.re < z.im)
    (hc : ∀ n, (c n).im < g (c n).re) (hV : ∀ z ∈ V, z.im < g z.re)
    (hlegs : ∀ n, n ≠ l → n ≠ m → (∀ z ∈ a n, z.im < g z.re) ∨
      (f n).im = 0 ∧ ∀ z ∈ a n, g z.re ≤ z.im → z.re = (f n).re)
    (ih : ∀ (s' : List Unit) (V' : Set ℂ) (a' : Λ → Set ℂ) (c' f' : Λ → ℂ),
      IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) s'.length V' a' c' f' → V'.ncard = V.ncard →
      (∀ n, (f' n).im < 0 → (f n).im < 0 ∧ f n ≠ y) →
      IsDrawn (S := plainSignature) s' V' (V' ∪ ⋃ n, a' n)) :
    IsDrawn (S := plainSignature) (s₁ ++ s₂) V (V ∪ ⋃ n, a n) := by
  obtain ⟨u, hu, hum, hus, hul, hur, hu₀, hu₁⟩ := exists_strictMono_shift_two
    (α := s₁.length - 1) (β := s₁.length) (δ := 2) (x' := s₁.length) (y' := s₁.length + 1)
    hq₀ hq hq₁ (by linarith) (by linarith) (by linarith)
  have hal : segment ℝ y q₀ ⊆ a l := hl ▸ inter_subset_left
  have ham : segment ℝ y q₁ ⊆ a m := hm ▸ inter_subset_left
  have hre : ∀ q : ℂ, s₁.length - 1 < q.re → q.re < s₁.length → ∀ z ∈ segment ℝ y q,
      s₁.length - 1 < z.re ∧ z.re < s₁.length := fun q h1 h2 z hz =>
    ⟨(convex_halfSpace_re_gt _).segment_subset hy h1 hz,
      (convex_halfSpace_re_lt _).segment_subset hy' h2 hz⟩
  have him : ∀ n, f n = y → ∀ z ∈ a n, z.im < 0 := fun n hn z hz => by
    by_cases hzf : z = f n
    · rwa [hzf, hn]
    · exact h.inner n z hz hzf
  have hint : segment ℝ y q₀ ∩ segment ℝ y q₁ = {y} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2
      ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
    rcases h.inter l m hml.symm z (hal hz.1) (ham hz.2) with h1 | h1
    · exact absurd (hl.symm.subset hz.1).2 (h1.1 ▸ (hc l).not_ge)
    · exact h1.1.trans hfl
  have e : s₁ ++ s₂ = s₁ ++ (Piece.cap (S := plainSignature) ()).cod ++ s₂ := by
    simp [Piece.cod]
  have hne₀ : y ≠ q₀ := fun h1 => hyg.ne' (h1 ▸ hgq₀)
  have hne₁ : y ≠ q₁ := fun h1 => hyg.ne' (h1 ▸ hgq₁)
  rw [e] at h ⊢
  refine isDrawn_of_layer (x := (s₁, .cap (), s₂)) (V' := V) (e := id) (g := g) (u := u)
    (q := Sum.elim ![q₀, q₁] Fin.elim0)
    (b := Sum.elim ![segment ℝ y q₀, segment ℝ y q₁] Fin.elim0) (c₀ := y)
    h hg hg0 hu hum hus hul ?_ ⟨⟨hy, ?_⟩, hyg, hy0⟩ ?_ ?_ ?_ ?_ ?_ (by simp) hV
    Function.injective_id hc ?_ ?_ (fun i => i.elim0) (fun n hn => absurd ⟨n, rfl⟩ hn)
    (fun n m _ => ⟨m, rfl⟩) fun V' a' c' f' h' => ih _ V' a' c' f' h'
  · simpa [Piece.dom, Piece.cod] using hur
  · simpa [Piece.cod] using hy'
  · change ∀ i : Fin 2, _
    rw [Fin.forall_fin_two]
    exact ⟨⟨hgq₀, hu₀.trans (by simp)⟩, ⟨hgq₁, hu₁.trans (by simp)⟩⟩
  · exact fun i => i.elim0
  · rintro (i | i)
    · revert i
      change ∀ i : Fin 2, _
      rw [Fin.forall_fin_two]
      exact ⟨isArc_segment hne₀, isArc_segment hne₁⟩
    · exact i.elim0
  · rintro (i | i)
    · revert i
      change ∀ i : Fin 2, _
      rw [Fin.forall_fin_two]
      refine ⟨fun z hz hzq => ⟨?_, hs₀ z hz hzq, him l hfl z (hal hz)⟩,
        fun z hz hzq => ⟨?_, hs₁ z hz hzq, him m hfm z (ham hz)⟩⟩
      · simpa [Piece.cod] using hre q₀ hq₀ (hq.trans hq₁) z hz
      · simpa [Piece.cod] using hre q₁ (hq₀.trans hq) hq₁ z hz
    · exact i.elim0
  · rintro (i | i) (j | j)
    · revert i j
      change ∀ i j : Fin 2, _
      simp only [Fin.forall_fin_two]
      exact ⟨⟨fun h => absurd rfl h, fun _ => hint⟩,
        ⟨fun _ => (inter_comm _ _).trans hint, fun h => absurd rfl h⟩⟩
    · exact j.elim0
    · exact i.elim0
    · exact i.elim0
  · intro n
    by_cases hnl : n = l
    · exact Or.inr (Or.inr ⟨(0 : Fin 2), hnl ▸ hfl, hnl ▸ hl⟩)
    by_cases hnm : n = m
    · exact Or.inr (Or.inr ⟨(1 : Fin 2), hnm ▸ hfm, hnm ▸ hm⟩)
    exact (hlegs n hnl hnm).imp (fun h1 => ⟨h1, fun k _ => ⟨k, rfl⟩⟩) Or.inl
  · change ∀ i : Fin 2, _
    rw [Fin.forall_fin_two]
    exact ⟨⟨l, hl⟩, ⟨m, hm⟩⟩

/-- **The cap at a joint.** -/
theorem isDrawn_of_cap [Finite Λ]
    (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) (s₁ ++ s₂).length V a c f)
    {l m : Λ} (hml : m ≠ l)
    {y : ℂ} (hyre : y.re = s₁.length - 1 / 2) (hyim : y.im = -1) (hfl : f l = y) (hfm : f m = y)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (hup : ∀ n, ∀ z ∈ a n, -η ≤ z.im → z.re = (f n).re ∧ (f n).im = 0)
    (hVη : ∀ z ∈ V ∪ range c, z.im < -η) {v w : ℂ}
    (hvw : v ≠ w) (hnorm : ‖v‖ = ‖w‖) (hv : ‖v‖ < 1 / 2) (hvI : v ≠ ‖v‖ * I) (hwI : w ≠ ‖w‖ * I)
    {L M : Set ℂ} (hL : IsCompact L) (hM : IsCompact M) (hal : a l = segment ℝ y (y + v) ∪ L)
    (ham : a m = segment ℝ y (y + w) ∪ M) (hcl : c l ∈ L) (hcm : c m ∈ M)
    (hLy : ∀ z ∈ L, z.re = y.re → z.im < -1) (hMy : ∀ z ∈ M, z.re = y.re → z.im < -1)
    (hVy : ∀ z ∈ V, z.re = y.re → z.im < -1)
    (hrest : ∀ n, n ≠ l → n ≠ m → ∀ z ∈ a n, z.re = y.re → z.im < -1)
    (ih : ∀ (s' : List Unit) (V' : Set ℂ) (a' : Λ → Set ℂ) (c' f' : Λ → ℂ),
      IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) s'.length V' a' c' f' → V'.ncard = V.ncard →
      (∀ n, (f' n).im < 0 → (f n).im < 0 ∧ f n ≠ y) →
      IsDrawn (S := plainSignature) s' V' (V' ∪ ⋃ n, a' n)) :
    IsDrawn (S := plainSignature) (s₁ ++ s₂) V (V ∪ ⋃ n, a n) := by
  -- the rest of the graph
  set R : Set ℂ := L ∪ M ∪ V ∪ ⋃ n : {n // n ≠ l ∧ n ≠ m}, a n with hR
  have hRc : IsCompact R := ((hL.union hM).union h.finite.isCompact).union
    (isCompact_iUnion fun n => (h.isArc _).isCompact)
  have hRy : ∀ z ∈ R, z.re = y.re → z.im < -1 := by
    rintro z (((hz | hz) | hz) | hz)
    · exact hLy z hz
    · exact hMy z hz
    · exact hVy z hz
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact hrest n n.2.1 n.2.2 z hn
  -- the slope
  have hslope : ∀ v : ℂ, v ≠ ‖v‖ * I → ∃ μ₀ : ℝ, ∀ μ, μ₀ ≤ μ → 0 < μ * |v.re| - v.im := by
    intro v hvI
    by_cases hre : v.re = 0
    · refine ⟨0, fun μ _ => ?_⟩
      have h1 : v = v.im * I := Complex.ext (by simp [hre]) (by simp)
      have h2 : ‖v‖ = |v.im| := by
        conv_lhs => rw [h1]
        simp
      have h3 : v.im < 0 := by
        by_contra! h3
        exact hvI (by rw [h2, abs_of_nonneg h3]; exact h1)
      simpa [hre] using h3
    · have h1 : 0 < |v.re| := abs_pos.2 hre
      refine ⟨(v.im + 1) / |v.re|, fun μ hμ => ?_⟩
      rw [div_le_iff₀ h1] at hμ
      linarith
  obtain ⟨μ₀, hμ₀⟩ := exists_tent hRc hRy
  obtain ⟨μ₁, hμ₁⟩ := hslope v hvI
  obtain ⟨μ₂, hμ₂⟩ := hslope w hwI
  obtain ⟨μ, hμR, hμv, hμw⟩ : ∃ μ, (∀ z ∈ R, z.im < μ * |z.re - y.re| - 1) ∧
      0 < μ * |v.re| - v.im ∧ 0 < μ * |w.re| - w.im :=
    ⟨max μ₀ (max μ₁ μ₂), hμ₀ _ (le_max_left _ _),
      hμ₁ _ ((le_max_left _ _).trans (le_max_right _ _)),
      hμ₂ _ ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨δ₀, hδ₀, hδR⟩ := hRc.exists_forall_le' (f := fun z => μ * |z.re - y.re| - 1 - z.im)
    (by fun_prop) (a := 0) fun z hz => sub_pos.2 (hμR z hz)
  obtain ⟨δ, hδ, hδ₁, hδv, hδw⟩ : ∃ δ, 0 < δ ∧ δ < δ₀ ∧ δ < μ * |v.re| - v.im ∧
      δ < μ * |w.re| - w.im := by
    obtain ⟨δ, h1, h2⟩ := exists_between (lt_min hδ₀ (lt_min hμv hμw))
    exact ⟨δ, h1, h2.trans_le (min_le_left _ _), h2.trans_le ((min_le_right _ _).trans
      (min_le_left _ _)), h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  set g : ℝ → ℝ := fun t => min (-η) (μ * |t - y.re| - 1 - δ) with hg
  have hgR : ∀ z ∈ R, g z.re ≤ z.im → -η ≤ z.im := fun z hz h1 => by
    have h2 := hδR z hz
    rcases min_le_iff.1 h1 with h3 | h3
    · exact h3
    · linarith
  have hgη : ∀ t, g t ≤ -η := fun t => min_le_left _ _
  have hyg : g y.re < y.im := (min_le_right _ _).trans_lt (by
    rw [sub_self, abs_zero, mul_zero, hyim]
    linarith)
  have hc : ∀ n, (c n).im < g (c n).re := fun n => by
    by_contra! h1
    refine (hVη _ (Or.inr ⟨n, rfl⟩)).not_ge (hgR (c n) ?_ h1)
    by_cases hnl : n = l
    · exact Or.inl (Or.inl (Or.inl (hnl ▸ hcl)))
    by_cases hnm : n = m
    · exact Or.inl (Or.inl (Or.inr (hnm ▸ hcm)))
    exact Or.inr (mem_iUnion.2 ⟨⟨n, hnl, hnm⟩, (h.isArc n).left_mem⟩)
  have hV : ∀ z ∈ V, z.im < g z.re := fun z hz => not_le.1 fun h1 =>
    (hVη z (Or.inl hz)).not_ge (hgR z (Or.inl (Or.inr hz)) h1)
  have hlegs : ∀ n, n ≠ l → n ≠ m → (∀ z ∈ a n, z.im < g z.re) ∨
      (f n).im = 0 ∧ ∀ z ∈ a n, g z.re ≤ z.im → z.re = (f n).re := fun n hnl hnm => by
    have h1 : ∀ z ∈ a n, g z.re ≤ z.im → z.re = (f n).re ∧ (f n).im = 0 := fun z hz h2 =>
      hup n z hz (hgR z (Or.inr (mem_iUnion.2 ⟨⟨n, hnl, hnm⟩, hz⟩)) h2)
    by_cases hfn : (f n).im = 0
    · exact Or.inr ⟨hfn, fun z hz h2 => (h1 z hz h2).1⟩
    · exact Or.inl fun z hz => not_le.1 fun h2 => hfn (h1 z hz h2).2
  -- the two legs of the joint
  have hleg : ∀ (n : Λ) (v : ℂ) (L : Set ℂ) (t : ℝ), f n = y → L ⊆ R →
      a n = segment ℝ y (y + v) ∪ L → 0 < t → t < 1 →
      (∀ z ∈ segment ℝ y (y + v), g z.re ≤ z.im ↔ z ∈ segment ℝ y (y + t • v)) →
      a n ∩ {z | g z.re ≤ z.im} = segment ℝ y (y + t • v) := by
    intro n v L t hfn hLR han ht0 ht1 hv
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · rw [han] at hz
      rcases hz with ⟨hz | hz, h1⟩
      · exact (hv z hz).1 h1
      · have h2 := (hup n z (han ▸ Or.inr hz) (hgR z (hLR hz) h1)).2
        rw [hfn, hyim] at h2
        norm_num at h2
    · have h1 : z ∈ segment ℝ y (y + v) := (convex_segment y (y + v)).segment_subset
        (left_mem_segment ℝ _ _) (by
          rw [segment_eq_image', add_sub_cancel_left]
          exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩) hz
      exact ⟨han ▸ Or.inl h1, (hv z h1).2 hz⟩
  have hre : ∀ (v : ℂ) (t : ℝ), ‖v‖ < 1 / 2 → 0 < t → t < 1 →
      s₁.length - 1 < (y + t • v).re ∧ (y + t • v).re < s₁.length := by
    intro v t hv ht0 ht1
    have h1 : |t * v.re| < 1 / 2 := by
      rw [abs_mul, abs_of_pos ht0]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht1.le).trans_lt ((abs_re_le_norm v).trans_lt hv)
    rw [abs_lt] at h1
    simp only [add_re, smul_re, smul_eq_mul, hyre]
    constructor <;> linarith
  obtain ⟨t, ht0, ht1, ht, hcv, hcv'⟩ := exists_tent_crossing hyim hδ hδv hv hη1 (fun _ => rfl)
  obtain ⟨u, hu0, hu1, hu, hcw, hcw'⟩ := exists_tent_crossing hyim hδ hδw (hnorm ▸ hv) hη1
    (fun _ => rfl)
  have hl := hleg l v L t hfl (fun z hz => Or.inl (Or.inl (Or.inl hz))) hal ht0 ht1 hcv
  have hm := hleg m w M u hfm (fun z hz => Or.inl (Or.inl (Or.inr hz))) ham hu0 hu1 hcw
  have hgc : Continuous g := by fun_prop
  have hg0 : ∀ t, g t < 0 := fun t => (hgη t).trans_lt (neg_lt_zero.2 hη)
  rcases lt_trichotomy (y + t • v).re (y + u • w).re with hlt | heq | hlt
  · exact h.isDrawn_of_cap_of_lt hml hfl hfm (by linarith) (by linarith) (by linarith) hgc hg0 hyg
      hlt (hre v t hv ht0 ht1).1 (hre w u (hnorm ▸ hv) hu0 hu1).2 ht hu hl hm hcv' hcw' hc hV hlegs
      ih
  · refine absurd ?_ hvw
    have h1 : t • v = u • w := add_left_cancel (Complex.ext heq (ht.trans (heq ▸ hu.symm)))
    have h2 : t * ‖v‖ = u * ‖v‖ := by
      have h2 := congrArg norm h1
      rwa [norm_smul, norm_smul, Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg hu0.le,
        ← hnorm] at h2
    have h3 : ‖v‖ ≠ 0 := fun h3 => hvI (by rw [h3, norm_eq_zero.1 h3]; simp)
    rw [mul_right_cancel₀ h3 h2] at h1
    exact smul_right_injective ℂ hu0.ne' h1
  · exact h.isDrawn_of_cap_of_lt hml.symm hfm hfl (by linarith) (by linarith) (by linarith) hgc hg0
      hyg hlt (hre w u (hnorm ▸ hv) hu0 hu1).1 (hre v t hv ht0 ht1).2 hu ht hm hl hcw' hcv' hc hV
      (fun n h1 h2 => hlegs n h2 h1) ih

end Skein.IsStarGraph
