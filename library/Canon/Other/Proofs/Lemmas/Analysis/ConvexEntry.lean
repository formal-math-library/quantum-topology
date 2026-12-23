import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Curves entering a convex set

A curve that starts on the frontier of a convex set, runs in the interior afterwards and does not
start tangent to the frontier starts in a direction that points into the interior. Such directions
form an open convex cone and are not tangent to the frontier.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E} {p v w : E}

/-- The directions at `p` along which a short step ends in the interior of `R`. -/
def inwardDirections (R : Set E) (p : E) : Set E :=
  {v | ∃ τ : ℝ, 0 < τ ∧ p + τ • v ∈ interior R}

/-- Positive multiples of inward directions are inward. -/
lemma inwardDirections.smul (hv : v ∈ inwardDirections R p) {r : ℝ} (hr : 0 < r) :
    r • v ∈ inwardDirections R p := by
  obtain ⟨τ, hτ, h⟩ := hv
  exact ⟨τ / r, by positivity, by rw [smul_smul, div_mul_cancel₀ _ hr.ne']; exact h⟩

/-- Every step not longer than one that ends in the interior ends there. -/
lemma mem_interior_of_le (hR : Convex ℝ R) (hp : p ∈ R) {τ τ' : ℝ}
    (h : p + τ • v ∈ interior R) (h₀ : 0 < τ') (hle : τ' ≤ τ) : p + τ' • v ∈ interior R := by
  have hτ : 0 < τ := h₀.trans_le hle
  have := hR.add_smul_mem_interior hp h (show τ' / τ ∈ Ioc (0 : ℝ) 1 from
    ⟨by positivity, (div_le_one hτ).2 hle⟩)
  rwa [smul_smul, div_mul_cancel₀ _ hτ.ne'] at this

/-- The inward directions form a convex set. -/
lemma convex_inwardDirections (hR : Convex ℝ R) (hp : p ∈ R) :
    Convex ℝ (inwardDirections R p) := by
  rintro x ⟨τ, hτ, hx⟩ y ⟨τ', hτ', hy⟩ a b ha hb hab
  refine ⟨min τ τ', lt_min hτ hτ', ?_⟩
  have hx' := mem_interior_of_le hR hp hx (lt_min hτ hτ') (min_le_left _ _)
  have hy' := mem_interior_of_le hR hp hy (lt_min hτ hτ') (min_le_right _ _)
  have := hR.interior hx' hy' ha hb hab
  convert this using 1
  have : p = a • p + b • p := by rw [← add_smul, hab, one_smul]
  rw [smul_add, smul_add, smul_add, smul_comm a, smul_comm b]
  nth_rewrite 1 [this]
  abel

/-- The inward directions form an open set. -/
lemma isOpen_inwardDirections : IsOpen (inwardDirections R p) := by
  have : inwardDirections R p = ⋃ τ ∈ Ioi (0 : ℝ), (fun v => p + τ • v) ⁻¹' interior R := by
    ext v; simp [inwardDirections]
  rw [this]
  exact isOpen_biUnion fun τ _ => isOpen_interior.preimage (by fun_prop)

/-- A functional that is positive on the interior is positive on inward directions. -/
lemma apply_pos_of_mem_inwardDirections {l : E →L[ℝ] ℝ}
    (hl : ∀ x ∈ interior R, l p < l x) (hv : v ∈ inwardDirections R p) : 0 < l v := by
  obtain ⟨τ, hτ, h⟩ := hv
  have := hl _ h
  rw [map_add, map_smul, smul_eq_mul] at this
  exact pos_of_mul_pos_right (by linarith) hτ.le

/-- Inward directions are not tangent to the frontier. -/
theorem notMem_tangentConeAt_frontier (hR : Convex ℝ R) (hp : p ∈ R) (hpi : p ∉ interior R)
    (hv : v ∈ inwardDirections R p) : v ∉ tangentConeAt ℝ (frontier R) p := fun h => by
  obtain ⟨τ, hτ, hτv⟩ := hv
  have hv0 : v ≠ 0 := fun h0 => hpi (by simpa [h0] using hτv)
  obtain ⟨α, L, hL, c, d, hd₀, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt h
  have hbig : ∀ᶠ n in L, 1 / τ ≤ |c n| := by
    have h1 : ∀ᶠ n in L, ‖v‖ / 2 < ‖c n • d n‖ :=
      hcd.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hv0)))
    have h2 : ∀ᶠ n in L, ‖d n‖ < ‖v‖ * τ / 2 :=
      (hd₀.norm.eventually (gt_mem_nhds (by rw [norm_zero]; positivity)))
    filter_upwards [h1, h2] with n hn hn'
    rw [norm_smul, Real.norm_eq_abs] at hn
    rw [div_le_iff₀ hτ]
    by_contra hlt
    have hcn : |c n| * τ ≤ 1 := (not_le.1 hlt).le
    have hmul : |c n| * ‖d n‖ ≤ |c n| * (‖v‖ * τ / 2) :=
      mul_le_mul_of_nonneg_left hn'.le (abs_nonneg _)
    nlinarith [norm_nonneg v]
  have hin : ∀ᶠ n in L, p + τ • (c n • d n) ∈ interior R :=
    ((tendsto_const_nhds.add (hcd.const_smul τ))).eventually (isOpen_interior.mem_nhds hτv)
  obtain ⟨n, ⟨hn, hfr⟩, hb⟩ := ((hin.and hds).and hbig).exists
  rw [div_le_iff₀ hτ] at hb
  have hc0 : τ * c n ≠ 0 := fun h0 => by
    have : |c n| * τ = 0 := by rw [← abs_of_pos hτ, ← abs_mul, mul_comm, h0, abs_zero]
    linarith
  rcases lt_or_ge 0 (c n) with hpos | hneg
  · refine hfr.2 ?_
    rw [abs_of_pos hpos] at hb
    have := mem_interior_of_le hR hp (v := d n) (τ := τ * c n) (τ' := 1)
      (by rwa [mul_smul]) one_pos (by linarith)
    simpa using this
  · have hclo : p + d n ∈ closure R := frontier_subset_closure hfr
    set r := -(τ * c n) with hr
    have hr0 : 0 < r := by
      have : τ * c n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ.le hneg
      rcases this.lt_or_eq with h' | h'
      · linarith [hr]
      · exact absurd h' hc0
    refine hpi ?_
    have key := hR.combo_interior_closure_mem_interior hn hclo (show 0 < 1 / (1 + r) by positivity)
      (show 0 ≤ r / (1 + r) by positivity) (by field_simp)
    convert key using 1
    rw [smul_smul, show τ * c n = -r by linarith [hr], smul_add, smul_add, smul_smul]
    have e1 : (1 / (1 + r)) • p + (r / (1 + r)) • p = p := by
      rw [← add_smul, show 1 / (1 + r) + r / (1 + r) = 1 by field_simp, one_smul]
    have e2 : (1 / (1 + r) * -r) • d n + (r / (1 + r) * 1) • d n = 0 := by
      rw [← add_smul, show 1 / (1 + r) * -r + r / (1 + r) * 1 = 0 by field_simp; ring, zero_smul]
    rw [mul_one] at e2
    calc p = ((1 / (1 + r)) • p + (r / (1 + r)) • p) +
          ((1 / (1 + r) * -r) • d n + (r / (1 + r)) • d n) := by rw [e1, e2, add_zero]
      _ = _ := by abel

/-- A curve that enters the interior without starting tangent to the frontier starts inwards. -/
theorem mem_inwardDirections_of_entering (hR : Convex ℝ R) (hne : (interior R).Nonempty)
    (hp : p ∈ R) {γ : ℝ → E} (h0 : γ 0 = p)
    (hγ : HasDerivWithinAt γ v (Ici 0) 0) (hin : ∀ᶠ t in 𝓝[>] 0, γ t ∈ interior R)
    (hv : v ∉ tangentConeAt ℝ (frontier R) p) : v ∈ inwardDirections R p := by
  by_contra hvK
  obtain ⟨x₁, hx₁⟩ := hne
  have hk : x₁ - p ∈ inwardDirections R p := ⟨1, one_pos, by simpa using hx₁⟩
  obtain ⟨l, hl⟩ :=
    geometric_hahn_banach_point_open (convex_inwardDirections hR hp) isOpen_inwardDirections hvK
  have hlv0 : l v ≤ 0 := by
    by_contra hpos
    have hlk : 0 < l (x₁ - p) := (not_le.1 hpos).trans (hl _ hk)
    have := hl _ (inwardDirections.smul hk (r := l v / (2 * l (x₁ - p)))
      (div_pos (not_le.1 hpos) (by linarith)))
    rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, mul_comm 2, ← div_div,
      mul_div_assoc, div_self hlk.ne', mul_one] at this
    linarith
  have hlk0 : ∀ k ∈ inwardDirections R p, 0 ≤ l k := fun k hk => by
    by_contra hneg
    have hk2 := hl _ (inwardDirections.smul hk (r := (|l v| + 1) / -l k)
      (div_pos (by positivity) (by linarith)))
    rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, div_neg, mul_div_assoc,
      div_self (not_le.1 hneg).ne, mul_one] at hk2
    linarith [neg_abs_le (l v)]
  obtain ⟨e, he⟩ : ∃ e, l e ≠ 0 := by
    by_contra h
    push Not at h
    have := hl _ hk
    rw [h v, h] at this
    exact lt_irrefl _ this
  have hposi : ∀ x ∈ interior R, l p < l x := fun x hx => by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), x + ε • e - p ∈ inwardDirections R p := by
      refine (((continuous_const.add (continuous_id.smul continuous_const)).sub
        continuous_const).continuousAt (x := (0 : ℝ))).eventually
        (isOpen_inwardDirections.mem_nhds ?_)
      exact ⟨1, one_pos, by simpa using hx⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have h1 := hlk0 _ (hball (y := ε / 2) (by simp [abs_of_pos hε]; linarith))
    have h2 := hlk0 _ (hball (y := -(ε / 2)) (by simp [abs_of_pos hε]; linarith))
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at h1 h2
    rcases eq_or_lt_of_le (show l p ≤ l x by linarith) with heq | hlt
    · exfalso
      rcases lt_or_gt_of_ne he with h' | h' <;> nlinarith
    · exact hlt
  have hlk : 0 < l (x₁ - p) := apply_pos_of_mem_inwardDirections hposi hk
  -- the quotients of the curve
  have hslope : Tendsto (fun t => t⁻¹ • (γ t - p)) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.1 hγ
    rw [show Ici (0 : ℝ) \ {0} = Ioi 0 from Set.Ici_sdiff_left] at hs
    refine hs.congr' (Eventually.of_forall fun t => ?_)
    simp [slope_def_module, h0]
  have hlq : Tendsto (fun t => l (t⁻¹ • (γ t - p))) (𝓝[>] (0 : ℝ)) (𝓝 (l v)) :=
    (l.continuous.tendsto v).comp hslope
  have hlv : l v = 0 := le_antisymm hlv0 (ge_of_tendsto hlq (by
    filter_upwards [hin, self_mem_nhdsWithin] with t ht ht0
    rw [map_smul, smul_eq_mul, map_sub]
    exact mul_nonneg (inv_nonneg.2 (le_of_lt ht0)) (by linarith [hposi _ ht])))
  -- the points where short segments leave
  have hexit : ∀ t, γ t ∈ interior R → ∃ s ∈ Icc 0 (l (γ t - p) / l (x₁ - p)),
      γ t - s • (x₁ - p) ∈ frontier R := fun t ht => by
    set S := l (γ t - p) / l (x₁ - p)
    have hS : 0 ≤ S := div_nonneg (by rw [map_sub]; linarith [hposi _ ht]) hlk.le
    set seg : Set E := (fun s => γ t - s • (x₁ - p)) '' Icc 0 S
    have hsegc : IsPreconnected seg :=
      isPreconnected_Icc.image _
        (by fun_prop : Continuous fun s : ℝ => γ t - s • (x₁ - p)).continuousOn
    have hout : γ t - S • (x₁ - p) ∉ interior R := fun hi => by
      have := hposi _ hi
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hlk.ne', map_sub] at this
      linarith
    obtain ⟨y, ⟨s, hs, rfl⟩, hy⟩ : (seg ∩ frontier (interior R)).Nonempty := by
      by_contra hno
      have hdis : seg ⊆ interior R ∪ (closure (interior R))ᶜ := fun y hy => by
        by_cases hc : y ∈ closure (interior R)
        · left
          by_contra hi
          exact hno ⟨y, hy, hc, by rwa [interior_interior]⟩
        · exact Or.inr hc
      have hall := hsegc.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) hdis ⟨γ t, ⟨0, ⟨le_rfl, hS⟩, by simp⟩, ht⟩
      exact hout (hall ⟨S, ⟨hS, le_rfl⟩, rfl⟩)
    exact ⟨s, hs, frontier_interior_subset hy⟩
  choose! s hs hsf using hexit
  refine hv (mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t => t⁻¹)
    (fun t => γ t - s t • (x₁ - p) - p) ?_ ?_ ?_)
  rotate_left 1
  · filter_upwards [hin] with t ht
    simpa using hsf t ht
  · have hs0 : Tendsto (fun t => t⁻¹ * s t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine squeeze_zero' (g := fun t => l (t⁻¹ • (γ t - p)) / l (x₁ - p)) ?_ ?_ ?_
      · filter_upwards [hin, self_mem_nhdsWithin] with t ht ht0
        exact mul_nonneg (inv_nonneg.2 (le_of_lt ht0)) (hs t ht).1
      · filter_upwards [hin, self_mem_nhdsWithin] with t ht ht0
        rw [map_smul, smul_eq_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hs t ht).2 (inv_nonneg.2 (le_of_lt ht0))
      · simpa [hlv] using hlq.div_const (l (x₁ - p))
    have hlim := hslope.sub (hs0.smul_const (x₁ - p))
    rw [zero_smul, sub_zero] at hlim
    refine hlim.congr fun t => ?_
    rw [← smul_smul, ← smul_sub]
    congr 1
    abel
  · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hs0 : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine squeeze_zero' (g := fun t => l (γ t - p) / l (x₁ - p)) ?_ ?_ ?_
      · filter_upwards [hin] with t ht using (hs t ht).1
      · filter_upwards [hin] with t ht using (hs t ht).2
      · have hc : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 p) :=
          h0 ▸ (hγ.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto
        have h1 := ((l.continuous.tendsto _).comp (hc.sub_const p)).div_const (l (x₁ - p))
        simp only [sub_self, map_zero, zero_div] at h1
        exact h1
    have hc : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 p) :=
      h0 ▸ (hγ.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto
    have h2 := (hc.sub (hs0.smul_const (x₁ - p))).sub_const p
    simpa using h2

end Canon
