/-
The strands of a relative band germ over a disc of a chart of the surface.
-/
import Canon.Lemmas.Skein.RelFibred.ShadowLocal
import Canon.Lemmas.Skein.Wall.WallSard

/-!
# The strands of a relative band germ over a disc

Let `p : W → F` be fibred over a surface with boundary, let `e` be the base chart of a fibre
chart and let a relative band germ have regular shadows, the ends of its arcs lying outside the
domain of `e`.  This file shows that for a suitable radius `ρ₁` between two given radii the
shadows of the centre lines meet the disc of radius `ρ₁` of the chart in finitely many
**strands**: intervals of parameters with their shadows inside the disc which enter and leave it
transversally, at pairwise different points of its boundary circle, together with the closed
curves which lie over the disc altogether.

## Main results

* `Skein.RelFibred.exists_strands_of_regular_level`: the sublevel sets of finitely many
  functions on the line, periodic or living on the unit interval, at a regular level are
  finitely many intervals up to the periods.
* `Skein.RelFibred.IsRelBandGerm.eventually_eq_of_proj_eq`: double points of the shadows of a
  relative band germ with regular shadows are isolated.
* `Skein.RelFibred.IsRelBandGerm.finite_shadow_doublePoints`: two centre lines of a relative
  band germ with regular shadows have finitely many double points of their shadows over a disc.
* `Skein.RelFibred.IsRelBandGerm.exists_regular_radius`: between two radii there is a radius
  whose circle meets the shadows transversally and off the double points.
* `Skein.RelFibred.exists_strands`: the strands over the disc of such a radius.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred MeasureTheory

/-! ### Open sets of the line -/

/-- Going back from a point of an open set of the line towards a point outside it, one leaves
the set at a last point. -/
theorem exists_lt_notMem_Ioc_subset {U : Set ℝ} (hU : IsOpen U) {σ t : ℝ} (hσ : σ ∈ U)
    (hts : t < σ) (ht : t ∉ U) : ∃ α, t ≤ α ∧ α < σ ∧ α ∉ U ∧ Ioc α σ ⊆ U := by
  have hSc : IsClosed (Uᶜ ∩ Iic σ) := hU.isClosed_compl.inter isClosed_Iic
  have hSb : BddAbove (Uᶜ ∩ Iic σ) := ⟨σ, fun s hs => hs.2⟩
  have hmem : sSup (Uᶜ ∩ Iic σ) ∈ Uᶜ ∩ Iic σ := hSc.csSup_mem ⟨t, ht, hts.le⟩ hSb
  refine ⟨sSup (Uᶜ ∩ Iic σ), le_csSup hSb ⟨ht, hts.le⟩,
    lt_of_le_of_ne hmem.2 fun h => hmem.1 (by rw [h]; exact hσ), hmem.1, fun s hs => ?_⟩
  by_contra hsU
  exact absurd (le_csSup hSb ⟨hsU, hs.2⟩) (not_le.2 hs.1)

/-- Going on from a point outside an open set of the line, to the right of which the set begins,
towards a later point outside it, one leaves the set at a first point. -/
theorem exists_gt_notMem_Ioo_subset {U : Set ℝ} (hU : IsOpen U) {α t : ℝ} (hαt : α < t)
    (ht : t ∉ U) (hev : ∀ᶠ s in 𝓝[>] α, s ∈ U) :
    ∃ β, α < β ∧ β ≤ t ∧ β ∉ U ∧ Ioo α β ⊆ U := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hSc : IsClosed (Uᶜ ∩ Ici u) := hU.isClosed_compl.inter isClosed_Ici
  have hSb : BddBelow (Uᶜ ∩ Ici u) := ⟨u, fun s hs => hs.2⟩
  have htS : t ∈ Uᶜ ∩ Ici u := ⟨ht, le_of_not_gt fun h => ht (hsub ⟨hαt, h⟩)⟩
  have hmem : sInf (Uᶜ ∩ Ici u) ∈ Uᶜ ∩ Ici u := hSc.csInf_mem ⟨t, htS⟩ hSb
  refine ⟨sInf (Uᶜ ∩ Ici u), lt_of_lt_of_le hu hmem.2, csInf_le hSb htS, hmem.1, fun s hs => ?_⟩
  by_contra hsU
  have hsu : u ≤ s := le_of_not_gt fun h => hsU (hsub ⟨hs.1, h⟩)
  exact absurd (csInf_le hSb ⟨hsU, hsu⟩) (not_le.2 hs.2)

/-- Two intervals of an open set of the line with end points outside it which have a common
point, end points included, are the same interval or follow each other. -/
theorem eq_or_eq_of_Ioo_subset {U : Set ℝ} {a b a' b' σ : ℝ} (ha : a ∉ U) (hb : b ∉ U)
    (hab : Ioo a b ⊆ U) (ha' : a' ∉ U) (hb' : b' ∉ U) (hab' : Ioo a' b' ⊆ U)
    (hσ : σ ∈ Icc a b) (hσ' : σ ∈ Icc a' b') : (a = a' ∧ b = b') ∨ b = a' ∨ b' = a := by
  by_cases h1 : a = a'
  · subst h1
    rcases lt_trichotomy b b' with h | h | h
    · rcases eq_or_lt_of_le (hσ.1.trans hσ.2) with h2 | h2
      · exact Or.inr (Or.inl h2.symm)
      · exact absurd (hab' ⟨h2, h⟩) hb
    · exact Or.inl ⟨rfl, h⟩
    · rcases eq_or_lt_of_le (hσ'.1.trans hσ'.2) with h2 | h2
      · exact Or.inr (Or.inr h2.symm)
      · exact absurd (hab ⟨h2, h⟩) hb'
  · right
    by_contra hcon
    rw [not_or] at hcon
    rcases lt_or_gt_of_ne h1 with h | h
    · -- `a < a'`: the point `a'` is not in `(a, b)`, so `b ≤ a'`
      have h2 : b ≤ a' := le_of_not_gt fun h3 => ha' (hab ⟨h, h3⟩)
      exact hcon.1 (le_antisymm h2 (hσ'.1.trans hσ.2))
    · have h2 : b' ≤ a := le_of_not_gt fun h3 => ha (hab' ⟨h, h3⟩)
      exact hcon.2 (le_antisymm h2 (hσ.1.trans hσ'.2))

/-! ### Strands of a sublevel set -/

/-- **The strands of a regular sublevel set.**  Let `g y`, `y : Fin N`, be functions on open
sets `O y` of the line, periodic of period `1` if the flag `per y` is set and living on the
open unit interval otherwise, and let `c` be a regular level of all of them such that the
points below the level do not accumulate outside the sets `{g y ≤ c}`.  Then the sets
`{g y < c}` are, up to the periods, finitely many intervals `(α κ, β κ)` of length less than
`1`, at whose ends `g` has the value `c` with negative, respectively positive, derivative;
the closed intervals are pairwise disjoint up to the periods; only a periodic function which
is below the level everywhere has no such intervals. -/
theorem exists_strands_of_regular_level {N : ℕ} {per : Fin N → Bool} {O : Fin N → Set ℝ}
    {g : Fin N → ℝ → ℝ} {c : ℝ} (hO : ∀ y, IsOpen (O y))
    (hg : ∀ y, ∀ σ ∈ O y, DifferentiableAt ℝ (g y) σ)
    (hcl : ∀ y, closure {σ | σ ∈ O y ∧ g y σ < c} ⊆ {σ | σ ∈ O y ∧ g y σ ≤ c})
    (hreg : ∀ y, ∀ σ ∈ O y, g y σ = c → deriv (g y) σ ≠ 0)
    (hper : ∀ y, per y = true → ∀ σ, (σ + 1 ∈ O y ↔ σ ∈ O y) ∧ g y (σ + 1) = g y σ)
    (harc : ∀ y, per y = false → O y ⊆ Ioo 0 1) :
    ∃ (K : ℕ) (x : Fin K → Fin N) (α β : Fin K → ℝ),
      (∀ κ, α κ < β κ ∧ β κ < α κ + 1 ∧ (per (x κ) = false → 0 < α κ ∧ β κ < 1)) ∧
      (∀ κ, ∀ σ ∈ Ioo (α κ) (β κ), σ ∈ O (x κ) ∧ g (x κ) σ < c) ∧
      (∀ κ, α κ ∈ O (x κ) ∧ g (x κ) (α κ) = c ∧ deriv (g (x κ)) (α κ) < 0) ∧
      (∀ κ, β κ ∈ O (x κ) ∧ g (x κ) (β κ) = c ∧ 0 < deriv (g (x κ)) (β κ)) ∧
      (∀ κ κ', ∀ σ ∈ Icc (α κ) (β κ), ∀ σ' ∈ Icc (α κ') (β κ'),
        SameParam per (x κ) (x κ') σ σ' → κ = κ') ∧
      ∀ y, ∀ σ ∈ O y, g y σ < c →
        (per y = true ∧ ∀ σ', σ' ∈ O y ∧ g y σ' < c) ∨
          ∃ κ, x κ = y ∧ ∃ z : ℤ, σ + z ∈ Ioo (α κ) (β κ) := by
  classical
  set U : Fin N → Set ℝ := fun y => {σ | σ ∈ O y ∧ g y σ < c} with hUdef
  have hUo : ∀ y, IsOpen (U y) := fun y => by
    have hc : ContinuousOn (g y) (O y) := fun σ hσ =>
      (hg y σ hσ).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage (hO y) isOpen_Iio
  -- the points of the closure of a sublevel set outside it are points of the level
  have hfr : ∀ y σ, σ ∈ closure (U y) → σ ∉ U y → σ ∈ O y ∧ g y σ = c := fun y σ h1 h2 => by
    have h3 := hcl y h1
    exact ⟨h3.1, le_antisymm h3.2 (not_lt.1 fun h => h2 ⟨h3.1, h⟩)⟩
  -- translations by the periods
  have hshift : ∀ y (k : ℤ), (per y = false → k = 0) → ∀ t : ℝ,
      ((t + (k : ℝ) ∈ O y ↔ t ∈ O y) ∧ g y (t + k) = g y t) ∧
        deriv (g y) (t + k) = deriv (g y) t := by
    intro y k hk
    cases hy : per y
    · obtain rfl := hk hy
      intro t
      simp
    · have h1 : Function.Periodic (g y) 1 := fun σ => (hper y hy σ).2
      have h2 : Function.Periodic (fun σ => σ ∈ O y) 1 := fun σ => propext (hper y hy σ).1
      have h3 : ∀ t, g y (t + k) = g y t := fun t => by simpa using h1.int_mul k t
      intro t
      refine ⟨⟨?_, h3 t⟩, ?_⟩
      · have h4 := h2.int_mul k t
        simp only [mul_one] at h4
        rw [h4]
      · have h5 : (fun t => g y (t + k)) = g y := funext h3
        have h6 := deriv_comp_add_const (f := g y) (a := (k : ℝ)) (x := t)
        rw [h5] at h6
        exact h6.symm
  -- the slopes at the points of the level
  have hslope : ∀ y σ, σ ∈ O y → Tendsto (slope (g y) σ) (𝓝[≠] σ) (𝓝 (deriv (g y) σ)) :=
    fun y σ hσ => hasDerivAt_iff_tendsto_slope.1 (hg y σ hσ).hasDerivAt
  have hS1 : ∀ y σ, σ ∈ O y → g y σ = c → deriv (g y) σ < 0 → ∀ᶠ t in 𝓝[>] σ, t ∈ U y := by
    intro y σ hσ hc hd
    have h1 : ∀ᶠ t in 𝓝[>] σ, slope (g y) σ t < 0 :=
      ((hslope y σ hσ).mono_left (nhdsGT_le_nhdsNE σ)).eventually_lt_const hd
    have h2 : ∀ᶠ t in 𝓝[>] σ, t ∈ O y := nhdsWithin_le_nhds ((hO y).mem_nhds hσ)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with t ht htO hlt
    exact ⟨htO, hc ▸ (slope_neg_iff_of_le (le_of_lt hlt)).1 ht⟩
  have hS2 : ∀ y σ, σ ∈ O y → g y σ = c → 0 < deriv (g y) σ → ∀ᶠ t in 𝓝[>] σ, t ∉ U y := by
    intro y σ hσ hc hd
    have h1 : ∀ᶠ t in 𝓝[>] σ, 0 < slope (g y) σ t :=
      ((hslope y σ hσ).mono_left (nhdsGT_le_nhdsNE σ)).eventually_const_lt hd
    filter_upwards [h1, self_mem_nhdsWithin] with t ht hlt htU
    have h3 : g y σ < g y t := (slope_pos_iff_of_le (le_of_lt hlt)).1 ht
    rw [hc] at h3
    exact lt_irrefl _ (h3.trans htU.2)
  have hS3 : ∀ y σ, σ ∈ O y → g y σ = c → deriv (g y) σ < 0 → ∀ᶠ t in 𝓝[<] σ, t ∉ U y := by
    intro y σ hσ hc hd
    have h1 : ∀ᶠ t in 𝓝[<] σ, slope (g y) σ t < 0 :=
      ((hslope y σ hσ).mono_left (nhdsLT_le_nhdsNE σ)).eventually_lt_const hd
    filter_upwards [h1, self_mem_nhdsWithin] with t ht hlt htU
    rw [slope_comm] at ht
    have h3 : g y σ < g y t := (slope_neg_iff_of_le (le_of_lt hlt)).1 ht
    rw [hc] at h3
    exact lt_irrefl _ (h3.trans htU.2)
  have hS4 : ∀ y σ, σ ∈ O y → g y σ = c → ∀ᶠ t in 𝓝[≠] σ, g y t ≠ c := by
    intro y σ hσ hc
    filter_upwards [(hslope y σ hσ).eventually_ne (hreg y σ hσ hc)] with t ht htc
    exact ht (slope_eq_zero_iff.2 (hc.trans htc.symm))
  -- the entry points in the unit interval are finite in number
  have hfin : ∀ y,
      {σ | σ ∈ Icc (0 : ℝ) 1 ∧ σ ∈ O y ∧ g y σ = c ∧ deriv (g y) σ < 0}.Finite := by
    intro y
    by_contra hinf
    obtain ⟨σ₀, -, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
      fun σ hσ => hσ.1
    rw [accPt_iff_frequently] at hacc
    have h1 : σ₀ ∈ closure (U y) := by
      have h0 : σ₀ ∈ closure {σ | σ ∈ O y ∧ g y σ = c ∧ deriv (g y) σ < 0} :=
        mem_closure_iff_frequently.2 (hacc.mono fun t ht => ht.2.2)
      refine closure_minimal (fun σ hσ => ?_) isClosed_closure h0
      exact mem_closure_iff_frequently.2
        ((hS1 y σ hσ.1 hσ.2.1 hσ.2.2).frequently.filter_mono nhdsWithin_le_nhds)
    have h2 := hcl y h1
    have h3 : g y σ₀ = c := by
      by_contra hne
      have h4 : ∀ᶠ t in 𝓝 σ₀, g y t < c :=
        (hg y σ₀ h2.1).continuousAt.eventually (Iio_mem_nhds (lt_of_le_of_ne h2.2 hne))
      obtain ⟨t, ht1, ht2⟩ := (hacc.and_eventually h4).exists
      exact absurd ht1.2.2.2.1 (ne_of_lt ht2)
    have h5 := hS4 y σ₀ h2.1 h3
    rw [eventually_nhdsWithin_iff] at h5
    obtain ⟨t, ht1, ht2⟩ := (hacc.and_eventually h5).exists
    exact ht2 ht1.1 ht1.2.2.2.1
  -- the entry points, one for every period
  set T : Set (Fin N × ℝ) := {q | q.2 ∈ Ico (0 : ℝ) 1 ∧ q.2 ∈ O q.1 ∧ g q.1 q.2 = c ∧
    deriv (g q.1) q.2 < 0} with hT
  have hTfin : T.Finite := by
    have hsub : T ⊆ ⋃ y, (fun σ => (y, σ)) ''
        {σ | σ ∈ Icc (0 : ℝ) 1 ∧ σ ∈ O y ∧ g y σ = c ∧ deriv (g y) σ < 0} := by
      rintro ⟨y, σ⟩ hq
      exact mem_iUnion.2 ⟨y, σ, ⟨Ico_subset_Icc_self hq.1, hq.2⟩, rfl⟩
    exact (finite_iUnion fun y => (hfin y).image _).subset hsub
  -- the exit points
  have hexit : ∀ q ∈ T, ∃ β, q.2 < β ∧ β ≤ q.2 + 1 ∧ (per q.1 = false → β ≤ 1) ∧
      β ∉ U q.1 ∧ Ioo q.2 β ⊆ U q.1 := by
    rintro ⟨y, σ⟩ ⟨h01, hσO, hσc, hσd⟩
    have hev := hS1 y σ hσO hσc hσd
    cases hy : per y
    · have h1 : (1 : ℝ) ∉ U y := fun h => lt_irrefl (1 : ℝ) (harc y hy h.1).2
      obtain ⟨β, h2, h3, h4, h5⟩ := exists_gt_notMem_Ioo_subset (hUo y) h01.2 h1 hev
      exact ⟨β, h2, by linarith [h01.1], fun _ => h3, h4, h5⟩
    · have h1 : σ + 1 ∉ U y := fun h => by
        have h6 := h.2
        rw [(hper y hy σ).2, hσc] at h6
        exact lt_irrefl _ h6
      obtain ⟨β, h2, h3, h4, h5⟩ := exists_gt_notMem_Ioo_subset (hUo y) (lt_add_one σ) h1 hev
      exact ⟨β, h2, h3, fun h => by simp at h, h4, h5⟩
  choose! βf hβf using hexit
  have hprop : ∀ q ∈ T, βf q ∈ O q.1 ∧ g q.1 (βf q) = c ∧ 0 < deriv (g q.1) (βf q) ∧
      βf q < q.2 + 1 ∧ (per q.1 = false → 0 < q.2 ∧ βf q < 1) := by
    intro q hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hβf q hq
    have h6 : βf q ∈ closure (U q.1) :=
      closure_mono h5 (by rw [closure_Ioo (ne_of_lt h1)]; exact ⟨h1.le, le_rfl⟩)
    obtain ⟨h7, h8⟩ := hfr q.1 (βf q) h6 h4
    have h9 : 0 < deriv (g q.1) (βf q) := by
      by_contra hcon
      have h10 : deriv (g q.1) (βf q) < 0 := lt_of_le_of_ne (not_lt.1 hcon) (hreg q.1 _ h7 h8)
      obtain ⟨t, ht1, ht2⟩ := ((hS3 q.1 (βf q) h7 h8 h10).and (Ioo_mem_nhdsLT h1)).exists
      exact ht1 (h5 ht2)
    refine ⟨h7, h8, h9, ?_, fun hy => ⟨(harc q.1 hy hq.2.1).1, (harc q.1 hy h7).2⟩⟩
    cases hy : per q.1
    · linarith [(harc q.1 hy h7).2, hq.1.1]
    · refine lt_of_le_of_ne h2 fun h => ?_
      have h11 := (hshift q.1 1 (fun h' => by simp [hy] at h') q.2).2
      rw [Int.cast_one, ← h] at h11
      linarith [hq.2.2.2]
  -- the enumeration
  have : Finite T := hTfin.to_subtype
  obtain ⟨K, ⟨en⟩⟩ := Finite.exists_equiv_fin T
  refine ⟨K, fun κ => (en.symm κ).1.1, fun κ => (en.symm κ).1.2, fun κ => βf (en.symm κ).1,
    fun κ => ?_, fun κ σ hσ => ?_, fun κ => ?_, fun κ => ?_, fun κ κ' σ hσ σ' hσ' hsame => ?_,
    fun y σ hσO hσc => ?_⟩
  · exact ⟨(hβf _ (en.symm κ).2).1, (hprop _ (en.symm κ).2).2.2.2.1,
      (hprop _ (en.symm κ).2).2.2.2.2⟩
  · exact (hβf _ (en.symm κ).2).2.2.2.2 hσ
  · exact (en.symm κ).2.2
  · exact ⟨(hprop _ (en.symm κ).2).1, (hprop _ (en.symm κ).2).2.1, (hprop _ (en.symm κ).2).2.2.1⟩
  · -- two strands with a common point, up to the periods
    set q := (en.symm κ).1 with hq
    set q' := (en.symm κ').1 with hq'
    have hqT : q ∈ T := (en.symm κ).2
    have hqT' : q' ∈ T := (en.symm κ').2
    obtain ⟨hxy, hk⟩ := hsame
    have hq1 : q'.1 = q.1 := hxy.symm
    have hk' : ∃ k : ℤ, σ' = σ + k ∧ (per q.1 = false → k = 0) := by
      rcases hk with rfl | ⟨hy, k, rfl⟩
      · exact ⟨0, by simp, fun _ => rfl⟩
      · exact ⟨k, rfl, fun h => by rw [hy] at h; exact absurd h (by simp)⟩
    obtain ⟨k, rfl, hk0⟩ := hk'
    have hs := hshift q.1 k hk0
    obtain ⟨-, -, -, a4, a5⟩ := hβf q hqT
    obtain ⟨-, -, -, b4, b5⟩ := hβf q' hqT'
    have pa := (hprop q hqT).2.2.1
    have pb := (hprop q' hqT').2.2.1
    have hUs : ∀ t : ℝ, t + k ∈ U q.1 ↔ t ∈ U q.1 := fun t => by
      change (t + k ∈ O q.1 ∧ g q.1 (t + k) < c) ↔ (t ∈ O q.1 ∧ g q.1 t < c)
      rw [(hs t).1.1, (hs t).1.2]
    have c0 : q.2 ∉ U q.1 := fun h => (ne_of_lt h.2) hqT.2.2.1
    have c1 : q'.2 - k ∉ U q.1 := fun h => by
      have h1 := (hUs (q'.2 - k)).2 h
      rw [sub_add_cancel, ← hq1] at h1
      exact (ne_of_lt h1.2) hqT'.2.2.1
    have c2 : βf q' - k ∉ U q.1 := fun h => by
      have h1 := (hUs (βf q' - k)).2 h
      rw [sub_add_cancel, ← hq1] at h1
      exact b4 h1
    have c3 : Ioo (q'.2 - k) (βf q' - k) ⊆ U q.1 := fun t ht => by
      have h1 : t + k ∈ U q'.1 := b5 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hq1] at h1
      exact (hUs t).1 h1
    have c4 : σ ∈ Icc (q'.2 - k) (βf q' - k) := ⟨by linarith [hσ'.1], by linarith [hσ'.2]⟩
    rcases eq_or_eq_of_Ioo_subset c0 a4 a5 c1 c2 c3 hσ c4 with ⟨h1, -⟩ | h1 | h1
    · have h2 : k = 0 := by
        have h3 : (-1 : ℝ) < k := by linarith [hqT.1.1, hqT.1.2, hqT'.1.1, hqT'.1.2]
        have h4 : (k : ℝ) < 1 := by linarith [hqT.1.1, hqT.1.2, hqT'.1.1, hqT'.1.2]
        have h5 : (-1 : ℤ) < k := by exact_mod_cast h3
        have h6 : k < 1 := by exact_mod_cast h4
        omega
      subst h2
      have h7 : q = q' := Prod.ext hxy (by simpa using h1)
      exact en.symm.injective (Subtype.ext h7)
    · exfalso
      have h2 := (hs (q'.2 - k)).2
      rw [sub_add_cancel, ← h1] at h2
      have h3 : deriv (g q.1) q'.2 < 0 := by rw [← hq1]; exact hqT'.2.2.2
      linarith
    · exfalso
      have h2 := (hs (βf q' - k)).2
      rw [sub_add_cancel, h1] at h2
      have h3 : 0 < deriv (g q.1) (βf q') := by rw [← hq1]; exact pb
      linarith [hqT.2.2.2]
  · -- every point below the level lies on a strand
    by_cases hall : per y = true ∧ ∀ σ', σ' ∈ O y ∧ g y σ' < c
    · exact Or.inl hall
    right
    have hσU : σ ∈ U y := ⟨hσO, hσc⟩
    have h1 : ∃ t, t < σ ∧ t ∉ U y := by
      cases hy : per y
      · exact ⟨0, (harc y hy hσO).1, fun h => lt_irrefl (0 : ℝ) (harc y hy h.1).1⟩
      · rw [hy] at hall
        simp only [true_and, not_forall] at hall
        obtain ⟨σ', hσ'⟩ := hall
        have h2 : σ' + (⌊σ - σ'⌋ : ℤ) ∉ U y := fun h => by
          have h3 := (hshift y ⌊σ - σ'⌋ (fun h' => by simp [hy] at h') σ').1
          exact hσ' ⟨h3.1.1 h.1, h3.2 ▸ h.2⟩
        have h4 : σ' + (⌊σ - σ'⌋ : ℤ) ≤ σ := by linarith [Int.floor_le (σ - σ')]
        exact ⟨_, lt_of_le_of_ne h4 fun h => h2 (by rw [h]; exact hσU), h2⟩
    obtain ⟨t, hts, ht⟩ := h1
    obtain ⟨α, -, hασ, hαU, hαsub⟩ := exists_lt_notMem_Ioc_subset (hUo y) hσU hts ht
    have h2 : α ∈ closure (U y) :=
      closure_mono hαsub (by rw [closure_Ioc (ne_of_lt hασ)]; exact ⟨le_rfl, hασ.le⟩)
    obtain ⟨h3, h4⟩ := hfr y α h2 hαU
    have h5 : deriv (g y) α < 0 := by
      by_contra hcon
      have h6 : 0 < deriv (g y) α :=
        lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm (hreg y α h3 h4))
      obtain ⟨t, ht1, ht2⟩ := ((hS2 y α h3 h4 h6).and (Ioc_mem_nhdsGT hασ)).exists
      exact ht1 (hαsub ht2)
    obtain ⟨z, hz0, hz1⟩ : ∃ z : ℤ, (per y = false → z = 0) ∧ α + z ∈ Ico (0 : ℝ) 1 := by
      cases hy : per y
      · exact ⟨0, fun _ => rfl, by simpa using Ioo_subset_Ico_self (harc y hy h3)⟩
      · refine ⟨-⌊α⌋, fun h => by simp at h, ?_⟩
        have h6 : α + ((-⌊α⌋ : ℤ) : ℝ) = Int.fract α := by
          rw [Int.fract]
          push_cast
          ring
        rw [h6]
        exact ⟨Int.fract_nonneg α, Int.fract_lt_one α⟩
    have hs := hshift y z hz0
    have hqT : ((y, α + z) : Fin N × ℝ) ∈ T :=
      ⟨hz1, (hs α).1.1.2 h3, (hs α).1.2.trans h4, by rw [(hs α).2]; exact h5⟩
    refine ⟨en ⟨(y, α + z), hqT⟩, by simp, z, ?_⟩
    simp only [Equiv.symm_apply_apply]
    obtain ⟨b1, -, -, b4, -⟩ := hβf _ hqT
    refine ⟨by linarith, ?_⟩
    by_contra hcon
    have h7 : βf (y, α + z) - z ∈ Ioc α σ := ⟨by linarith, by linarith [not_lt.1 hcon]⟩
    have h8 := hαsub h7
    have h9 := (hs (βf (y, α + z) - z)).1
    rw [sub_add_cancel] at h9
    exact b4 ⟨h9.1.2 h8.1, by rw [h9.2]; exact h8.2⟩


/-! ### Parameters which differ by a period -/

section SameParam

variable {N : ℕ} {per : Fin N → Bool} {x y : Fin N} {σ σ' : ℝ}

/-- A parameter of a curve names the same point as its translates by the periods. -/
theorem sameParam_self_add_intCast {k : ℤ} (hk : per x = false → k = 0) (σ : ℝ) :
    SameParam per x x σ (σ + k) := by
  cases hx : per x
  · obtain rfl := hk hx
    exact ⟨rfl, Or.inl (by simp)⟩
  · exact ⟨rfl, Or.inr ⟨hx, k, rfl⟩⟩

/-- Two parameters which name the same point differ by a period. -/
theorem SameParam.exists_intCast (h : SameParam per x y σ σ') :
    ∃ k : ℤ, σ' = σ + k ∧ (per x = false → k = 0) := by
  obtain ⟨-, rfl | ⟨hx, k, rfl⟩⟩ := h
  · exact ⟨0, by simp, fun _ => rfl⟩
  · exact ⟨k, rfl, fun h => by simp [hx] at h⟩

/-- Two parameters which name the same point and are less than a period apart are equal. -/
theorem SameParam.eq_of_abs_sub_lt_one (h : SameParam per x y σ σ') (hlt : |σ' - σ| < 1) :
    σ' = σ := by
  obtain ⟨k, rfl, -⟩ := h.exists_intCast
  have h1 : |(k : ℝ)| < 1 := by simpa using hlt
  have h2 : |k| < 1 := by exact_mod_cast h1
  simp [Int.abs_lt_one_iff.1 h2]

end SameParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}
  {δ : ℝ} {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-! ### The shadows over the domain of a chart -/

namespace IsRelBandGerm

omit [TopologicalSpace W] [T2Space F] in
/-- If the shadows of the ends of the arcs lie outside the domain of a chart of the surface,
every parameter of a centre line with shadow in this domain lies in the interior of its
window. -/
theorem window_mem_nhds_of_proj_mem_source
    (hend : ∀ j, p (a j (0, 0)) ∉ e.source ∧ p (a j (1, 0)) ∉ e.source) {y : Fin (n + m)}
    {σ : ℝ} (hσ : σ ∈ window (relPer n m) y) (hs : p (relGerm b a y (σ, 0)) ∈ e.source) :
    window (relPer n m) y ∈ 𝓝 σ := by
  by_contra hcon
  obtain ⟨hy, h01⟩ := eq_zero_or_eq_one_of_window_notMem_nhds hσ hcon
  induction y using Fin.addCases with
  | left i => simp at hy
  | right j =>
    rw [relGerm_natAdd] at hs
    rcases h01 with rfl | rfl
    · exact (hend j).1 hs
    · exact (hend j).2 hs

omit [T2Space F] in
/-- The shadow of a centre line of a relative band germ, read in the base chart of a fibre
chart, is smooth at the parameters in the interior of its window whose shadow lies in the
domain of the chart. -/
theorem contDiffAt_shadow (hba : IsRelBandGerm I s χ δ b a) (hψ : IsFibreChart o p e ψ)
    {y : Fin (n + m)} {σ : ℝ} (hσ : window (relPer n m) y ∈ 𝓝 σ)
    (hs : p (relGerm b a y (σ, 0)) ∈ e.source) :
    ContDiffAt ℝ ∞ (fun t => e (p (relGerm b a y (t, 0)))) σ :=
  (hψ.eventually_contDiffAt_comp (hba.eventually_contMDiffAt_core hσ)
    (hψ.mem_range _ (hba.isInteriorPoint_relGerm hσ) hs)).self_of_nhds

omit [T2Space F] in
/-- **Double points are isolated.**  Let two parameters in the interior of their windows have
the same shadow, in the domain of the base chart of a fibre chart, and let the shadows of the
centre lines be regular.  Then every pair of parameters near the given one which are different
parameter points with the same shadow is the given pair. -/
theorem eventually_eq_of_proj_eq (hba : IsRelBandGerm I s χ δ b a) (hψ : IsFibreChart o p e ψ)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    {y y' : Fin (n + m)} {w₀ : ℝ × ℝ} (hn : window (relPer n m) y ∈ 𝓝 w₀.1)
    (hn' : window (relPer n m) y' ∈ 𝓝 w₀.2) (hs : p (relGerm b a y (w₀.1, 0)) ∈ e.source)
    (heq : p (relGerm b a y (w₀.1, 0)) = p (relGerm b a y' (w₀.2, 0))) :
    ∀ᶠ w in 𝓝 w₀, p (relGerm b a y (w.1, 0)) = p (relGerm b a y' (w.2, 0)) →
      ¬ SameParam (relPer n m) y y' w.1 w.2 → w = w₀ := by
  have hd := hba.contDiffAt_shadow hψ hn hs
  have hd' := hba.contDiffAt_shadow hψ hn' (heq ▸ hs)
  by_cases hsame : SameParam (relPer n m) y y' w₀.1 w₀.2
  · -- near a pair of equal parameter points the shadow is injective
    obtain ⟨k, hk, hk0⟩ := hsame.exists_intCast
    obtain rfl : y = y' := hsame.1
    have hev := eventually_eq_of_hasStrictDerivAt (hd.hasStrictDerivAt (by simp))
      (hreg.1 e ψ hψ y w₀.1 (mem_of_mem_nhds hn) (mem_univ _) hs)
    have hcont : Tendsto (fun w : ℝ × ℝ => (w.1, w.2 - k)) (𝓝 w₀) (𝓝 (w₀.1, w₀.1)) := by
      have h1 : (w₀.1, w₀.1) = (w₀.1, w₀.2 - k) := by rw [hk]; simp
      rw [h1]
      exact (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousAt
    filter_upwards [hcont.eventually hev] with w hw hww hne
    exfalso
    apply hne
    have h2 := hba.relGerm_add_of_sameParam (sameParam_self_add_intCast hk0 (w.2 - k)) 0 0
    simp only [sub_add_cancel, add_zero] at h2
    have h3 : w.1 = w.2 - k := hw (by rw [hww, h2])
    have h4 := sameParam_self_add_intCast (per := relPer n m) hk0 w.1
    rwa [h3, sub_add_cancel, ← h3] at h4
  · -- near a pair of different parameter points the shadows cross once
    filter_upwards [eventually_eq_of_linearIndependent_deriv
      (hd.differentiableAt (by simp)).hasDerivAt (hd'.differentiableAt (by simp)).hasDerivAt
      (hreg.2.1 e ψ hψ y y' w₀.1 (mem_of_mem_nhds hn) w₀.2 (mem_of_mem_nhds hn') (mem_univ _)
        hs heq hsame)] with w hw hww _
    exact hw (by rw [hww])

/-- **The double points over a disc are finite in number.**  Let the shadows of the centre
lines of a relative band germ be regular and let the shadows of the ends of the arcs lie
outside the domain of the base chart `e` of a fibre chart.  Then two centre lines have only
finitely many pairs of parameters in the unit interval which are different parameter points
with the same shadow over the closed disc of radius `r` of the chart. -/
theorem finite_shadow_doublePoints (hba : IsRelBandGerm I s χ δ b a) (hpc : Continuous p)
    (hψ : IsFibreChart o p e ψ)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    (hend : ∀ j, p (a j (0, 0)) ∉ e.source ∧ p (a j (1, 0)) ∉ e.source) (r : ℝ)
    (y y' : Fin (n + m)) :
    {w : ℝ × ℝ | w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      p (relGerm b a y (w.1, 0)) = p (relGerm b a y' (w.2, 0)) ∧
      p (relGerm b a y (w.1, 0)) ∈ e.symm '' Metric.closedBall 0 r ∧
      ¬ SameParam (relPer n m) y y' w.1 w.2}.Finite := by
  by_contra hinf
  obtain ⟨w₀, -, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_Icc.prod isCompact_Icc) fun w hw => hw.1
  rw [accPt_iff_frequently] at hacc
  -- the accumulation point is a pair of parameters with the same shadow over the disc
  have hcy : ContinuousOn (fun w : ℝ × ℝ => p (relGerm b a y (w.1, 0)))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (hpc.comp_continuousOn ((hba.continuousOn_core y).mono (Icc_subset_window _ _))).comp
      continuousOn_fst fun w hw => hw.1
  have hcy' : ContinuousOn (fun w : ℝ × ℝ => p (relGerm b a y' (w.2, 0)))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (hpc.comp_continuousOn ((hba.continuousOn_core y').mono (Icc_subset_window _ _))).comp
      continuousOn_snd fun w hw => hw.2
  have hC : IsClosed (e.symm '' Metric.closedBall 0 r) :=
    (hψ.isCompact_symm_image (isCompact_closedBall 0 r)).isClosed
  have hlim : w₀ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩
      (fun w : ℝ × ℝ => (p (relGerm b a y (w.1, 0)), p (relGerm b a y' (w.2, 0)))) ⁻¹'
        (diagonal F ∩ (e.symm '' Metric.closedBall 0 r) ×ˢ univ) :=
    Filter.Frequently.mem_of_closed
      (hacc.mono fun w hw => ⟨hw.2.1, hw.2.2.1, hw.2.2.2.1, mem_univ _⟩)
      ((hcy.prodMk hcy').preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
        (isClosed_diagonal.inter (hC.prod isClosed_univ)))
  obtain ⟨hw01, hweq', hwC, -⟩ := hlim
  have hweq : p (relGerm b a y (w₀.1, 0)) = p (relGerm b a y' (w₀.2, 0)) := hweq'
  have hs : p (relGerm b a y (w₀.1, 0)) ∈ e.source := (hψ.mem_symm_image_iff.1 hwC).1
  have hs' : p (relGerm b a y' (w₀.2, 0)) ∈ e.source := hweq ▸ hs
  obtain ⟨w, ⟨hwne, hwD⟩, hw⟩ := (hacc.and_eventually (hba.eventually_eq_of_proj_eq hψ hreg
    (window_mem_nhds_of_proj_mem_source hend (Icc_subset_window _ y hw01.1) hs)
    (window_mem_nhds_of_proj_mem_source hend (Icc_subset_window _ y' hw01.2) hs') hs
    hweq)).exists
  exact hwne (hw hwD.2.1 hwD.2.2.2)

/-- **A regular radius.**  Let the shadows of the centre lines of a relative band germ be
regular and let the shadows of the ends of the arcs lie outside the domain of the base chart
`e` of a fibre chart.  Then between two radii there is a radius `ρ₁` such that the shadows,
read in the chart, meet the circle of radius `ρ₁` about the origin transversally, and such
that no double point of the shadows lies on this circle. -/
theorem exists_regular_radius (hba : IsRelBandGerm I s χ δ b a) (hpc : Continuous p)
    (hψ : IsFibreChart o p e ψ)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    (hend : ∀ j, p (a j (0, 0)) ∉ e.source ∧ p (a j (1, 0)) ∉ e.source) {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < ρ') :
    ∃ ρ₁ ∈ Ioo ρ ρ',
      (∀ y, ∀ σ ∈ window (relPer n m) y, p (relGerm b a y (σ, 0)) ∈ e.source →
        ‖e (p (relGerm b a y (σ, 0)))‖ = ρ₁ →
        deriv (fun σ => ‖e (p (relGerm b a y (σ, 0)))‖ ^ 2) σ ≠ 0) ∧
      ∀ y y', ∀ σ ∈ window (relPer n m) y, ∀ σ' ∈ window (relPer n m) y',
        p (relGerm b a y (σ, 0)) = p (relGerm b a y' (σ', 0)) →
        p (relGerm b a y (σ, 0)) ∈ e.source → ‖e (p (relGerm b a y (σ, 0)))‖ = ρ₁ →
        SameParam (relPer n m) y y' σ σ' := by
  -- almost every level of the squared radius is regular on every centre line
  have hsard : ∀ y, ∀ᵐ w ∂(volume : Measure ℝ),
      ∀ σ ∈ {σ | σ ∈ window (relPer n m) y ∧ p (relGerm b a y (σ, 0)) ∈ e.source},
        ‖e (p (relGerm b a y (σ, 0)))‖ ^ 2 + w * (-1) = 0 →
        deriv (fun t => ‖e (p (relGerm b a y (t, 0)))‖ ^ 2 + w * (-1)) σ ≠ 0 := fun y =>
    Skein.KRel.ae_forall_deriv_add_mul_ne_zero (f := fun _ => (-1 : ℝ))
      (fun σ hσ => ((hba.contDiffAt_shadow hψ
        (window_mem_nhds_of_proj_mem_source hend hσ.1 hσ.2) hσ.2).differentiableAt
          (by simp)).norm_sq ℝ)
      (fun _ _ => differentiableAt_const _) fun _ _ => by norm_num
  -- the squared radii of the double points over the disc of radius `ρ'` are finite in number
  have hV : (⋃ y, ⋃ y', (fun w : ℝ × ℝ => ‖e (p (relGerm b a y (w.1, 0)))‖ ^ 2) ''
      {w : ℝ × ℝ | w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
        p (relGerm b a y (w.1, 0)) = p (relGerm b a y' (w.2, 0)) ∧
        p (relGerm b a y (w.1, 0)) ∈ e.symm '' Metric.closedBall 0 ρ' ∧
        ¬ SameParam (relPer n m) y y' w.1 w.2}).Finite :=
    finite_iUnion fun y => finite_iUnion fun y' =>
      (hba.finite_shadow_doublePoints hpc hψ hreg hend ρ' y y').image _
  obtain ⟨w, ⟨hw1, hw2⟩, hwI⟩ := (Measure.dense_of_ae
    ((ae_all_iff.2 hsard).and (hV.countable.ae_notMem volume))).exists_mem_open isOpen_Ioo
    (show (Ioo (ρ ^ 2) (ρ' ^ 2)).Nonempty from
      nonempty_Ioo.2 (pow_lt_pow_left₀ hρ' hρ.le two_ne_zero))
  have hw0 : 0 ≤ w := (sq_nonneg ρ).trans hwI.1.le
  have hsq : √w ^ 2 = w := Real.sq_sqrt hw0
  refine ⟨√w, ⟨(Real.lt_sqrt hρ.le).2 hwI.1, (Real.sqrt_lt' (hρ.trans hρ')).2 hwI.2⟩,
    fun y σ hσ hs hn => ?_, fun y y' σ hσ σ' hσ' heq hs hn => ?_⟩
  · have h1 := hw1 y σ ⟨hσ, hs⟩ (by rw [hn, hsq]; ring)
    rwa [deriv_add_const] at h1
  · by_contra hne
    obtain ⟨σ₀, hσ₀, hsame⟩ := exists_mem_Icc_sameParam (relPer n m) y hσ
    obtain ⟨σ₀', hσ₀', hsame'⟩ := exists_mem_Icc_sameParam (relPer n m) y' hσ'
    have h1 := hba.relGerm_add_of_sameParam hsame 0 0
    have h2 := hba.relGerm_add_of_sameParam hsame' 0 0
    simp only [add_zero] at h1 h2
    rw [h1] at heq hs hn
    rw [h2] at heq
    apply hw2
    refine mem_iUnion.2 ⟨y, mem_iUnion.2
      ⟨y', (σ₀, σ₀'), ⟨⟨hσ₀, hσ₀'⟩, heq, ?_, fun h => ?_⟩, ?_⟩⟩
    · exact hψ.mem_symm_image_iff.2 ⟨hs, mem_closedBall_zero_iff.2 (hn ▸
        (Real.sqrt_lt' (hρ.trans hρ')).2 hwI.2).le⟩
    · exact hne ((hsame.symm.trans h).trans hsame')
    · change ‖e (p (relGerm b a y (σ₀, 0)))‖ ^ 2 = w
      rw [hn, hsq]

end IsRelBandGerm

/-! ### The strands over a disc -/

/-- **The strands of a relative band germ over a disc.**  Let the shadows of the centre lines of
a relative band germ be regular and let the shadows of the ends of the arcs lie outside the
domain of the base chart `e` of a fibre chart.  Then between two radii `ρ < ρ'` there is a
radius `ρ₁` such that the parameters whose shadow lies in the open disc of radius `ρ₁` of the
chart form, up to the periods of the closed curves, finitely many intervals `(α κ, β κ)` of
the curves `x κ`, of length less than `1` and inside the open unit interval on the arcs,
together with the closed curves which lie over the disc altogether.  The shadows of the ends of
these intervals lie on the circle of radius `ρ₁`, where the shadow enters the disc at `α κ` and
leaves it at `β κ`, transversally; these `2 K` points of the circle are pairwise different, and
the closed intervals are pairwise disjoint, up to the periods. -/
theorem exists_strands (hpc : Continuous p) (hψ : IsFibreChart o p e ψ)
    (hba : IsRelBandGerm I s χ δ b a)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    (hend : ∀ j, p (a j (0, 0)) ∉ e.source ∧ p (a j (1, 0)) ∉ e.source) {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < ρ') :
    ∃ ρ₁ ∈ Ioo ρ ρ', ∃ (K : ℕ) (x : Fin K → Fin (n + m)) (α β : Fin K → ℝ),
      (∀ κ, α κ < β κ ∧ β κ < α κ + 1 ∧ (relPer n m (x κ) = false → 0 < α κ ∧ β κ < 1)) ∧
      (∀ κ, ∀ σ ∈ Ioo (α κ) (β κ),
        p (relGerm b a (x κ) (σ, 0)) ∈ e.symm '' Metric.ball 0 ρ₁) ∧
      (∀ κ, p (relGerm b a (x κ) (α κ, 0)) ∈ e.source ∧
        ‖e (p (relGerm b a (x κ) (α κ, 0)))‖ = ρ₁ ∧
        deriv (fun σ => ‖e (p (relGerm b a (x κ) (σ, 0)))‖ ^ 2) (α κ) < 0) ∧
      (∀ κ, p (relGerm b a (x κ) (β κ, 0)) ∈ e.source ∧
        ‖e (p (relGerm b a (x κ) (β κ, 0)))‖ = ρ₁ ∧
        0 < deriv (fun σ => ‖e (p (relGerm b a (x κ) (σ, 0)))‖ ^ 2) (β κ)) ∧
      Function.Injective (fun q : Fin K × Bool =>
        p (relGerm b a (x q.1) (if q.2 then α q.1 else β q.1, 0))) ∧
      (∀ κ κ', ∀ σ ∈ Icc (α κ) (β κ), ∀ σ' ∈ Icc (α κ') (β κ'),
        SameParam (relPer n m) (x κ) (x κ') σ σ' → κ = κ') ∧
      ∀ y, ∀ σ ∈ window (relPer n m) y,
        p (relGerm b a y (σ, 0)) ∈ e.symm '' Metric.ball 0 ρ₁ →
        (relPer n m y = true ∧ ∀ σ', p (relGerm b a y (σ', 0)) ∈ e.symm '' Metric.ball 0 ρ₁) ∨
          ∃ κ, x κ = y ∧ ∃ z : ℤ, σ + z ∈ Ioo (α κ) (β κ) := by
  obtain ⟨ρ₁, hρ₁, hregl, hdbl⟩ := hba.exists_regular_radius hpc hψ hreg hend hρ hρ'
  have hρ₁0 : 0 ≤ ρ₁ := (hρ.trans hρ₁.1).le
  set O : Fin (n + m) → Set ℝ := fun y =>
    {σ | σ ∈ window (relPer n m) y ∧ p (relGerm b a y (σ, 0)) ∈ e.source} with hOdef
  set g : Fin (n + m) → ℝ → ℝ := fun y σ => ‖e (p (relGerm b a y (σ, 0)))‖ ^ 2 with hgdef
  have hOn : ∀ y σ, σ ∈ O y → window (relPer n m) y ∈ 𝓝 σ := fun y σ hσ =>
    IsRelBandGerm.window_mem_nhds_of_proj_mem_source hend hσ.1 hσ.2
  have hO : ∀ y, IsOpen (O y) := fun y => isOpen_iff_mem_nhds.2 fun σ hσ => by
    have h1 := hOn y σ hσ
    have h2 : ∀ᶠ t in 𝓝 σ, p (relGerm b a y (t, 0)) ∈ e.source :=
      (hba.continuousAt_shadow hpc h1).eventually (e.open_source.mem_nhds hσ.2)
    filter_upwards [h1, h2] with t ht1 ht2 using ⟨ht1, ht2⟩
  have hg : ∀ y, ∀ σ ∈ O y, DifferentiableAt ℝ (g y) σ := fun y σ hσ =>
    ((hba.contDiffAt_shadow hψ (hOn y σ hσ) hσ.2).differentiableAt (by simp)).norm_sq ℝ
  -- the three positions with respect to the circle, in terms of the squared radius
  have hlt : ∀ y σ, g y σ < ρ₁ ^ 2 ↔ ‖e (p (relGerm b a y (σ, 0)))‖ < ρ₁ := fun y σ =>
    sq_lt_sq₀ (norm_nonneg _) hρ₁0
  have hle : ∀ y σ, g y σ ≤ ρ₁ ^ 2 ↔ ‖e (p (relGerm b a y (σ, 0)))‖ ≤ ρ₁ := fun y σ =>
    sq_le_sq₀ (norm_nonneg _) hρ₁0
  have heq : ∀ y σ, g y σ = ρ₁ ^ 2 ↔ ‖e (p (relGerm b a y (σ, 0)))‖ = ρ₁ := fun y σ =>
    sq_eq_sq₀ (norm_nonneg _) hρ₁0
  have hball : ∀ y σ, σ ∈ window (relPer n m) y →
      (p (relGerm b a y (σ, 0)) ∈ e.symm '' Metric.ball 0 ρ₁ ↔ σ ∈ O y ∧ g y σ < ρ₁ ^ 2) :=
    fun y σ hσ => by
      rw [hψ.mem_symm_image_iff, mem_ball_zero_iff, hlt]
      exact ⟨fun h => ⟨⟨hσ, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  have hcl : ∀ y, closure {σ | σ ∈ O y ∧ g y σ < ρ₁ ^ 2} ⊆ {σ | σ ∈ O y ∧ g y σ ≤ ρ₁ ^ 2} := by
    intro y
    have h1 : IsClosed (window (relPer n m) y ∩ (fun σ => p (relGerm b a y (σ, 0))) ⁻¹'
        (e.symm '' Metric.closedBall 0 ρ₁)) := by
      refine (hpc.comp_continuousOn (hba.continuousOn_core y)).preimage_isClosed_of_isClosed ?_
        (hψ.isCompact_symm_image (isCompact_closedBall 0 ρ₁)).isClosed
      unfold window
      split_ifs
      · exact isClosed_univ
      · exact isClosed_Icc
    refine (closure_minimal (fun σ hσ => ?_) h1).trans fun σ hσ => ?_
    · exact ⟨hσ.1.1, hψ.mem_symm_image_iff.2
        ⟨hσ.1.2, mem_closedBall_zero_iff.2 ((hlt y σ).1 hσ.2).le⟩⟩
    · obtain ⟨h2, h3⟩ := hψ.mem_symm_image_iff.1 hσ.2
      exact ⟨⟨hσ.1, h2⟩, (hle y σ).2 (mem_closedBall_zero_iff.1 h3)⟩
  have hreg' : ∀ y, ∀ σ ∈ O y, g y σ = ρ₁ ^ 2 → deriv (g y) σ ≠ 0 := fun y σ hσ hc =>
    hregl y σ hσ.1 hσ.2 ((heq y σ).1 hc)
  have hper : ∀ y, relPer n m y = true → ∀ σ,
      (σ + 1 ∈ O y ↔ σ ∈ O y) ∧ g y (σ + 1) = g y σ := fun y hy σ => by
    have h1 := hba.relGerm_add_one hy σ 0
    simp only [hOdef, hgdef, mem_ofPred_eq, window_eq_univ hy, mem_univ, true_and, h1]
  have harc : ∀ y, relPer n m y = false → O y ⊆ Ioo 0 1 := fun y hy σ hσ => by
    simpa [hy] using window_mem_nhds_iff.1 (hOn y σ hσ)
  obtain ⟨K, x, α, β, h1, h2, h3, h4, h6, h7⟩ :=
    exists_strands_of_regular_level hO hg hcl hreg' hper harc
  have hαβ : ∀ κ, α κ ∈ Icc (α κ) (β κ) ∧ β κ ∈ Icc (α κ) (β κ) := fun κ =>
    ⟨⟨le_rfl, (h1 κ).1.le⟩, ⟨(h1 κ).1.le, le_rfl⟩⟩
  refine ⟨ρ₁, hρ₁, K, x, α, β, h1, fun κ σ hσ => ?_, fun κ => ?_, fun κ => ?_, ?_, h6,
    fun y σ hσ hσb => ?_⟩
  · exact (hball _ σ (h2 κ σ hσ).1.1).2 (h2 κ σ hσ)
  · exact ⟨(h3 κ).1.2, (heq _ _).1 (h3 κ).2.1, (h3 κ).2.2⟩
  · exact ⟨(h4 κ).1.2, (heq _ _).1 (h4 κ).2.1, (h4 κ).2.2⟩
  · -- the ends of the strands are pairwise different points of the circle
    have hmem : ∀ κ (i : Bool), (if i then α κ else β κ) ∈ O (x κ) ∧
        g (x κ) (if i then α κ else β κ) = ρ₁ ^ 2 ∧
        (if i then α κ else β κ) ∈ Icc (α κ) (β κ) := by
      intro κ i
      cases i
      · exact ⟨(h4 κ).1, (h4 κ).2.1, (hαβ κ).2⟩
      · exact ⟨(h3 κ).1, (h3 κ).2.1, (hαβ κ).1⟩
    rintro ⟨κ, i⟩ ⟨κ', i'⟩ hii
    obtain ⟨m1, m2, m3⟩ := hmem κ i
    obtain ⟨m1', -, m3'⟩ := hmem κ' i'
    have hsame := hdbl (x κ) (x κ') _ m1.1 _ m1'.1 hii m1.2 ((heq _ _).1 m2)
    obtain rfl : κ = κ' := h6 κ κ' _ m3 _ m3' hsame
    have h5 := hsame.eq_of_abs_sub_lt_one (abs_lt.2 (by
      have h8 := h1 κ
      cases i <;> cases i' <;> constructor <;> simp <;> linarith))
    have h8 := (h1 κ).1
    cases i <;> cases i' <;> simp at h5 <;> first | rfl | linarith
  · rcases h7 y σ ((hball y σ hσ).1 hσb).1 ((hball y σ hσ).1 hσb).2 with ⟨hy, hall⟩ | hex
    · exact Or.inl ⟨hy, fun σ' =>
        (hball y σ' (by rw [window_eq_univ hy]; exact mem_univ _)).2 (hall σ')⟩
    · exact Or.inr hex

end Skein.RelFibred
