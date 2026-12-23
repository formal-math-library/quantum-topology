/-
Functions on the rectangle of a finger that split along the verticals and the graph.
-/
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.Sutured.NotTaut.FingerProfile

/-!
# Columns of a finger

On the rectangle of a finger let a function be, near every point, the sum of a function
continuous off the verticals at the levels and one continuous off the graph.  Its jump across a
vertical is the same at all heights, so in every column it is its value above the finger, plus,
inside the finger, one constant: the jump of the top row across the axis.

## Main results

* `Sutured.eq_of_eventually_eq_const`: a function with punctured limits is constant.
* `Sutured.eq_column`: the value in a column.
* `Sutured.eq_left_of_re_eq_zero`: the value on the root.
-/

open Set Filter Topology

noncomputable section

namespace Sutured

/-- A function on a connected open set of the line that near every point, this point excepted,
is constant takes the same value at any two points near which it is constant. -/
theorem eq_of_eventually_eq_const {β : Type*} {f : ℝ → β} {I : Set ℝ} (hI : IsPreconnected I)
    (h : ∀ x ∈ I, ∃ k, ∀ᶠ y in 𝓝[≠] x, f y = k) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hfa : ∀ᶠ y in 𝓝 a, f y = f a) (hfb : ∀ᶠ y in 𝓝 b, f y = f b) : f a = f b := by
  have : Nonempty β := ⟨f a⟩
  choose! k hk using h
  have hloc : ∀ x ∈ I, ∀ᶠ y in 𝓝[I] x, k y = k x := fun x hx => by
    obtain ⟨ε, hε, hεk⟩ := Metric.mem_nhdsWithin_iff.1 (hk x hx)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε), self_mem_nhdsWithin]
      with y hy hyI
    rcases eq_or_ne y x with rfl | hne
    · rfl
    have h1 : ∀ᶠ z in 𝓝[≠] y, f z = k x :=
      ((Metric.isOpen_ball.inter isOpen_compl_singleton).mem_nhds ⟨hy, hne⟩ |>
        mem_nhdsWithin_of_mem_nhds |> Filter.mem_of_superset) fun z hz => hεk hz
    obtain ⟨z, hz, hz'⟩ := ((hk y hyI).and h1).exists
    exact hz.symm.trans hz'
  have hconst := hI.induction₂' (fun x y => k x = k y)
    (fun x hx => (hloc x hx).mono fun y hy => ⟨hy.symm, hy⟩) (fun _ _ _ _ _ _ => Eq.trans) ha hb
  have hat : ∀ x ∈ I, (∀ᶠ y in 𝓝 x, f y = f x) → f x = k x := fun x hx hfx => by
    obtain ⟨z, hz, hz'⟩ := ((hk x hx).and (nhdsWithin_le_nhds hfx)).exists
    exact hz'.symm.trans hz
  rw [hat a ha hfa, hat b hb hfb, hconst]

variable {V : ℂ → ℤ} {L : Finset ℝ}

/-- The points of the rectangle on the verticals at the levels or on the graph. -/
def columnWalls (L : Finset ℝ) : Set ℂ :=
  {z | z.re ∈ L} ∪ {z | z.re = fingerProfile z.im}

/-- Near every point of the rectangle the function is the sum of one continuous off the
verticals and one continuous off the graph. -/
def IsColumnSplit (V : ℂ → ℤ) (L : Finset ℝ) : Prop :=
  ∀ p ∈ fingerBox, ∃ U ∈ 𝓝 p, ∃ f g : ℂ → ℤ, ContinuousOn f (U \ {z | z.re ∈ L}) ∧
    ContinuousOn g (U \ {z | z.re = fingerProfile z.im}) ∧
    ∀ z ∈ U \ columnWalls L, V z = f z + g z

/-- The walls are closed. -/
theorem isClosed_columnWalls : IsClosed (columnWalls L) :=
  (L.finite_toSet.isClosed.preimage Complex.continuous_re).union
    (isClosed_eq Complex.continuous_re
      (contDiff_fingerProfile.continuous.comp Complex.continuous_im))

namespace IsColumnSplit

/-- A split function is continuous off the walls. -/
theorem continuousOn (hV : IsColumnSplit V L) : ContinuousOn V (fingerBox \ columnWalls L) := by
  intro x hx
  obtain ⟨U, hU, f, g, hf, hg, hfg⟩ := hV x hx.1
  obtain ⟨W, hWU, hW, hxW⟩ := mem_nhds_iff.1
    (inter_mem hU (isClosed_columnWalls.isOpen_compl.mem_nhds hx.2))
  have hc : ContinuousWithinAt (fun z => f z + g z) W x :=
    ((hf.mono fun z hz => ⟨(hWU hz).1, fun h => (hWU hz).2 (Or.inl h)⟩).add
      (hg.mono fun z hz => ⟨(hWU hz).1, fun h => (hWU hz).2 (Or.inr h)⟩)) x hxW
  refine ((hc.continuousAt (hW.mem_nhds hxW)).congr ?_).continuousWithinAt
  filter_upwards [hW.mem_nhds hxW] with z hz using (hfg z ⟨(hWU hz).1, (hWU hz).2⟩).symm

/-- A split function is constant on a convex part of the rectangle without walls. -/
theorem eq_of_convex (hV : IsColumnSplit V L) {s : Set ℂ} (hs : Convex ℝ s)
    (hsub : s ⊆ fingerBox \ columnWalls L) {z w : ℂ} (hz : z ∈ s) (hw : w ∈ s) : V z = V w :=
  FloerAnalysis.eq_of_continuousOn_of_isPreconnected hV.continuousOn hs.isPreconnected hsub hz hw

end IsColumnSplit

/-- A rectangle is convex. -/
theorem convex_reProdIm {s t : Set ℝ} (hs : Convex ℝ s) (ht : Convex ℝ t) :
    Convex ℝ (s ×ℂ t) :=
  (hs.linear_preimage Complex.reLm).inter (ht.linear_preimage Complex.imLm)

/-- The points of a small horizontal piece at the height `y`, away from the level and the graph,
are off the walls. -/
theorem not_mem_columnWalls_of_forall {s : Set ℝ} {y : ℝ} (hL : ∀ c ∈ L, c ∉ s)
    (hg : fingerProfile y ∉ s) {z : ℂ} (hz : z ∈ s ×ℂ ({y} : Set ℝ)) : z ∉ columnWalls L := by
  rintro (h | h)
  · exact hL _ h hz.1
  · have hy : z.im = y := hz.2
    exact hg (hy ▸ (h : z.re = fingerProfile z.im) ▸ hz.1)

namespace IsColumnSplit

/-- Along a horizontal piece without walls a split function is constant. -/
theorem eq_horizontal (hV : IsColumnSplit V L) {s : Set ℝ} (hs : Convex ℝ s)
    (hsI : s ⊆ Ioo (-8 : ℝ) 8) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (hL : ∀ c ∈ L, c ∉ s)
    (hg : fingerProfile y ∉ s) {x x' : ℝ} (hx : x ∈ s) (hx' : x' ∈ s) :
    V ⟨x, y⟩ = V ⟨x', y⟩ :=
  hV.eq_of_convex (convex_reProdIm hs (convex_singleton y))
    (fun z hz => ⟨⟨hsI hz.1, show z.im ∈ Ioo (-1 : ℝ) 1 by rw [show z.im = y from hz.2]; exact hy⟩,
      not_mem_columnWalls_of_forall hL hg hz⟩) ⟨hx, rfl⟩ ⟨hx', rfl⟩

/-- Along a vertical without walls a split function is constant. -/
theorem eq_vertical (hV : IsColumnSplit V L) {x : ℝ} (hx : x ∈ Ioo (-8 : ℝ) 8) (hxL : x ∉ L)
    (hg : ∀ y ∈ Ioo (-1 : ℝ) 1, x ≠ fingerProfile y) {y y' : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1)
    (hy' : y' ∈ Ioo (-1 : ℝ) 1) : V ⟨x, y⟩ = V ⟨x, y'⟩ :=
  hV.eq_of_convex (convex_reProdIm (convex_singleton x) (convex_Ioo (-1 : ℝ) 1))
    (fun z hz => by
      have h : z.re = x := hz.1
      exact ⟨⟨show z.re ∈ Ioo (-8 : ℝ) 8 by rw [h]; exact hx, hz.2⟩, fun hw => hw.elim (fun e => hxL (h ▸ e))
        fun e => hg _ hz.2 (h ▸ e)⟩) ⟨rfl, hy⟩ ⟨rfl, hy'⟩

/-- **Jumps.**  The jump across a level is the same at all heights at which the graph is not. -/
theorem jump_eq (hV : IsColumnSplit V L) {c : ℝ} (hcI : c ∈ Ioo (0 : ℝ) (3 / 2))
    {y y' : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (hy' : y' ∈ Ioo (-1 : ℝ) 1)
    (hgy : fingerProfile y ≠ c) (hgy' : fingerProfile y' ≠ c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      V ⟨c + ε, y⟩ - V ⟨c - ε, y⟩ = V ⟨c + ε, y'⟩ - V ⟨c - ε, y'⟩ := by
  have hcbox : c ∈ Ioo (-8 : ℝ) 8 := ⟨by linarith [hcI.1], by linarith [hcI.2]⟩
  have hloc : ∀ y₀ ∈ Ioo (-1 : ℝ) 1, ∃ J, ∀ᶠ u in 𝓝 y₀, fingerProfile u ≠ c →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), V ⟨c + ε, u⟩ - V ⟨c - ε, u⟩ = J := by
    intro y₀ hy₀
    obtain ⟨U, hU, f, g, hf, hg, hfg⟩ := hV ⟨c, y₀⟩ ⟨hcbox, hy₀⟩
    have hsmall : {z : ℂ | z.re ∈ (↑(L.erase c) : Set ℝ)ᶜ} ∈ 𝓝 (⟨c, y₀⟩ : ℂ) :=
      ((L.erase c).finite_toSet.isClosed.isOpen_compl.preimage Complex.continuous_re).mem_nhds
        (by simp)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
      (inter_mem hU (inter_mem hsmall (isOpen_fingerBox.mem_nhds ⟨hcbox, hy₀⟩)))
    have hsq : ∀ z : ℂ, |z.re - c| < r / 2 → |z.im - y₀| < r / 2 →
        z ∈ U ∧ (z.re ∈ L → z.re = c) := fun z h1 h2 => by
      have hz : z ∈ Metric.ball (⟨c, y₀⟩ : ℂ) r := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by simp; linarith)
      obtain ⟨h3, h4, -⟩ := hrU hz
      exact ⟨h3, fun h => by_contra fun hne => h4 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, h⟩))⟩
    refine ⟨f ⟨c + r / 4, y₀⟩ - f ⟨c - r / 4, y₀⟩, ?_⟩
    filter_upwards [Metric.ball_mem_nhds y₀ (half_pos hr)] with u hu hgu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hr) (abs_pos.2 (sub_ne_zero.2 hgu)))]
      with ε hε
    obtain ⟨hε0, hεm⟩ := hε
    have hεr := hεm.trans_le (min_le_left _ _)
    have hεg := hεm.trans_le (min_le_right _ _)
    have hhalf : ∀ s : Set ℝ, Convex ℝ s → s ⊆ Ioo (c - r / 2) (c + r / 2) → c ∉ s →
        ∀ a ∈ s, ∀ b ∈ s, f ⟨a, u⟩ = f ⟨b, y₀⟩ := fun s hs hsr hcs a ha b hb =>
      FloerAnalysis.eq_of_continuousOn_of_isPreconnected hf
        (convex_reProdIm hs (convex_Ioo (y₀ - r / 2) (y₀ + r / 2))).isPreconnected
        (fun z hz => by
          obtain ⟨h1, h2⟩ := hsq z (abs_lt.2 ⟨by linarith [(hsr hz.1).1],
            by linarith [(hsr hz.1).2]⟩) (abs_lt.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
          exact ⟨h1, fun h => hcs (h2 h ▸ hz.1)⟩)
        ⟨ha, ⟨by linarith [(abs_lt.1 hu).1], by linarith [(abs_lt.1 hu).2]⟩⟩
        ⟨hb, ⟨by linarith, by linarith⟩⟩
    have h1 := hhalf (Ioo c (c + r / 2)) (convex_Ioo _ _) (Ioo_subset_Ioo (by linarith) le_rfl)
      (fun h => lt_irrefl _ h.1) (c + ε) ⟨by linarith, by linarith⟩ (c + r / 4)
      ⟨by linarith, by linarith⟩
    have h2 := hhalf (Ioo (c - r / 2) c) (convex_Ioo _ _) (Ioo_subset_Ioo le_rfl (by linarith))
      (fun h => lt_irrefl _ h.2) (c - ε) ⟨by linarith, by linarith⟩ (c - r / 4)
      ⟨by linarith, by linarith⟩
    have hI : ∀ x ∈ Icc (c - ε) (c + ε), |x - c| < r / 2 := fun x hx =>
      abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h3 : g ⟨c + ε, u⟩ = g ⟨c - ε, u⟩ :=
      FloerAnalysis.eq_of_continuousOn_of_isPreconnected hg
        (convex_reProdIm (convex_Icc (c - ε) (c + ε)) (convex_singleton u)).isPreconnected
        (fun z hz => by
          have hzu : z.im = u := hz.2
          refine ⟨(hsq z (hI _ hz.1) (hzu ▸ hu)).1, fun h => ?_⟩
          have h' : |z.re - c| ≤ ε := abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
          rw [(h : z.re = fingerProfile z.im), hzu] at h'
          linarith)
        ⟨⟨by linarith, le_rfl⟩, rfl⟩ ⟨⟨le_rfl, by linarith⟩, rfl⟩
    have hoff : ∀ x : ℝ, |x - c| = ε → (⟨x, u⟩ : ℂ) ∈ U \ columnWalls L := fun x hx => by
      obtain ⟨h4, h5⟩ := hsq ⟨x, u⟩ (by simpa [hx] using hεr) hu
      refine ⟨h4, ?_⟩
      rintro (h | h)
      · have hxc : x = c := h5 h
        simp [hxc] at hx
        linarith
      · rw [show x = fingerProfile u from h] at hx
        linarith
    rw [hfg _ (hoff (c + ε) (by simp [abs_of_pos hε0])),
      hfg _ (hoff (c - ε) (by simp [abs_of_pos hε0])), h1, h2, h3]
    ring
  choose! J hJ using hloc
  have hgood : ∀ u ∈ Ioo (-1 : ℝ) 1, fingerProfile u ≠ c →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), V ⟨c + ε, u⟩ - V ⟨c - ε, u⟩ = J u := fun u hu hgu =>
    (hJ u hu).self_of_nhds hgu
  have hfin : ({u | fingerProfile u = c} : Set ℝ).Finite :=
    (toFinite {fingerHeight c, -fingerHeight c}).subset fun u hu =>
      (fingerProfile_eq_iff hcI).1 hu
  have hpunct : ∀ u ∈ Ioo (-1 : ℝ) 1, ∀ᶠ v in 𝓝[≠] u, fingerProfile v ≠ c := fun u _ => by
    have h := (hfin.subset (sdiff_subset (t := {u}))).isClosed.isOpen_compl.mem_nhds
      (show u ∉ {v | fingerProfile v = c} \ {u} from fun h => h.2 rfl)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with v hv hvu hvc
    exact hv ⟨hvc, hvu⟩
  have hsame : ∀ u ∈ Ioo (-1 : ℝ) 1, ∀ᶠ v in 𝓝 u, fingerProfile v ≠ c → J v = J u := fun u hu => by
    filter_upwards [hJ u hu, isOpen_Ioo.mem_nhds hu] with v hv hvI hgv
    obtain ⟨ε, h1, h2⟩ := ((hgood v hvI hgv).and (hv hgv)).exists
    exact h1.symm.trans h2
  have hcont : ∀ u ∈ Ioo (-1 : ℝ) 1, fingerProfile u ≠ c → ∀ᶠ v in 𝓝 u, J v = J u :=
    fun u hu hgu => by
      filter_upwards [hsame u hu, contDiff_fingerProfile.continuous.continuousAt.eventually_ne hgu]
        with v hv hgv using hv hgv
  have hJeq : J y = J y' := eq_of_eventually_eq_const isPreconnected_Ioo
    (fun u hu => ⟨J u, by
      filter_upwards [nhdsWithin_le_nhds (hsame u hu), hpunct u hu] with v hv hgv using hv hgv⟩)
    hy hy' (hcont y hy hgy) (hcont y' hy' hgy')
  filter_upwards [hgood y hy hgy, hgood y' hy' hgy'] with ε h1 h2
  rw [h1, h2, hJeq]

end IsColumnSplit

/-- **Columns.**  In a column a split function is its value at the height `3 / 4`, plus, inside
the finger, the jump of this row across the axis; `a` is a point between the axis and the first
level. -/
theorem eq_column (hV : IsColumnSplit V L) (hL : (L : Set ℝ) ⊆ Ioo 0 1) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (haL : ∀ c ∈ L, a < c) {x y : ℝ} (hx : x ∈ Ioo (-8 : ℝ) 8)
    (hy : y ∈ Ioo (-1 : ℝ) 1) (hxL : x ∉ L) (hxg : x ≠ fingerProfile y) (hx0 : x ≠ 0) :
    V ⟨x, y⟩ = V ⟨x, 3 / 4⟩ +
      if 0 < x ∧ x < fingerProfile y then V ⟨-1, 3 / 4⟩ - V ⟨a, 3 / 4⟩ else 0 := by
  set μ := V ⟨-1, 3 / 4⟩ - V ⟨a, 3 / 4⟩ with hμ
  set K : ℝ → ℤ := fun x => V ⟨x, y⟩ - V ⟨x, 3 / 4⟩ -
    if 0 < x ∧ x < fingerProfile y then μ else 0 with hK
  have h34 : fingerProfile (3 / 4) = 0 := fingerProfile_of_le (by norm_num)
  have h34I : (3 / 4 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hn := fingerProfile_nonneg y
  have hle := fingerProfile_le y
  -- away from the axis, the levels and the graph
  have hconst : ∀ s : Set ℝ, Convex ℝ s → s ⊆ Ioo (-8 : ℝ) 8 → (∀ c ∈ L, c ∉ s) →
      fingerProfile y ∉ s → (0 : ℝ) ∉ s → ∀ u ∈ s, ∀ v ∈ s, K u = K v := by
    intro s hs hsI hsL hsg hs0 u hu v hv
    have hind : (0 < u ∧ u < fingerProfile y) ↔ (0 < v ∧ v < fingerProfile y) := by
      have key : ∀ p ∈ s, ∀ q ∈ s, ∀ m : ℝ, m ∉ s → p < m → q < m := fun p hp q hq m hm hpm => by
        by_contra hqm
        exact hm (hs.ordConnected.out hp hq ⟨hpm.le, not_lt.1 hqm⟩)
      have h0 : ∀ p ∈ s, ∀ q ∈ s, 0 < p → 0 < q := fun p hp q hq h0p => by
        by_contra hq0
        exact hs0 (hs.ordConnected.out hq hp ⟨not_lt.1 hq0, h0p.le⟩)
      exact ⟨fun h => ⟨h0 u hu v hv h.1, key u hu v hv _ hsg h.2⟩,
        fun h => ⟨h0 v hv u hu h.1, key v hv u hu _ hsg h.2⟩⟩
    simp only [hK, hV.eq_horizontal hs hsI hy hsL hsg hu hv,
      hV.eq_horizontal hs hsI h34I hsL (h34 ▸ hs0) hu hv, hind]
  have hball : ∀ x₀ ∈ Ioo (-8 : ℝ) 8, ∃ r > 0, Ioo (x₀ - r) (x₀ + r) ⊆ Ioo (-8 : ℝ) 8 ∧
      ∀ p ∈ (L : Set ℝ) ∪ {0, fingerProfile y}, p ∈ Ioo (x₀ - r) (x₀ + r) → p = x₀ := by
    intro x₀ hx₀
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_Ioo.mem_nhds hx₀)
      (((L.finite_toSet.union (toFinite ({0, fingerProfile y} : Set ℝ))).subset
        (sdiff_subset (t := {x₀}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
    rw [Real.ball_eq_Ioo] at hrs
    exact ⟨r, hr, hrs.trans inter_subset_left, fun p hp hpr =>
      by_contra fun hne => (hrs hpr).2 ⟨hp, hne⟩⟩
  have hfree : ∀ x₀ ∈ Ioo (-8 : ℝ) 8, x₀ ∉ L → x₀ ≠ 0 → x₀ ≠ fingerProfile y →
      ∀ᶠ u in 𝓝 x₀, K u = K x₀ := by
    intro x₀ hx₀ h1 h2 h3
    obtain ⟨r, hr, hrI, hrp⟩ := hball x₀ hx₀
    filter_upwards [Ioo_mem_nhds (by linarith : x₀ - r < x₀) (by linarith : x₀ < x₀ + r)]
      with u hu
    exact hconst _ (convex_Ioo _ _) hrI (fun c hc hcs => h1 (hrp c (Or.inl hc) hcs ▸ hc))
      (fun h => h3 (hrp _ (Or.inr (Or.inr rfl)) h).symm)
      (fun h => h2 (hrp _ (Or.inr (Or.inl rfl)) h).symm) u hu x₀ ⟨by linarith, by linarith⟩
  have hpunct : ∀ x₀ ∈ Ioo (-8 : ℝ) 8, x₀ ≠ fingerProfile y →
      (x₀ = 0 → 0 < fingerProfile y) → ∃ k, ∀ᶠ u in 𝓝[≠] x₀, K u = k := by
    intro x₀ hx₀ hg0 h0g
    obtain ⟨r, hr, hrI, hrp⟩ := hball x₀ hx₀
    have hside : ∀ s : Set ℝ, Convex ℝ s → s ⊆ Ioo (x₀ - r) (x₀ + r) → x₀ ∉ s →
        ∀ u ∈ s, ∀ v ∈ s, K u = K v := fun s hs hsr hx₀s => hconst s hs (hsr.trans hrI)
      (fun c hc hcs => hx₀s (hrp c (Or.inl hc) (hsr hcs) ▸ hcs))
      (fun h => hx₀s (hrp _ (Or.inr (Or.inr rfl)) (hsr h) ▸ h))
      fun h => hx₀s (hrp _ (Or.inr (Or.inl rfl)) (hsr h) ▸ h)
    suffices h : ∃ ε ∈ Ioo 0 r, K (x₀ + ε) = K (x₀ - ε) by
      obtain ⟨ε, ⟨hε0, hεr⟩, he⟩ := h
      refine ⟨K (x₀ + ε), ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Ioo_mem_nhds (by linarith : x₀ - r < x₀) (by linarith : x₀ < x₀ + r)),
        self_mem_nhdsWithin] with u hu hux
      rcases lt_or_gt_of_ne hux with h | h
      · rw [he]
        exact hside (Ioo (x₀ - r) x₀) (convex_Ioo _ _) (Ioo_subset_Ioo le_rfl (by linarith))
          (fun h => lt_irrefl _ h.2) u ⟨hu.1, h⟩ (x₀ - ε) ⟨by linarith, by linarith⟩
      · exact hside (Ioo x₀ (x₀ + r)) (convex_Ioo _ _) (Ioo_subset_Ioo (by linarith) le_rfl)
          (fun h => lt_irrefl _ h.1) u ⟨h, hu.2⟩ (x₀ + ε) ⟨by linarith, by linarith⟩
    by_cases hcL : x₀ ∈ L
    · -- across a level
      have hI := hL hcL
      obtain ⟨ε, hεj, hεI⟩ := ((hV.jump_eq ⟨hI.1, hI.2.trans (by norm_num)⟩ hy h34I hg0.symm
        (by rw [h34]; exact hI.1.ne)).and (Ioo_mem_nhdsGT hr)).exists
      refine ⟨ε, hεI, ?_⟩
      have hr0 : r ≤ x₀ := by
        by_contra h
        exact hI.1.ne (hrp 0 (Or.inr (Or.inl rfl)) ⟨by linarith, by linarith [hI.1]⟩)
      have hgr : fingerProfile y ∉ Ioo (x₀ - r) (x₀ + r) := fun h =>
        hg0 (hrp _ (Or.inr (Or.inr rfl)) h).symm
      have hind : (0 < x₀ + ε ∧ x₀ + ε < fingerProfile y) ↔
          (0 < x₀ - ε ∧ x₀ - ε < fingerProfile y) := by
        refine ⟨fun h => ⟨by linarith [hεI.2], by linarith [hεI.1]⟩,
          fun h => ⟨by linarith [hεI.1], ?_⟩⟩
        by_contra h'
        exact hgr ⟨by linarith [h.2, hεI.2], by linarith [not_lt.1 h', hεI.2]⟩
      simp only [hK, hind]
      linarith
    · by_cases hx00 : x₀ = 0
      · -- across the axis, below the tip
        subst hx00
        have hpos := h0g rfl
        have hrg : r ≤ fingerProfile y := by
          by_contra h
          exact hg0 (hrp _ (Or.inr (Or.inr rfl)) ⟨by linarith, by linarith⟩).symm
        have hrL : ∀ c ∈ L, r ≤ c := fun c hc => by
          by_contra h
          exact (hL hc).1.ne' (hrp c (Or.inl hc) ⟨by linarith [(hL hc).1], by linarith⟩)
        refine ⟨r / 2, ⟨half_pos hr, half_lt_self hr⟩, ?_⟩
        have hI : Icc (0 - r / 2) (0 + r / 2) ⊆ Ioo (-8 : ℝ) 8 :=
          (Icc_subset_Ioo (by linarith) (by linarith)).trans hrI
        have hrow : V ⟨0 + r / 2, y⟩ = V ⟨0 - r / 2, y⟩ :=
          hV.eq_horizontal (convex_Icc _ _) hI hy (fun c hc h => by linarith [h.2, hrL c hc])
            (fun h => by linarith [h.2]) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
        have hright : V ⟨0 + r / 2, 3 / 4⟩ = V ⟨a, 3 / 4⟩ := by
          refine hV.eq_horizontal (s := Icc (min (0 + r / 2) a) (max (0 + r / 2) a))
            (convex_Icc _ _) ?_ h34I (fun c hc h => ?_) ?_ ⟨min_le_left _ _, le_max_left _ _⟩
            ⟨min_le_right _ _, le_max_right _ _⟩
          · exact fun u hu => ⟨by linarith [hu.1, lt_min (show (0:ℝ) < 0 + r / 2 by linarith) ha.1],
              hu.2.trans_lt (max_lt (by linarith) (by linarith [ha.2]))⟩
          · linarith [h.2, max_lt (show 0 + r / 2 < c by linarith [hrL c hc]) (haL c hc)]
          · rw [h34]
            exact fun h => (lt_min (show (0:ℝ) < 0 + r / 2 by linarith) ha.1).not_ge h.1
        have hleft : V ⟨0 - r / 2, 3 / 4⟩ = V ⟨-1, 3 / 4⟩ := by
          refine hV.eq_horizontal (s := Icc (min (0 - r / 2) (-1)) (max (0 - r / 2) (-1)))
            (convex_Icc _ _) ?_ h34I (fun c hc h => ?_) ?_ ⟨min_le_left _ _, le_max_left _ _⟩
            ⟨min_le_right _ _, le_max_right _ _⟩
          · exact fun u hu => ⟨(lt_min (hI ⟨le_rfl, by linarith⟩).1 (by norm_num)).trans_le hu.1,
              hu.2.trans_lt (max_lt (by linarith) (by norm_num))⟩
          · linarith [h.2, (hL hc).1, max_lt (show 0 - r / 2 < 0 by linarith) neg_one_lt_zero]
          · rw [h34]
            exact fun h => (max_lt (show 0 - r / 2 < 0 by linarith) neg_one_lt_zero).not_ge h.2
        simp only [hK, if_pos (show 0 < 0 + r / 2 ∧ 0 + r / 2 < fingerProfile y from
          ⟨by linarith, by linarith⟩), if_neg (show ¬(0 < 0 - r / 2 ∧ 0 - r / 2 < fingerProfile y)
          from fun h => by linarith [h.1]), hrow, hright, hleft, hμ]
        ring
      · refine ⟨r / 2, ⟨half_pos hr, half_lt_self hr⟩, ?_⟩
        exact hconst (Ioo (x₀ - r) (x₀ + r)) (convex_Ioo _ _) hrI
          (fun c hc h => hcL (hrp c (Or.inl hc) h ▸ hc))
          (fun h => hg0 (hrp _ (Or.inr (Or.inr rfl)) h).symm)
          (fun h => hx00 (hrp _ (Or.inr (Or.inl rfl)) h).symm) _ ⟨by linarith, by linarith⟩ _
          ⟨by linarith, by linarith⟩
  have hbase : ∀ b ∈ Ioo (-8 : ℝ) 8, b < 0 ∨ 3 / 2 < b → K b = 0 := fun b hb hb' => by
    have hbL : b ∉ L := fun h => by rcases hb' with h' | h' <;> linarith [(hL h).1, (hL h).2]
    have hne : ∀ u ∈ Ioo (-1 : ℝ) 1, b ≠ fingerProfile u := fun u _ h => by
      rcases hb' with h' | h' <;> linarith [fingerProfile_nonneg u, fingerProfile_le u]
    simp only [hK, hV.eq_vertical hb hbL hne hy h34I, sub_self]
    rw [if_neg fun h => by rcases hb' with h' | h' <;> linarith [h.1, h.2]]
    rfl
  have hKx : K x = 0 := by
    rcases lt_or_gt_of_ne hxg with h | h
    · rw [← hbase (-1) ⟨by norm_num, by norm_num⟩ (Or.inl (by norm_num))]
      refine eq_of_eventually_eq_const isPreconnected_Ioo (I := Ioo (-8 : ℝ) (fingerProfile y))
        (fun x₀ hx₀ => hpunct x₀ ⟨hx₀.1, by linarith [hx₀.2]⟩ hx₀.2.ne fun e => e ▸ hx₀.2)
        ⟨hx.1, h⟩ ⟨by norm_num, by linarith⟩ (hfree x hx hxL hx0 hxg) ?_
      exact hfree (-1) ⟨by norm_num, by norm_num⟩ (fun h => by linarith [(hL h).1]) (by norm_num)
        (by linarith)
    · rw [← hbase 2 ⟨by norm_num, by norm_num⟩ (Or.inr (by norm_num))]
      refine eq_of_eventually_eq_const isPreconnected_Ioo (I := Ioo (fingerProfile y) 8)
        (fun x₀ hx₀ => hpunct x₀ ⟨by linarith [hx₀.1], hx₀.2⟩ hx₀.1.ne' fun e =>
          absurd (e ▸ hx₀.1) hn.not_gt) ⟨h, hx.2⟩ ⟨by linarith, by norm_num⟩
        (hfree x hx hxL hx0 hxg) ?_
      exact hfree 2 ⟨by norm_num, by norm_num⟩ (fun h => by linarith [(hL h).2]) (by norm_num)
        (by linarith)
  simp only [hK] at hKx
  linarith

/-- On the root of a finger a split function has the value to the left of the axis. -/
theorem eq_left_of_re_eq_zero (hV : IsColumnSplit V L) (hL : (L : Set ℝ) ⊆ Ioo 0 1) {y : ℝ}
    (hy : y ∈ Ioo (-1 : ℝ) 1) (hpos : 0 < fingerProfile y) :
    V ⟨0, y⟩ = V ⟨-1, 3 / 4⟩ := by
  refine (hV.eq_horizontal (convex_Icc (-1 : ℝ) 0) (Icc_subset_Ioo (by norm_num) (by norm_num)) hy
    (fun c hc h => (hL hc).1.not_ge h.2) (fun h => hpos.not_ge h.2) ⟨by norm_num, le_rfl⟩
    ⟨le_rfl, by norm_num⟩).trans ?_
  exact hV.eq_vertical ⟨by norm_num, by norm_num⟩ (fun h => by linarith [(hL h).1])
    (fun u _ h => by linarith [fingerProfile_nonneg u]) hy ⟨by norm_num, by norm_num⟩

end Sutured

end
