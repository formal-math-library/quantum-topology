import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.FlatEnds
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.SlideCrossing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.StripPush
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# A curve parallel to a circle of a necklace

A closed curve which meets the necklace twice, once at each neighbour of a circle, in a crossing
or in the pinned vertex, is carried onto the circle by an isotopy fixing the pinned circles. The
crossings are slid along the neighbours into the band of the circle, the arcs between the meetings
are pushed into the band, flattened at their ends and straightened over the half turns.

## Main results

* `Canon.Necklace.exists_reaches_core_of_fibres`: the curve crosses the fibres at the vertices.
* `Canon.Necklace.exists_reaches_core`: the curve carried onto the circle.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {n : ℕ} {N : Necklace F n}

variable [IsManifold (𝓡 2) ∞ F]

/-- A curve meeting the necklace twice, transversally to the fibres at the two vertices of a
circle, is carried onto the circle by an isotopy fixing any set of points of the other circles
which avoids a fibre crossed off the circle. -/
theorem exists_reaches_core_of_fibres {i : ZMod n} {P : Set F}
    (hP : P ⊆ ⋃ k ∈ ({i}ᶜ : Set (ZMod n)), N.core k) {β : SimpleClosedCurve (𝓡 2) F}
    {t : Bool → ℝ} (h₀ : t false < t true) (h₁ : t true < t false + 1)
    (hev : ∀ s, β s ∈ N.graph → ∃ b, ∃ m : ℤ, s = t b + m) {c : Bool → ℝ → ℝ × ℝ}
    (hc : ∀ b, ContinuousAt (c b) (t b)) (hcβ : ∀ b, ∀ᶠ s in 𝓝 (t b), β s = N.band i (c b s))
    (hc1 : ∀ b, (c b (t b)).1 = bif b then 1 / 2 else 0)
    (hd : ∀ b, deriv (fun s => (c b s).1) (t b) ≠ 0)
    (hfix : ∀ b, (c b (t b)).2 ≠ 0 → ∀ y, N.band i (bif b then 1 / 2 else 0, y) ∉ P) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, Reaches P β γ ∧ range γ = N.core i := by
  have hπ := Real.pi_pos
  -- the band in which the first arc runs over the first half turn
  obtain ⟨ε, hε, hεd⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      0 < ε * deriv (fun s => (c false s).1) (t false) :=
    (hd false).lt_or_gt.elim (fun h => ⟨-1, .inr rfl, by linarith⟩)
      fun h => ⟨1, .inl rfl, by linarith⟩
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  set e : ℝ × ℝ → F := fun q => N.band i (ε * q.1, q.2) with he'
  have he : N.IsCircleBand e i := ⟨ε, 1, 0, hε, .inl rfl, fun q => by simp [he']⟩
  have hband := he.isAnnularBand
  obtain ⟨k, hk, hkt⟩ : ∃ k : ℝ, (∀ x y, e (ε * x + k, y) = N.band i (x, y)) ∧
      ε * (1 / 2) + k = 1 / 2 := by
    rcases hε with rfl | rfl
    · exact ⟨0, fun x y => by simp [he'], by norm_num⟩
    · refine ⟨1, fun x y => ?_, by norm_num⟩
      simp only [he']
      rw [← (N.isAnnularBand i).apply_add_int (-1 * (-1 * x + 1)) y 1]
      congr 2; push_cast; ring
  set c₀ : ℝ → ℝ × ℝ := fun s => (ε * (c false s).1, (c false s).2)
  set c₁ : ℝ → ℝ × ℝ := fun s => (ε * (c true s).1 + k, (c true s).2)
  have hc₀ : ∀ᶠ s in 𝓝 (t false), β s = e (c₀ s) := (hcβ false).mono fun s hs => by
    simp [hs, c₀, he', ← mul_assoc, hε2]
  have hc₁ : ∀ᶠ s in 𝓝 (t true), β s = e (c₁ s) := (hcβ true).mono fun s hs => by
    rw [hs, ← hk (c true s).1 (c true s).2]
  have hc₀c : ContinuousAt c₀ (t false) :=
    (continuousAt_const.mul (hc false).fst).prodMk (hc false).snd
  have hc₁c : ContinuousAt c₁ (t true) :=
    ((continuousAt_const.mul (hc true).fst).add continuousAt_const).prodMk (hc true).snd
  have hc₀t : (c₀ (t false)).1 = 0 := by simp [c₀, hc1]
  have hc₁t : (c₁ (t true)).1 = 1 / 2 := by simp only [c₁, hc1, cond_true]; exact hkt
  set d₁ := deriv (fun s => (c₁ s).1 - 1 / 2) (t true) with hd₁
  have hd₁0 : d₁ ≠ 0 := by
    rw [hd₁, deriv_sub_const]
    show deriv (fun s => ε * (c true s).1 + k) (t true) ≠ 0
    rw [deriv_add_const, deriv_const_mul _ (differentiableAt_of_deriv_ne_zero (hd true))]
    exact mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) (hd true)
  have hd₀ : 0 < deriv (fun s => (c₀ s).1) (t false) := by
    show 0 < deriv (fun s => ε * (c false s).1) (t false)
    rwa [deriv_const_mul _ (differentiableAt_of_deriv_ne_zero (hd false))]
  -- the meetings
  have hβc := β.contMDiff_toFun.continuous
  have hgraph : ∀ b, β (t b) ∈ N.graph := fun b => by
    cases b
    · rw [hc₀.self_of_nhds, ← Prod.mk.eta (p := c₀ _), hc₀t, he.mem_graph_iff]; simp
    · rw [hc₁.self_of_nhds, ← Prod.mk.eta (p := c₁ _), hc₁t, he.mem_graph_iff]
      exact .inr (by rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.sin_pi])
  have hoff : ∀ s, s ∈ Ioo (t false) (t true) ∨ s ∈ Ioo (t true) (t false + 1) → β s ∉ N.graph := by
    intro s hs hg
    obtain ⟨b, m, rfl⟩ := hev s hg
    cases b <;> rcases hs with ⟨l1, l2⟩ | ⟨l1, l2⟩
    all_goals
      have u1 : (-1 : ℝ) < m := by linarith
      have u2 : (m : ℝ) < 1 := by linarith
      norm_cast at u1 u2
      obtain rfl : m = 0 := by omega
      simp at l1 l2
    all_goals linarith
  -- the two pushes
  have hright : ∀ᶠ s in 𝓝[>] (t false), β s ∈ e '' (Ioo 0 (1 / 2) ×ˢ univ) := by
    filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos hd₀ hc₀t).filter_mono
        nhdsWithin_le_nhds, hc₀.filter_mono nhdsWithin_le_nhds,
      (hc₀c.fst.eventually (gt_mem_nhds (show (c₀ (t false)).1 < 1 / 2 by
        rw [hc₀t]; norm_num))).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with s hs hse hsh (hst : t false < s)
    rw [sign_pos (sub_pos.2 hst), sign_eq_one_iff] at hs
    exact ⟨c₀ s, ⟨⟨hs, hsh⟩, trivial⟩, hse.symm⟩
  obtain ⟨q₀, g₀, hg₀, hm₀, hs₀, hq₀⟩ := he.exists_push_strip hβc h₀
    ((β.injOn_Ico _).mono (Icc_subset_Ico_right h₁))
    (fun s hs => hoff s (.inl hs)) (y₀ := (c₀ (t false)).2) (y₁ := (c₁ (t true)).2)
    (by rw [hc₀.self_of_nhds, ← hc₀t]) (by rw [hc₁.self_of_nhds, ← hc₁t]) hright
  have hd₁pos : 0 < d₁ := by
    refine hd₁0.lt_or_gt.resolve_left fun hneg => ?_
    obtain ⟨s, hs, hse, hsh, hst, hsI⟩ :=
      (((eventually_nhdsWithin_sign_eq_of_deriv_neg (f := fun s => (c₁ s).1 - 1 / 2) hneg
          (by rw [hc₁t]; norm_num)).filter_mono nhdsWithin_le_nhds).and
        ((hc₁.filter_mono nhdsWithin_le_nhds).and
        (((hc₁c.fst.eventually (gt_mem_nhds (show (c₁ (t true)).1 < 1 by
          rw [hc₁t]; norm_num))).filter_mono nhdsWithin_le_nhds).and
        ((eventually_mem_nhdsWithin (s := Iio (t true))).and (Ioo_mem_nhdsLT h₀))))).exists
    rw [sign_pos (sub_pos.2 (show s < t true from hst)), sign_eq_one_iff] at hs
    refine disjoint_left.1 hq₀ (hm₀ hsI) ⟨((c₁ s).1 - 1, (c₁ s).2), ⟨⟨by linarith, by linarith⟩,
      trivial⟩, ?_⟩
    rw [hse, show ((c₁ s).1 - 1, (c₁ s).2) = ((c₁ s).1 + ((-1 : ℤ) : ℝ), (c₁ s).2) by
      push_cast; ring_nf, hband.apply_add_int]
  set e₂ : ℝ × ℝ → F := fun q => e (q.1 + 1 / 2, q.2) with he₂'
  have he₂ : N.IsCircleBand e₂ i := he.half_turn
  have hper : ∀ y : ℝ, e (1, y) = e (0, y) := fun y => by
    rw [show ((1 : ℝ), y) = ((0 : ℝ) + ((1 : ℤ) : ℝ), y) by simp, hband.apply_add_int]
  have hS₂ : e₂ '' (Ioo 0 (1 / 2) ×ˢ univ) = e '' (Ioo (1 / 2) 1 ×ˢ univ) := by
    rw [image_half_turn, zero_add, add_halves]
  have hS₁ : e₂ '' (Ioo (-1 / 2) 0 ×ˢ univ) = e '' (Ioo 0 (1 / 2) ×ˢ univ) := by
    rw [image_half_turn, zero_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num]
  have hright₂ : ∀ᶠ s in 𝓝[>] (t true), β s ∈ e₂ '' (Ioo 0 (1 / 2) ×ˢ univ) := by
    rw [hS₂]
    filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos
        (f := fun s => (c₁ s).1 - 1 / 2) hd₁pos (by rw [hc₁t]; norm_num)).filter_mono
        nhdsWithin_le_nhds, hc₁.filter_mono nhdsWithin_le_nhds,
      (hc₁c.fst.eventually (gt_mem_nhds (show (c₁ (t true)).1 < 1 by
        rw [hc₁t]; norm_num))).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with s hs hse hsh (hst : t true < s)
    rw [sign_pos (sub_pos.2 hst), sign_eq_one_iff] at hs
    exact ⟨c₁ s, ⟨⟨by linarith, hsh⟩, trivial⟩, hse.symm⟩
  have hend : β (t false + 1) = e₂ (1 / 2, (c₀ (t false)).2) := by
    show _ = e (1 / 2 + 1 / 2, _)
    rw [β.periodic (t false), hc₀.self_of_nhds, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, hper,
      ← hc₀t]
  obtain ⟨q₁, g₁, hg₁, hm₁, hs₁, hq₁⟩ := he₂.exists_push_strip hβc (b := t false + 1) h₁
    ((β.injOn_Ico _).mono (Icc_subset_Ico_right (by linarith)))
    (fun s hs => hoff s (.inr hs)) (y₀ := (c₁ (t true)).2)
    (by show _ = e (0 + 1 / 2, _); rw [hc₁.self_of_nhds, zero_add, ← hc₁t]) hend hright₂
  have hne : q₀ ≠ q₁ := by
    obtain ⟨s, hs⟩ := exists_between h₀
    intro hqq
    refine disjoint_left.1 hq₁ (hqq ▸ hg₀.mapsTo (hm₀ hs)) ?_
    rw [hS₁]
    exact hs₀ s hs
  have hPgraph : P ⊆ N.graph := fun x hx => by
    obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 (hP hx)
    exact mem_iUnion.2 ⟨k, hk⟩
  have hdq : ∀ q, Disjoint (N.quarter q) P := fun q =>
    disjoint_left.2 fun x hxq hx => N.notMem_graph_of_mem_quarter hxq (hPgraph hx)
  obtain ⟨γ, hγ, hγs⟩ := exists_reaches β
    ((hg₁.isSmoothlyIsotopicToId (hdq q₁)).comp (hg₀.isSmoothlyIsotopicToId (hdq q₀)))
  have hnear : ∀ b, ∀ᶠ s in 𝓝 (t b), γ s = β s := fun b => by
    have hq : ∀ q, β (t b) ∉ N.quarter q := fun q h => N.notMem_graph_of_mem_quarter h (hgraph b)
    filter_upwards [hβc.continuousAt.eventually (hg₀.eventually_eq_self (hq q₀)),
      hβc.continuousAt.eventually (hg₁.eventually_eq_self (hq q₁))] with s h0 h1
    rw [hγs, comp_apply, h0, h1]
  have harc₀ : ∀ s ∈ Ioo (t false) (t true), γ s ∈ e '' (Ioo 0 (1 / 2) ×ˢ univ) := fun s hs => by
    rw [hγs, comp_apply,
      hg₁.apply_of_notMem fun h => hne (eq_of_mem_quarter N (hg₀.mapsTo (hm₀ hs)) h)]
    exact hs₀ s hs
  have harc₁ : ∀ s ∈ Ioo (t true) (t false + 1),
      γ s ∈ e '' (Ioo (1 / 2) 1 ×ˢ univ) := fun s hs => by
    rw [hγs, comp_apply, hg₀.apply_of_notMem fun h => hne (eq_of_mem_quarter N h (hm₁ hs))]
    exact hS₂ ▸ hs₁ s hs
  -- the ends made flat
  obtain ⟨δ, hδ, hδt, hδax, hδarc⟩ := he.exists_reaches_flat hP (γ := γ) (τ := t)
    (c := fun b => bif b then c₁ else c₀) (by rintro (_ | _) <;> assumption)
    (by
      rintro (_ | _)
      exacts [(hnear false).mp (hc₀.mono fun s h h' => h'.trans h),
        (hnear true).mp (hc₁.mono fun s h h' => h'.trans h)])
    (by rintro (_ | _) <;> assumption)
    (by
      rintro (_ | _)
      · exact hd₀.ne'
      · show deriv (fun s => (c₁ s).1) (t true) ≠ 0
        rw [← deriv_sub_const (1 / 2)]; exact hd₁0)
    (by
      rintro (_ | _) hy y
      · exact fun h => hfix false hy y (by simpa [he'] using h)
      · refine fun h => hfix true hy y ?_
        show N.band i (1 / 2, y) ∈ P
        rwa [← hk (1 / 2) y, hkt])
  -- the arcs straightened
  obtain ⟨ρ, hρ, hr⟩ := he.exists_reaches_of_strips hP h₀ h₁ (hδt false) (hδt true) (hδax false)
    (hδax true) (fun s hs => hδarc s _ _ (harc₀ s hs)) fun s hs => hδarc s _ _ (harc₁ s hs)
  exact ⟨ρ, hγ.trans (hδ.trans hρ), hr⟩

/-- **The parallel.** A closed curve meeting the necklace twice, at each neighbour of a circle in a
crossing outside the pinned circles or in the vertex across the fibre, is carried onto the circle
by an isotopy fixing the pinned circles, of which that circle is none. -/
theorem exists_reaches_core {i : ZMod n} {J : Set (ZMod n)} (hi : i ∉ J)
    {β : SimpleClosedCurve (𝓡 2) F} {t : Bool → ℝ} (h₀ : t false < t true)
    (h₁ : t true < t false + 1) (hev : ∀ s, β s ∈ N.graph → ∃ b, ∃ m : ℤ, s = t b + m)
    (hpt : ∀ b, N.IsCrossing β (t b) (bif b then i + 1 else i - 1) ∧
        β (t b) ∉ ⋃ j ∈ J, N.core j ∨
      β (t b) = N.band i (bif b then 1 / 2 else 0, 0) ∧ ∃ c : ℝ → ℝ × ℝ, ContinuousAt c (t b) ∧
        (∀ᶠ s in 𝓝 (t b), β s = N.band i (c s)) ∧ deriv (fun s => (c s).1) (t b) ≠ 0) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, Reaches (⋃ j ∈ J, N.core j) β γ ∧ range γ = N.core i := by
  set P : Set F := ⋃ j ∈ J, N.core j
  set nbr : Bool → ZMod n := fun b => bif b then i + 1 else i - 1 with hnbr
  have hne : ∀ b, nbr b ≠ nbr (!b) := by
    rintro (_ | _) <;> simp [hnbr, add_one_ne_sub_one N, (add_one_ne_sub_one N i).symm]
  -- the slides
  have hg : ∀ b, ∃ g : F → F, IsSmoothlyIsotopicToId (𝓡 2) P g ∧
      (∀ k z, g z ∈ N.core k ↔ z ∈ N.core k) ∧
      (∀ k, k ≠ nbr b → ∀ z ∈ N.core k, g z = z) ∧
      (∀ᶠ z in 𝓝 (N.band i (bif !b then 1 / 2 else 0, 0)), g z = z) ∧
      ((N.IsCrossing β (t b) (nbr b) ∧ β (t b) ∉ P → g (β (t b)) ∈ range (N.band i)) ∧
        (¬(N.IsCrossing β (t b) (nbr b) ∧ β (t b) ∉ P) → g = id)) := fun b => by
    by_cases h : N.IsCrossing β (t b) (nbr b) ∧ β (t b) ∉ P
    · obtain ⟨g, h1, h2, h3, h4, h5⟩ := exists_slide_crossing h.1 h.2
      exact ⟨g, h1, h2, h3, h4, fun _ => h5, fun h' => absurd h h'⟩
    · exact ⟨id, .id P, fun _ _ => Iff.rfl, fun _ _ _ _ => rfl, .of_forall fun _ => rfl,
        fun h' => absurd h' h, fun _ => rfl⟩
  choose g hgP hgc hgk hgv hgm hgid using hg
  obtain ⟨γ, hγ, hγs⟩ := exists_reaches β ((hgP true).comp (hgP false))
  have hcc : ∀ k z, g true (g false z) ∈ N.core k ↔ z ∈ N.core k := fun k z => by
    rw [hgc, hgc]
  have hev' : ∀ s, γ s ∈ N.graph → ∃ b, ∃ m : ℤ, s = t b + m := fun s hs => hev s (by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hs
    rw [hγs, comp_apply, hcc] at hk
    exact mem_iUnion.2 ⟨k, hk⟩)
  have hloc : ∀ b, ∃ c : ℝ → ℝ × ℝ, ContinuousAt c (t b) ∧
      (∀ᶠ s in 𝓝 (t b), γ s = N.band i (c s)) ∧ (c (t b)).1 = (bif b then 1 / 2 else 0) ∧
      deriv (fun s => (c s).1) (t b) ≠ 0 ∧
      ((c (t b)).2 ≠ 0 → nbr b ∉ J) := fun b => by
    by_cases hcr : N.IsCrossing β (t b) (nbr b) ∧ β (t b) ∉ P
    · have hcr' : N.IsCrossing γ (t b) (nbr b) := by
        have := hcr.1.comp_isotopic ((hgP true).comp (hgP false)) hcc
        rwa [show (fun s => (g true ∘ g false) (β s)) = γ.toFun from funext fun s => (hγs s).symm]
          at this
      have hb : γ (t b) ∈ range (N.band i) := by
        cases b
        · rw [hγs, comp_apply, hgk true (nbr false) (hne false) _
            ((hgc _ _ _).2 (hcr.1.mem_core_iff.2 rfl))]
          exact hgm false hcr
        · rw [hγs, comp_apply, hgk false (nbr true) (hne true) _ (hcr.1.mem_core_iff.2 rfl)]
          exact hgm true hcr
      obtain ⟨p, hp⟩ := hb
      have hpm : N.band i p ∈ N.core (nbr b) := hp ▸ hcr'.mem_core_iff.2 rfl
      obtain ⟨m, hpx⟩ : ∃ m : ℤ, p.1 = (bif b then 1 / 2 else 0) + m := by
        rcases N.mem_band_iff.1 hpm with ⟨-, h⟩ | ⟨⟨m, hm⟩, h⟩ | ⟨⟨m, hm⟩, h⟩
        · have := congrArg N.plane h
          cases b <;> simp [hnbr, N.plane_sub_one, N.plane_add_one] at this
        · cases b
          · exact ⟨m, by simpa using hm⟩
          · exact absurd h (add_one_ne_sub_one N i)
        · cases b
          · exact absurd h.symm (add_one_ne_sub_one N i)
          · exact ⟨m, hm⟩
      set k : ℤ := bif b then 1 else 0 with hk
      have hk2 : ((k : ℝ) / 2) = bif b then 1 / 2 else 0 := by cases b <;> simp [hk]
      have he : N.IsCircleBand (fun q => N.band i (1 * q.1 + k / 2, 1 * q.2)) i :=
        ⟨1, 1, k, .inl rfl, .inl rfl, fun _ => rfl⟩
      obtain ⟨c, hc, hce, hct, hcd⟩ := he.exists_coord_fibre hcr' (y := p.2) (by
        simp only [one_mul, zero_add, hk2]
        rw [← hp, show p = ((bif b then 1 / 2 else 0) + (m : ℝ), p.2) from Prod.ext hpx rfl,
          (N.isAnnularBand i).apply_add_int])
      refine ⟨fun s => ((c s).1 + k / 2, (c s).2),
        (hc.continuousAt.fst.add continuousAt_const).prodMk
        hc.continuousAt.snd, hce.mono fun s hs => hs.trans (by simp), by simp [hct, hk2], ?_,
        fun _ h => hcr.2 (mem_biUnion h (hcr.1.mem_core_iff.2 rfl))⟩
      rwa [deriv_add_const]
    · obtain ⟨hb, c, hc, hce, hcd⟩ := (hpt b).resolve_left hcr
      obtain ⟨hy, m, hm⟩ := (N.isAnnularBand i).injective_mod _ _
        (hce.self_of_nhds.symm.trans hb)
      simp only at hy hm
      refine ⟨fun s => ((c s).1 + m, (c s).2), (hc.fst.add continuousAt_const).prodMk hc.snd, ?_,
        hm.symm, by rwa [deriv_add_const], fun h => absurd hy h⟩
      have hfix : ∀ᶠ z in 𝓝 (β (t b)), g true (g false z) = z := by
        rw [hb]
        cases b
        · rw [hgid false hcr]; exact hgv true
        · rw [hgid true hcr]; exact hgv false
      filter_upwards [hce, β.contMDiff_toFun.continuous.continuousAt.eventually hfix] with s h1 h2
      rw [hγs, comp_apply, h2, h1, (N.isAnnularBand i).apply_add_int]
  choose c hc hcγ hc1 hcd hcJ using hloc
  obtain ⟨δ, hδ, hr⟩ := exists_reaches_core_of_fibres (P := P)
    (biUnion_mono (fun j hj (h : j = i) => hi (h ▸ hj)) fun _ _ => subset_rfl) h₀ h₁ hev' hc hcγ
    hc1 hcd fun b hy y hm => by
      obtain ⟨k, hk, hkm⟩ := mem_iUnion₂.1 hm
      rcases eq_or_eq_of_mem_core hkm with rfl | rfl
      exacts [hi hk, hcJ b hy hk]
  exact ⟨δ, hγ.trans hδ, hr⟩

end Canon.Necklace

end
