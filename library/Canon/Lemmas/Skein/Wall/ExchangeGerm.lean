/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ExchangeChartExists
import Canon.Lemmas.Skein.Wall.ExchangePicture
import Canon.Lemmas.Skein.Wall.ExchangeWindow
import Canon.Lemmas.Skein.Wall.ThinBand
import Canon.Lemmas.Skein.Wall.ThinWidth
import Canon.Lemmas.Skein.Wall.VerticalArc
import Canon.Lemmas.Skein.Wall.WallArcChart
import Canon.Lemmas.Skein.Wall.WallComponents

/-!
# Two close wall points of a germ in good position

A germ of a tangle in good position with respect to a wall, with a vertical realisation, and two
of its wall points over different points of one component of the wall, close in height and
isolated in height from the other wall points of that component: the germ has two changes of
heights, one keeping the order of the heights of the wall points and one reversing the order of
the two points only, with vertical realisations which differ by an exchange of heights on the
wall.

The proof puts the pieces together.  One wall chart contains the two base points; in a wall
chart with the same domain the shadows of the two cores near the wall are two parallel lines
(an exchange chart); inside two windows of parameters around the wall points, disjoint modulo
the period, the framing of the given realisation is made the vertical band over the two arcs of
the exchange chart; the thin bands of the new framing are tangles which cross the wall
vertically, for all small widths; and the two pictures are read in the exchange chart.

## Main results

* `Skein.KRel.exists_isWallHeightExchange_of_isCoreGood`: the two changes of heights and the
  two vertical realisations.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-! ### Two close wall points of a germ in good position -/

/-- **Two close wall points of a germ in good position.**  Let `(c, a)` be a germ of a tangle
in good position which has a vertical realisation, and `p₁` above `p₂` two of its wall points
over different points of one component of the wall, with `32 (z₁ - z₂) ≤ L` and no other wall
point of that component with height within `L` of `z₂`.  Then there are changes of heights `Φ₁`,
keeping the order of the heights of the wall points, and `Φ₂`, reversing the order of `p₁` and
`p₂` only, and vertical realisations `T₁` of `Φ₁ ∘ (c, a)` and `T₂` of `Φ₂ ∘ (c, a)` such that
`T₂` is `T₁` with the heights of the two crossings exchanged on the wall. -/
theorem exists_isWallHeightExchange_of_isCoreGood [T2Space S] (hE : Module.finrank ℝ E = 2)
    {o : Manifold.Orientation I S} {W : Set S} (hW : IsWallCurve I W)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a)
    {σ : Fin m → Bool → ℤˣ} {T₀ : StatedSurfaceTangle I S}
    (hT₀ : IsVerticalRealisation I W c a σ T₀)
    {k₁ k₂ : Fin n ⊕ Fin m} {s₁ s₂ L : ℝ}
    (hs₁ : s₁ ∈ coreDom (n := n) (m := m) k₁) (hs₂ : s₂ ∈ coreDom (n := n) (m := m) k₂)
    (hw₁ : (core c a k₁ s₁).1 ∈ W) (hw₂ : (core c a k₂ s₂).1 ∈ W)
    (hcomp : connectedComponentIn W (core c a k₁ s₁).1 =
      connectedComponentIn W (core c a k₂ s₂).1)
    (hne : (core c a k₁ s₁).1 ≠ (core c a k₂ s₂).1)
    (hlt : (core c a k₂ s₂).2 < (core c a k₁ s₁).2)
    (hclose : 32 * ((core c a k₁ s₁).2 - (core c a k₂ s₂).2) ≤ L)
    (hiso : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ W →
      connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k₂ s₂).1 →
      |(core c a k s).2 - (core c a k₂ s₂).2| ≤ L → SameParam k k₁ s s₁ ∨ SameParam k k₂ s s₂) :
    ∃ (Φ₁ Φ₂ : S → ℝ → ℝ) (T₁ T₂ : StatedSurfaceTangle I S),
      IsFibreHeightChange I Φ₁ ∧ IsFibreHeightChange I Φ₂ ∧
      (∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
        (core c a k s).1 ∈ W → (core c a k' s').1 ∈ W →
        connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k' s').1 →
        (core c a k s).2 < (core c a k' s').2 →
        (heightMap Φ₁ (core c a k s)).2 < (heightMap Φ₁ (core c a k' s')).2) ∧
      (∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
        (core c a k s).1 ∈ W → (core c a k' s').1 ∈ W →
        connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k' s').1 →
        (core c a k s).2 < (core c a k' s').2 →
        ¬(SameParam k k₂ s s₂ ∧ SameParam k' k₁ s' s₁) →
        (heightMap Φ₂ (core c a k s)).2 < (heightMap Φ₂ (core c a k' s')).2) ∧
      (heightMap Φ₂ (core c a k₁ s₁)).2 < (heightMap Φ₂ (core c a k₂ s₂)).2 ∧
      IsVerticalRealisation I W (fun i q => heightMap Φ₁ (c i q))
        (fun j q => heightMap Φ₁ (a j q)) σ T₁ ∧
      IsVerticalRealisation I W (fun i q => heightMap Φ₂ (c i q))
        (fun j q => heightMap Φ₂ (a j q)) σ T₂ ∧
      StatedTangle.IsWallHeightExchange o W T₁ T₂ := by
  have htr := hgood.isCoreTransverse
  have hchart := hW.exists_isWallChart hE o
  have hL : 0 < L := by linarith
  -- the framing of the given vertical realisation
  obtain ⟨c₀, a₀, w₀, hw₀, hF₀, -, hT₀eq, hvc₀, hva₀, hdist₀⟩ := hT₀
  rw [hT₀eq] at hdist₀
  have hg₀ := hF₀.isTangleGerm_right
  have hc₀ := hF₀.sameCores
  -- one wall chart over the two base points
  obtain ⟨e₀, ψ₀, hψ₀, hx₂, hx₁⟩ := hW.exists_isWallChart_of_mem_connectedComponentIn hE o hw₂
    (hcomp ▸ mem_connectedComponentIn hw₁)
  -- windows of parameters around the two wall points
  obtain ⟨δ₁, hδ₁, hwin₁⟩ := htr.exists_pos_forall_mem_Icc hchart hg hψ₀ hs₁ hx₁ hw₁
  obtain ⟨δ₂, hδ₂, hwin₂⟩ := htr.exists_pos_forall_mem_Icc hchart hg hψ₀ hs₂ hx₂ hw₂
  -- the two parameters are different modulo the period
  have hint₁ := hψ₀.mem_interior_coreDom hg hs₁ hx₁
  have hint₂ := hψ₀.mem_interior_coreDom hg hs₂ hx₂
  have hmod : k₁ = k₂ → ∀ z : ℤ, s₂ - s₁ ≠ z := by
    rintro rfl z hz
    apply hne
    have hs₂' : s₂ = s₁ + z := by linarith
    rcases k₁ with i | j
    · rw [core_inl, core_inl, hs₂', apply_add_int_of_periodic (hg.closed.2.1 i) z s₁ 0]
    · rw [coreDom_inr, interior_Icc] at hint₁ hint₂
      have hz0 : z = 0 := by
        have h5 : ((-1 : ℤ) : ℝ) < z := by
          push_cast
          linarith [hint₁.2, hint₂.1]
        have h6 : (z : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast
          linarith [hint₁.1, hint₂.2]
        have h7 : -1 < z := by exact_mod_cast h5
        have h8 : z < 1 := by exact_mod_cast h6
        omega
      subst hz0
      rw [Int.cast_zero, add_zero] at hs₂'
      rw [hs₂']
  obtain ⟨d, hd, hdz⟩ : ∃ d : ℝ, 0 < d ∧ (k₁ = k₂ → ∀ z : ℤ, d ≤ |s₂ - s₁ - z|) := by
    by_cases hk : k₁ = k₂
    · exact ⟨|s₂ - s₁ - round (s₂ - s₁)|, abs_pos.2 (sub_ne_zero.2 (hmod hk _)),
        fun _ z => round_le _ z⟩
    · exact ⟨1, one_pos, fun h => absurd h hk⟩
  obtain ⟨δ, hδ, hδ₁', hδ₂', hδd, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ d / 3 ∧
      δ ≤ 1 / 3 :=
    ⟨min (min δ₁ δ₂) (min (d / 3) (1 / 3)),
      lt_min (lt_min hδ₁ hδ₂) (lt_min (by positivity) (by norm_num)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hJ₁ : Icc (s₁ - δ) (s₁ + δ) ⊆ Icc (s₁ - δ₁) (s₁ + δ₁) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hJ₂ : Icc (s₂ - δ) (s₂ + δ) ⊆ Icc (s₂ - δ₂) (s₂ + δ₂) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hdisj : k₁ = k₂ → ∀ s ∈ Icc (s₁ - δ) (s₁ + δ), ∀ z : ℤ,
      s + (z : ℝ) ∉ Icc (s₂ - δ) (s₂ + δ) := by
    intro hk s hs z hz
    have h1 := hdz hk z
    have h2 : |s₂ - s₁ - z| ≤ 2 * δ := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2, hz.1, hz.2]
    linarith
  -- the exchange chart
  obtain ⟨e, ψ, lam, α₁, β₁, α₂, β₂, ζ₁, ζ₂, hψ, hsrc_eq, hlam, hcoord, hchartE, hs₁', hsub₁,
      hs₂', hsub₂, hζ₁, hζ₂⟩ :=
    exists_isExchangeChart hψ₀ hg htr hs₁ hs₂ hx₁ hx₂ hw₁ hw₂ hne
      (h := (core c a k₂ s₂).2) (L := L)
      (fun k s hs hsW hsrc hh => hiso k s hs hsW
        (connectedComponentIn_eq (inter_source_subset_connectedComponentIn
          hψ₀.isFibreChart.target_eq hψ₀.mem_wall_iff hw₂ hx₂ ⟨hsW, hsrc⟩)).symm hh)
      (Ioo_mem_nhds (by linarith : s₁ - δ < s₁) (by linarith : s₁ < s₁ + δ))
      (Ioo_mem_nhds (by linarith : s₂ - δ < s₂) (by linarith : s₂ < s₂ + δ))
      (κ := L / 32) (by positivity)
  have hαβ₁ : α₁ ≤ β₁ := (hs₁'.1.trans hs₁'.2).le
  have hαβ₂ : α₂ ≤ β₂ := (hs₂'.1.trans hs₂'.2).le
  have hα₁ : s₁ - δ < α₁ := (hsub₁ (left_mem_Icc.2 hαβ₁)).1
  have hβ₁ : β₁ < s₁ + δ := (hsub₁ (right_mem_Icc.2 hαβ₁)).2
  have hα₂ : s₂ - δ < α₂ := (hsub₂ (left_mem_Icc.2 hαβ₂)).1
  have hβ₂ : β₂ < s₂ + δ := (hsub₂ (right_mem_Icc.2 hαβ₂)).2
  have hdom₁ : Icc (s₁ - δ) (s₁ + δ) ⊆ interior (coreDom (n := n) (m := m) k₁) := fun s hs =>
    (hwin₁ s (hJ₁ hs)).1
  have hdom₂ : Icc (s₂ - δ) (s₂ + δ) ⊆ interior (coreDom (n := n) (m := m) k₂) := fun s hs =>
    (hwin₂ s (hJ₂ hs)).1
  -- the framing made vertical along the first arc
  obtain ⟨c₁, a₁, w₁, hw₁', hF₁, hv₁, hfix₁⟩ :=
    exists_framingHomotopic_vertical_arc hψ hg₀ k₁ hα₁ hαβ₁ hβ₁ (by linarith) hdom₁
      (fun s hs => by
        rw [hc₀ k₁ s (interior_subset (hdom₁ hs)), hsrc_eq]
        exact (hwin₁ s (hJ₁ hs)).2.1)
      (fun s hs => hψ.deriv_chart_core_ne_zero_of_sameCores hg₀ hc₀ hsrc_eq hlam hcoord
        (hdom₁ hs) (hwin₁ s (hJ₁ hs)).2.1 (hwin₁ s (hJ₁ hs)).2.2.1)
  have hg₁ := hF₁.isTangleGerm_right
  have hc₁ : SameCores c₁ c a₁ a := hF₁.sameCores.trans hc₀
  -- the framing made vertical along the second arc
  obtain ⟨c₂, a₂, w₂, hw₂', hF₂, hv₂, hfix₂⟩ :=
    exists_framingHomotopic_vertical_arc hψ hg₁ k₂ hα₂ hαβ₂ hβ₂ (by linarith) hdom₂
      (fun s hs => by
        rw [hc₁ k₂ s (interior_subset (hdom₂ hs)), hsrc_eq]
        exact (hwin₂ s (hJ₂ hs)).2.1)
      (fun s hs => hψ.deriv_chart_core_ne_zero_of_sameCores hg₁ hc₁ hsrc_eq hlam hcoord
        (hdom₂ hs) (hwin₂ s (hJ₂ hs)).2.1 (hwin₂ s (hJ₂ hs)).2.2.1)
  have hg₂ := hF₂.isTangleGerm_right
  have hc₂ : SameCores c₂ c a₂ a := hF₂.sameCores.trans hc₁
  have hF : FramingHomotopic I (I.boundary S) c c₂ a a₂ := (hF₀.trans hF₁).trans hF₂
  -- the thin bands of the new framings cross the wall vertically
  obtain ⟨v₁, hv₁pos, hvc₁⟩ :=
    exists_pos_forall_isVerticalCrossing_of_vertical_arc hchart hW.isClosed hg₁
      (htr.of_sameCores_on hg hc₁) (k := k₁) hα₁.le hαβ₁ hβ₁.le hdom₁
      (fun s hs hsW => by
        rw [hc₁ k₁ s (interior_subset (hdom₁ hs))] at hsW
        rw [(hwin₁ s (hJ₁ hs)).2.2.2 hsW]
        exact hs₁') hw₁'
      (fun s hs t ht => by
        rw [hF₁.sameCores k₁ s (interior_subset (hdom₁ (Ioo_subset_Icc_self (hsub₁ hs))))]
        exact hv₁ s hs t ht) hfix₁ hw₀
      (fun w hw hww₀ =>
        have h3 := isVerticalCrossing_thinBand_of_le_all hw hww₀ ⟨hvc₀, hva₀, hdist₀⟩
        ⟨h3.1, h3.2.1⟩)
  obtain ⟨v₂, hv₂pos, hvc₂⟩ :=
    exists_pos_forall_isVerticalCrossing_of_vertical_arc hchart hW.isClosed hg₂
      (htr.of_sameCores_on hg hc₂) (k := k₂) hα₂.le hαβ₂ hβ₂.le hdom₂
      (fun s hs hsW => by
        rw [hc₂ k₂ s (interior_subset (hdom₂ hs))] at hsW
        rw [(hwin₂ s (hJ₂ hs)).2.2.2 hsW]
        exact hs₂') hw₂'
      (fun s hs t ht => by
        rw [hF₂.sameCores k₂ s (interior_subset (hdom₂ (Ioo_subset_Icc_self (hsub₂ hs))))]
        exact hv₂ s hs t ht) hfix₂ hv₁pos hvc₁
  -- the thin bands of the new framing are tangles
  obtain ⟨ε, hε, hTε⟩ := hg₂.isTangleGermFamily_const.exists_pos_forall_isTangleParam_thinBand
  obtain ⟨w', hw', hw'₁, hw'₂, hw'v, hw'ε⟩ : ∃ w' : ℝ, 0 < w' ∧ w' ≤ w₁ ∧ w' ≤ w₂ ∧ w' ≤ v₂ ∧
      w' ≤ ε :=
    ⟨min (min w₁ w₂) (min v₂ ε), lt_min (lt_min hw₁' hw₂') (lt_min hv₂pos hε),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine exists_isWallHeightExchange_of_isExchangeChart hE hW hψ hg hgood hF
    (Ioo_subset_Icc_self hs₁') (Ioo_subset_Icc_self hs₂') hw₁ hw₂ hlt hclose hchartE hζ₁ hζ₂
    hiso hw' (fun s hs t ht => ?_) (fun s hs t ht => ?_)
    (fun w hw hww' => hTε 0 (left_mem_Icc.2 zero_le_one) w hw (hww'.trans hw'ε))
    (fun w hw hww' => hvc₂ w hw (hww'.trans hw'v)) σ
  · have hsJ : s ∈ Icc (s₁ - δ) (s₁ + δ) := Ioo_subset_Icc_self (hsub₁ hs)
    have hk : k₁ ≠ k₂ ∨ ∀ z : ℤ, s + (z : ℝ) ∉ Ioo (s₂ - δ) (s₂ + δ) := by
      by_cases hk : k₁ = k₂
      · exact Or.inr fun z hz => hdisj hk s hsJ z (Ioo_subset_Icc_self hz)
      · exact Or.inl hk
    rw [hfix₂ k₁ s hk t, hv₁ s hs t (ht.trans hw'₁), hc₀ k₁ s (interior_subset (hdom₁ hsJ))]
  · have hsJ : s ∈ Icc (s₂ - δ) (s₂ + δ) := Ioo_subset_Icc_self (hsub₂ hs)
    rw [hv₂ s hs t (ht.trans hw'₂), hc₁ k₂ s (interior_subset (hdom₂ hsJ))]

end Skein.KRel
