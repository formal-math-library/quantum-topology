/-
Slabs of a family of tangle diagrams that keep their morphism: slabs one above the other, slabs
read with other marks, slabs that have a word at the time, slabs all of whose levels are regular
or carry one node, and thin slabs round the level of one mark.
-/
import Canon.Lemmas.Tangle.MorseEvents
import Canon.Lemmas.Tangle.MorseWordStatics
import Canon.Lemmas.Tangle.MorseWordStable

/-!
# Slabs that keep their morphism

Let `G` be a smooth family of tangles with marks `𝓜 u` at the time `u`. The slab between the
heights `p` and `q` keeps its morphism near the time `e` (`TangleB.IsBandStable G e 𝓜 p q`) when
the words that the members in Morse position read in it near `e` give one morphism of the ribbon
category. This file gives the slabs that keep their morphism for reasons of the word calculus
alone: nothing happens in them at the time `e`.

* `TangleB.IsBandStable.trans`: two such slabs one above the other make one.
* `TangleB.IsBandStable.congr_marks`: marks that are read in the same way may be exchanged.
* `TangleB.isBandStable_of_isWordIn`: a slab that has a word at the time `e` keeps its morphism,
  because it reads the same word at the nearby times.
* `TangleB.isBandStable_of_forall_level`: so does a slab without marks all of whose levels are
  regular or carry one node.
* `TangleB.IsMarkAt.exists_isBandStable`: so do the thin slabs round the level of one mark.
-/

open Set Filter Autonomous.WordCat
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-- Two slabs one above the other that keep their morphisms make a slab that keeps its
morphism. -/
theorem IsBandStable.trans {G : ℝ → TangleB a c} {e : ℝ} {𝓜 : ℝ → List (Mark a c)}
    {p q r : ℝ} (h : IsBandStable G e 𝓜 p q) (h' : IsBandStable G e 𝓜 q r) (hpq : p ≤ q)
    (hqr : q ≤ r) : IsBandStable G e 𝓜 p r := by
  obtain ⟨ε₁, hε₁, h1⟩ := h
  obtain ⟨ε₂, hε₂, h2⟩ := h'
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun u v hu hv hmu hmv => ?_⟩
  obtain ⟨l, m, W, W', hW, hW', hup, huq, hvp, -, hwu, hwv, heq⟩ :=
    h1 u v (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)) hmu hmv
  obtain ⟨m', l', V, V', hV, hV', huq', hur, -, hvr, hwu', hwv', heq'⟩ :=
    h2 u v (hu.trans_le (min_le_right _ _)) (hv.trans_le (min_le_right _ _)) hmu hmv
  -- the two slabs read the same word at the middle level
  obtain rfl : m = m' := huq.unique huq'
  refine ⟨l, l', W ++ V, W' ++ V', hW.append hV, hW'.append hV', hup, hur, hvp, hvr,
    hwu.append hpq hqr hwu', hwv.append hpq hqr hwv', ?_⟩
  rw [RibbonCat.ofWord_append hW hV, RibbonCat.ofWord_append hW' hV', heq, heq']

/-- Marks that are read in the same way in the slab may be exchanged. -/
theorem IsBandStable.congr_marks {G : ℝ → TangleB a c} {e : ℝ} {𝓜 𝓜' : ℝ → List (Mark a c)}
    {p q : ℝ} (h : IsBandStable G e 𝓜 p q)
    (hM : ∀ᶠ u in 𝓝 e, IsMorseAt G u → ∀ w, (G u).IsWordIn 0 (G u).width p q (𝓜 u) w ↔
      (G u).IsWordIn 0 (G u).width p q (𝓜' u) w) : IsBandStable G e 𝓜' p q := by
  obtain ⟨ε₁, hε₁, h1⟩ := h
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.eventually_nhds_iff.1 hM
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun u v hu hv hmu hmv => ?_⟩
  obtain ⟨l, l', W, W', hW, hW', hup, huq, hvp, hvq, hwu, hwv, heq⟩ :=
    h1 u v (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)) hmu hmv
  have hu' : dist u e < ε₂ := by
    rw [Real.dist_eq]
    exact hu.trans_le (min_le_right _ _)
  have hv' : dist v e < ε₂ := by
    rw [Real.dist_eq]
    exact hv.trans_le (min_le_right _ _)
  exact ⟨l, l', W, W', hW, hW', hup, huq, hvp, hvq, (h2 hu' hmu W).1 hwu, (h2 hv' hmv W').1 hwv,
    heq⟩

/-- A slab that has a word at the time `e` keeps its morphism. -/
theorem isBandStable_of_isWordIn {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e p q : ℝ}
    {M : List (Mark a c)} {w : List (Slab RibbonCat.sig)} (hpq : p ≤ q) (hp : 0 ≤ p)
    (hq : q ≤ (G e).height) (h : (G e).IsWordIn 0 (G e).width p q M w) :
    IsBandStable G e (fun _ => M) p q := by
  -- the bottom and the top level of the slab are regular at the time `e`
  obtain ⟨l, hl⟩ : ∃ l, (G e).IsLevelWord 0 (G e).width p l := by
    obtain ⟨zs, ws, -, hr, -, -, ho⟩ := h
    exact (ho p (left_mem_Icc.2 hpq) fun hmem => lt_irrefl p (hr p hmem).1).1
  obtain ⟨l', hl'⟩ : ∃ l', (G e).IsLevelWord 0 (G e).width q l' := by
    obtain ⟨zs, ws, -, hr, -, -, ho⟩ := h
    exact (ho q (right_mem_Icc.2 hpq) fun hmem => lt_irrefl q (hr q hmem).2).1
  have hpath : IsPath l w l' := h.isPath hpq hp hq hl hl'
  -- the two levels and the word persist
  have hev : ∀ z₀ ∈ Icc 0 (G e).height, ∀ l₀, (G e).IsLevelWord 0 (G e).width z₀ l₀ →
      ∀ᶠ u in 𝓝 e, (G u).IsLevelWord 0 (G u).width z₀ l₀ := by
    intro z₀ hz₀ l₀ h0
    have ht : Tendsto (fun u : ℝ => (u, z₀)) (𝓝 e) (𝓝 (e, z₀)) :=
      (Continuous.prodMk_left z₀).tendsto e
    filter_upwards [ht.eventually (h0.eventually hG)] with u hu
    rw [hG.width_eq u e]
    exact hu hz₀
  have hw : ∀ᶠ u in 𝓝 e, (G u).IsWordIn 0 (G u).width p q M w := by
    filter_upwards [h.eventually hG hpq hp hq] with u hu
    rw [hG.width_eq u e]
    exact hu
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1
    (((hev p ⟨hp, hpq.trans hq⟩ l hl).and (hev q ⟨hp.trans hpq, hq⟩ l' hl')).and hw)
  refine ⟨ε, hε, fun u v hu hv _ _ => ?_⟩
  obtain ⟨⟨hup, huq⟩, hwu⟩ := hall (y := u) (by rw [Real.dist_eq]; exact hu)
  obtain ⟨⟨hvp, hvq⟩, hwv⟩ := hall (y := v) (by rw [Real.dist_eq]; exact hv)
  exact ⟨l, l', w, w, hpath, hpath, hup, huq, hvp, hvq, hwu, hwv, rfl⟩

/-- A slab without marks all of whose levels at the time `e` are regular or carry one node keeps
its morphism. -/
theorem isBandStable_of_forall_level {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e p q : ℝ}
    {M : List (Mark a c)} (hpq : p ≤ q) (hp : 0 ≤ p) (hq : q ≤ (G e).height)
    (hl : ∃ l, (G e).IsLevelWord 0 (G e).width p l)
    (hl' : ∃ l, (G e).IsLevelWord 0 (G e).width q l)
    (h : ∀ z ∈ Icc p q, (∃ l, (G e).IsLevelWord 0 (G e).width z l) ∨
      ∃ s, (G e).IsLayerAt 0 (G e).width z s)
    (hM : ∀ m ∈ M, m.height (G e) ∉ Icc p q) : IsBandStable G e (fun _ => M) p q := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨l', hl'⟩ := hl'
  obtain ⟨w, hw⟩ := exists_isWordIn hpq hp hq hl hl' h
  exact isBandStable_of_isWordIn hG hpq hp hq ((IsWordIn.congr_marks hM).2 hw)

/-- Thin slabs round the level of one mark keep their morphism. -/
theorem IsMarkAt.exists_isBandStable {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e z : ℝ}
    {M : List (Mark a c)} {m : Mark a c} {ws : List (Slab RibbonCat.sig)} (hm : m ∈ M)
    (h : (G e).IsMarkAt 0 (G e).width z m ws)
    (huniq : ∀ m' ∈ M, m'.height (G e) = z → m' = m) (hz : 0 < z ∧ z < (G e).height) :
    ∃ δ > 0, ∀ p q : ℝ, z - δ < p → p < z → z < q → q < z + δ →
      IsBandStable G e (fun _ => M) p q := by
  have hmz : m.height (G e) = z := h.2.2.1
  -- the other levels near the mark are regular
  obtain ⟨l, -, hreg⟩ := h.exists_eventually_nhds hz
  -- and carry no mark of the list
  have hmarks : ∀ᶠ z' in 𝓝 z, ∀ m' ∈ M, m'.height (G e) = z' → m' = m := by
    have ht : Tendsto (fun z' : ℝ => (e, z')) (𝓝 z) (𝓝 (e, z)) :=
      (Continuous.prodMk_right e).tendsto z
    exact ht.eventually (eventually_forall_mark_height_eq_imp hG (P := (· = m)) huniq)
  obtain ⟨δ₀, hδ₀, hall⟩ := Metric.eventually_nhds_iff.1 (hreg.and hmarks)
  refine ⟨min δ₀ (min z ((G e).height - z)),
    lt_min hδ₀ (lt_min hz.1 (sub_pos.2 hz.2)), fun p q hp1 hp2 hq1 hq2 => ?_⟩
  have hδz : min δ₀ (min z ((G e).height - z)) ≤ z :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδh : min δ₀ (min z ((G e).height - z)) ≤ (G e).height - z :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hp0 : 0 ≤ p := (sub_nonneg.2 hδz).trans hp1.le
  have hqh : q ≤ (G e).height := hq2.le.trans (le_sub_iff_add_le'.1 hδh)
  refine isBandStable_of_isWordIn hG (hp2.trans hq1).le hp0 hqh
    (w := ws) ⟨[z], [ws], List.pairwise_singleton _ _, fun z' hz' => ?_, ?_, by simp,
      fun z' hz' hn => ?_⟩
  · rw [List.mem_singleton.1 hz']
    exact ⟨hp2, hq1⟩
  · exact List.Forall₂.cons (Or.inr ⟨m, hm, h, huniq⟩) List.Forall₂.nil
  · have hne : z' ≠ z := fun e' => hn (List.mem_singleton.2 e')
    have hd : dist z' z < δ₀ := by
      rw [Real.dist_eq, abs_lt]
      have h3 := min_le_left δ₀ (min z ((G e).height - z))
      constructor <;> linarith [hz'.1, hz'.2]
    obtain ⟨h4, h5⟩ := hall hd
    refine ⟨⟨l, h4 hne⟩, fun m' hm' hh => hne ?_⟩
    rw [← hh, h5 m' hm' hh, hmz]

end TangleB
