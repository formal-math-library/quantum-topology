/-
Two nodes of a member of a family of tangle diagrams at one height: the members in Morse
position near it read one of the two words of the interchange relation.
-/
import Canon.Lemmas.Tangle.MarkMove
import Canon.Lemmas.Tangle.HeightLevels

/-!
# Two nodes at one height

In a family of tangles with generic heights a level of a member may carry two nodes of the
diagram, at two different points of the plane. At the nearby times the two nodes lie at two
heights, and when the member is in Morse position these heights are different: the diagram
reads the slab of one node and then the slab of the other, in one of the two orders. The two
words are the two sides of the interchange relation of the words of slabs.

* `TangleB.IsNode.isNodeOver`: a node of the diagram of a member of a family lies over a node of
  its projection.
* `TangleB.exists_isWordIn_of_isNode_isNode`: the two words, in a window of the plane.
* `TangleB.exists_isWordIn_width_of_isNode_isNode`: the two words, in the whole width.
-/

open Set Filter Autonomous.WordCat
open scoped Topology

namespace TangleB

variable {a c : ℕ} {G : ℝ → TangleB a c}

/-- A node of the diagram of a member of a family of tangles lies over a node of the projection
of the family at that time. -/
theorem IsNode.isNodeOver {u : ℝ} {q : ℝ × ℝ} {g : Gen RibbonCat.sig} (h : (G u).IsNode q g) :
    IsNodeOver G u q := by
  cases g with
  | box g =>
    obtain ⟨j, hj, j', hj', hq, hq', hne, -⟩ := h
    rw [← hq]
    exact isNodeOver_of_mem_jets hj
      (Or.inr ⟨j', hj', fun h' => hne (by rw [h']), hq'.trans hq.symm⟩)
  | cup s =>
    obtain ⟨κ, t, ht, hq, h0, -⟩ := h
    rw [← hq]
    exact isNodeOver_of_mem_jets ((G u).comp_mem_jets κ ht) (Or.inl h0)
  | cap s =>
    obtain ⟨κ, t, ht, hq, h0, -⟩ := h
    rw [← hq]
    exact isNodeOver_of_mem_jets ((G u).comp_mem_jets κ ht) (Or.inl h0)

/-- **Two nodes at one height, in a window.**  Let the level `z₀` of the member `G e` of a
smooth family, strictly between the faces of the box, carry in the window from `x₀` to `x₁`
exactly two nodes, of kinds `g` at the abscissa `xa` and `g'` at the abscissa `xb > xa`, and
let `L`, `M`, `R` be the sign words of the level on the left of the two nodes, between them and
on their right. Then for all heights `a' < z₀ < b'` close to `z₀` the levels of the window
`[x₀, x₁] × [a', b']` of `G e` other than the level `z₀` are regular, and at the times near
`e` at which the family is in Morse position the window reads one of the two words of the
interchange relation: first `g`, then `g'`, or first `g'`, then `g`. -/
theorem exists_isWordIn_of_isNode_isNode (hG : IsSmoothFamily G) {e x₀ x₁ xa xb z₀ : ℝ}
    {g g' : Gen RibbonCat.sig} {L M R : List Bool}
    (hx : (G e).IsNode (xa, z₀) g) (hy : (G e).IsNode (xb, z₀) g')
    (hclear : (G e).IsClearLevel x₀ x₁ z₀) (hx₀ : x₀ < xa) (hxy : xa < xb) (hx₁ : xb < x₁)
    (hL : (G e).IsStrandWord x₀ xa z₀ L) (hM : (G e).IsStrandWord xa xb z₀ M)
    (hR : (G e).IsStrandWord xb x₁ z₀ R) (hz : 0 < z₀ ∧ z₀ < (G e).height) :
    ∃ δ > 0, ∀ a' b' : ℝ, z₀ - δ < a' → a' < z₀ → z₀ < b' → b' < z₀ + δ →
      (∀ z ∈ Icc a' b', z ≠ z₀ → ∃ l, (G e).IsLevelWord x₀ x₁ z l) ∧
      ∀ᶠ u in 𝓝 e, IsMorseAt G u →
        (G u).IsWordIn x₀ x₁ a' b' []
            [⟨L, g, M ++ (g'.dom ++ R)⟩, ⟨L ++ (g.cod ++ M), g', R⟩] ∨
          (G u).IsWordIn x₀ x₁ a' b' []
            [⟨L ++ (g.dom ++ M), g', R⟩, ⟨L, g, M ++ (g'.cod ++ R)⟩] := by
  -- the window is cut between the two nodes, just on the right of the first
  obtain ⟨xm, hm₁, hm₂, hM₂, hM₁, hmc⟩ := hM.exists_cut_left hxy
  have hxm₀ : x₀ < xm := hx₀.trans hm₁
  have hxm₁ : xm < x₁ := hm₂.trans hx₁
  have hlay₁ : (G e).IsLayerAt x₀ xm z₀ ⟨L, g, []⟩ :=
    ⟨fun j hj hjz => ⟨(hclear j hj hjz).1, hmc j hj hjz⟩, xa, hx₀, hm₁, hx, hL, hM₁⟩
  have hlay₂ : (G e).IsLayerAt xm x₁ z₀ ⟨M, g', R⟩ :=
    ⟨fun j hj hjz => ⟨hmc j hj hjz, (hclear j hj hjz).2⟩, xb, hm₂, hx₁, hy, hM₂, hR⟩
  -- each node persists in its window
  obtain ⟨ζ₁, hc₁, he₁, hev₁⟩ := hlay₁.exists_eventually hG hz
  obtain ⟨ζ₂, hc₂, he₂, hev₂⟩ := hlay₂.exists_eventually hG hz
  obtain ⟨ε, hε, hbox⟩ := Metric.eventually_nhds_iff.1 (hev₁.and hev₂)
  have hbox' : ∀ u z : ℝ, |u - e| < ε → |z - z₀| < ε →
      ((z = ζ₁ u → (G u).IsLayerAt x₀ xm z ⟨L, g, []⟩) ∧
        (z < ζ₁ u → (G u).IsLevelWord x₀ xm z (L ++ (g.dom ++ []))) ∧
        (ζ₁ u < z → (G u).IsLevelWord x₀ xm z (L ++ (g.cod ++ [])))) ∧
      (z = ζ₂ u → (G u).IsLayerAt xm x₁ z ⟨M, g', R⟩) ∧
        (z < ζ₂ u → (G u).IsLevelWord xm x₁ z (M ++ (g'.dom ++ R))) ∧
        (ζ₂ u < z → (G u).IsLevelWord xm x₁ z (M ++ (g'.cod ++ R))) := by
    intro u z hu hz'
    exact hbox (y := (u, z)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hu hz')
  refine ⟨min ε (min z₀ ((G e).height - z₀)), lt_min hε (lt_min hz.1 (sub_pos.2 hz.2)),
    fun a' b' ha' ha hb hb' => ?_⟩
  have hδ₁ := min_le_left ε (min z₀ ((G e).height - z₀))
  have hδ₂ := (min_le_right ε (min z₀ ((G e).height - z₀))).trans (min_le_left _ _)
  have hδ₃ := (min_le_right ε (min z₀ ((G e).height - z₀))).trans (min_le_right _ _)
  have ha0 : 0 ≤ a' := by linarith
  have hbh : b' ≤ (G e).height := by linarith
  have hnear : ∀ z ∈ Icc a' b', |z - z₀| < ε := fun z hz' => by
    rw [abs_lt]
    exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  refine ⟨fun z hz' hne => ?_, ?_⟩
  · -- the levels of `G e`
    obtain ⟨⟨-, k1, k2⟩, -, k3, k4⟩ := hbox' e z (by simpa using hε) (hnear z hz')
    rw [he₁] at k1 k2
    rw [he₂] at k3 k4
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨_, (k1 hlt).append (k3 hlt) hxm₀ hxm₁⟩
    · exact ⟨_, (k2 hgt).append (k4 hgt) hxm₀ hxm₁⟩
  · -- the members in Morse position near `e`
    have hu₀ : ∀ᶠ u in 𝓝 e, |u - e| < ε := by
      have := Metric.ball_mem_nhds e hε
      filter_upwards [this] with u hu
      rwa [Metric.mem_ball, Real.dist_eq] at hu
    have hu₁ : ∀ᶠ u in 𝓝 e, ζ₁ u ∈ Ioo a' b' :=
      hc₁.eventually_mem (Ioo_mem_nhds (he₁ ▸ ha) (he₁ ▸ hb))
    have hu₂ : ∀ᶠ u in 𝓝 e, ζ₂ u ∈ Ioo a' b' :=
      hc₂.eventually_mem (Ioo_mem_nhds (he₂ ▸ ha) (he₂ ▸ hb))
    filter_upwards [hu₀, hu₁, hu₂] with u hu h1 h2 hmorse
    have hheight : (G u).height = (G e).height := hG.height_eq u e
    have key := fun z (hz' : z ∈ Icc a' b') => hbox' u z hu (hnear z hz')
    have nomark : ∀ z : ℝ, ∀ m ∈ ([] : List (Mark a c)), m.height (G u) ≠ z :=
      fun _ _ hm => absurd hm List.not_mem_nil
    -- the two nodes lie at different heights
    have hne : ζ₁ u ≠ ζ₂ u := by
      intro heq
      obtain ⟨-, x', -, hx', hn', -⟩ := (key (ζ₁ u) ⟨h1.1.le, h1.2.le⟩).1.1 rfl
      obtain ⟨-, x'', hx'', -, hn'', -⟩ := (key (ζ₁ u) ⟨h1.1.le, h1.2.le⟩).2.1 heq
      have := congrArg Prod.fst (hmorse.level _ _ hn'.isNodeOver hn''.isNodeOver rfl)
      exact absurd (hx'.trans hx'') (by rw [show x' = x'' from this]; exact lt_irrefl _)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- the first node is the lower one
      have hc : ζ₁ u < (ζ₁ u + ζ₂ u) / 2 ∧ (ζ₁ u + ζ₂ u) / 2 < ζ₂ u :=
        ⟨by linarith, by linarith⟩
      have hIcc₁ : Icc a' ((ζ₁ u + ζ₂ u) / 2) ⊆ Icc a' b' :=
        Icc_subset_Icc_right (hc.2.trans h2.2).le
      have hIcc₂ : Icc ((ζ₁ u + ζ₂ u) / 2) b' ⊆ Icc a' b' :=
        Icc_subset_Icc_left (h1.1.trans hc.1).le
      have w₁ : (G u).IsWordIn x₀ xm a' ((ζ₁ u + ζ₂ u) / 2) [] [⟨L, g, []⟩] :=
        isWordIn_of_isItemAt ⟨h1.1, hc.1⟩
          (isItemAt_nil_iff.2 ⟨_, (key _ ⟨h1.1.le, h1.2.le⟩).1.1 rfl, rfl⟩) fun z hz' hzne => by
            rcases lt_or_gt_of_ne hzne with h | h
            · exact ⟨⟨_, (key z (hIcc₁ hz')).1.2.1 h⟩, nomark z⟩
            · exact ⟨⟨_, (key z (hIcc₁ hz')).1.2.2 h⟩, nomark z⟩
      have w₂ : (G u).IsWordIn xm x₁ a' ((ζ₁ u + ζ₂ u) / 2) [] [] :=
        isWordIn_nil fun z hz' =>
          ⟨⟨_, (key z (hIcc₁ hz')).2.2.1 (hz'.2.trans_lt hc.2)⟩, nomark z⟩
      have w₃ : (G u).IsWordIn x₀ xm ((ζ₁ u + ζ₂ u) / 2) b' [] [] :=
        isWordIn_nil fun z hz' =>
          ⟨⟨_, (key z (hIcc₂ hz')).1.2.2 (hc.1.trans_le hz'.1)⟩, nomark z⟩
      have w₄ : (G u).IsWordIn xm x₁ ((ζ₁ u + ζ₂ u) / 2) b' [] [⟨M, g', R⟩] :=
        isWordIn_of_isItemAt ⟨hc.2, h2.2⟩
          (isItemAt_nil_iff.2 ⟨_, (key _ ⟨h2.1.le, h2.2.le⟩).2.1 rfl, rfl⟩) fun z hz' hzne => by
            rcases lt_or_gt_of_ne hzne with h | h
            · exact ⟨⟨_, (key z (hIcc₂ hz')).2.2.1 h⟩, nomark z⟩
            · exact ⟨⟨_, (key z (hIcc₂ hz')).2.2.2 h⟩, nomark z⟩
      have l₂ := (key a' ⟨le_rfl, (ha.trans hb).le⟩).2.2.1 h2.1
      have l₃ := (key _ (hIcc₂ ⟨le_rfl, (hc.2.trans h2.2).le⟩)).1.2.2 hc.1
      have lower := w₁.addRight w₂ l₂ hxm₀ hxm₁ (h1.1.trans hc.1).le ha0
        (by rw [hheight]; linarith [h2.2])
      have upper := w₄.addLeft w₃ l₃ hxm₀ hxm₁ (hc.2.trans h2.2).le
        (ha0.trans (h1.1.trans hc.1).le) (by rw [hheight]; exact hbh)
      have both := IsWordIn.append (h1.1.trans hc.1).le (hc.2.trans h2.2).le lower upper
      refine Or.inl ?_
      simpa [Slab.addRight, Slab.addLeft] using both
    · -- the second node is the lower one
      have hc : ζ₂ u < (ζ₂ u + ζ₁ u) / 2 ∧ (ζ₂ u + ζ₁ u) / 2 < ζ₁ u :=
        ⟨by linarith, by linarith⟩
      have hIcc₁ : Icc a' ((ζ₂ u + ζ₁ u) / 2) ⊆ Icc a' b' :=
        Icc_subset_Icc_right (hc.2.trans h1.2).le
      have hIcc₂ : Icc ((ζ₂ u + ζ₁ u) / 2) b' ⊆ Icc a' b' :=
        Icc_subset_Icc_left (h2.1.trans hc.1).le
      have w₁ : (G u).IsWordIn xm x₁ a' ((ζ₂ u + ζ₁ u) / 2) [] [⟨M, g', R⟩] :=
        isWordIn_of_isItemAt ⟨h2.1, hc.1⟩
          (isItemAt_nil_iff.2 ⟨_, (key _ ⟨h2.1.le, h2.2.le⟩).2.1 rfl, rfl⟩) fun z hz' hzne => by
            rcases lt_or_gt_of_ne hzne with h | h
            · exact ⟨⟨_, (key z (hIcc₁ hz')).2.2.1 h⟩, nomark z⟩
            · exact ⟨⟨_, (key z (hIcc₁ hz')).2.2.2 h⟩, nomark z⟩
      have w₂ : (G u).IsWordIn x₀ xm a' ((ζ₂ u + ζ₁ u) / 2) [] [] :=
        isWordIn_nil fun z hz' =>
          ⟨⟨_, (key z (hIcc₁ hz')).1.2.1 (hz'.2.trans_lt hc.2)⟩, nomark z⟩
      have w₃ : (G u).IsWordIn xm x₁ ((ζ₂ u + ζ₁ u) / 2) b' [] [] :=
        isWordIn_nil fun z hz' =>
          ⟨⟨_, (key z (hIcc₂ hz')).2.2.2 (hc.1.trans_le hz'.1)⟩, nomark z⟩
      have w₄ : (G u).IsWordIn x₀ xm ((ζ₂ u + ζ₁ u) / 2) b' [] [⟨L, g, []⟩] :=
        isWordIn_of_isItemAt ⟨hc.2, h1.2⟩
          (isItemAt_nil_iff.2 ⟨_, (key _ ⟨h1.1.le, h1.2.le⟩).1.1 rfl, rfl⟩) fun z hz' hzne => by
            rcases lt_or_gt_of_ne hzne with h | h
            · exact ⟨⟨_, (key z (hIcc₂ hz')).1.2.1 h⟩, nomark z⟩
            · exact ⟨⟨_, (key z (hIcc₂ hz')).1.2.2 h⟩, nomark z⟩
      have l₂ := (key a' ⟨le_rfl, (ha.trans hb).le⟩).1.2.1 h1.1
      have l₃ := (key _ (hIcc₂ ⟨le_rfl, (hc.2.trans h1.2).le⟩)).2.2.2 hc.1
      have lower := w₁.addLeft w₂ l₂ hxm₀ hxm₁ (h2.1.trans hc.1).le ha0
        (by rw [hheight]; linarith [h1.2])
      have upper := w₄.addRight w₃ l₃ hxm₀ hxm₁ (hc.2.trans h1.2).le
        (ha0.trans (h2.1.trans hc.1).le) (by rw [hheight]; exact hbh)
      have both := IsWordIn.append (h2.1.trans hc.1).le (hc.2.trans h1.2).le lower upper
      refine Or.inr ?_
      simpa [Slab.addRight, Slab.addLeft] using both

/-- A node of a diagram lies strictly between the two vertical sides of the box. -/
private theorem IsNode.fst_mem_Ioo {T : TangleB a c} {q : ℝ × ℝ} {g : Gen RibbonCat.sig}
    (h : T.IsNode q g) : 0 < q.1 ∧ q.1 < T.width := by
  have key : ∃ j ∈ T.jets, proj j.1 = q := by
    cases g with
    | box g =>
      obtain ⟨j, hj, -, -, hq, -⟩ := h
      exact ⟨j, hj, hq⟩
    | cup s =>
      obtain ⟨κ, t, ht, hq, -⟩ := h
      exact ⟨_, T.comp_mem_jets κ ht, hq⟩
    | cap s =>
      obtain ⟨κ, t, ht, hq, -⟩ := h
      exact ⟨_, T.comp_mem_jets κ ht, hq⟩
  obtain ⟨j, hj, rfl⟩ := key
  exact T.fst_mem_Ioo_of_mem_jets hj

/-- **Two nodes at one height.**  Let a level of the member `G e` of a smooth family, strictly
between the faces of the box, carry exactly two nodes `x` and `y` of the diagram, of kinds `g`
and `g'`, with `x` on the left of `y`, and let `L`, `M`, `R` be the sign words of the level on
the left of the two nodes, between them and on their right. Then for all heights `a'` below
and `b'` above the level and close to it, the other levels of `G e` between `a'` and `b'` are
regular, and at the times near `e` at which the family is in Morse position the slab of the
diagram between the heights `a'` and `b'` reads one of the two words of the interchange
relation: first `g`, then `g'`, or first `g'`, then `g`. -/
theorem exists_isWordIn_width_of_isNode_isNode (hG : IsSmoothFamily G) {e : ℝ} {x y : ℝ × ℝ}
    {g g' : Gen RibbonCat.sig} {L M R : List Bool}
    (hx : (G e).IsNode x g) (hy : (G e).IsNode y g') (hxy : x.1 < y.1) (hz : x.2 = y.2)
    (hL : (G e).IsStrandWord 0 x.1 x.2 L) (hM : (G e).IsStrandWord x.1 y.1 x.2 M)
    (hR : (G e).IsStrandWord y.1 (G e).width x.2 R) (h0 : 0 < x.2 ∧ x.2 < (G e).height) :
    ∃ δ > 0, ∀ a' b' : ℝ, x.2 - δ < a' → a' < x.2 → x.2 < b' → b' < x.2 + δ →
      (∀ z ∈ Icc a' b', z ≠ x.2 → ∃ l, (G e).IsLevelWord 0 (G e).width z l) ∧
      ∀ᶠ u in 𝓝 e, IsMorseAt G u →
        (G u).IsWordIn 0 (G u).width a' b' []
            [⟨L, g, M ++ (g'.dom ++ R)⟩, ⟨L ++ (g.cod ++ M), g', R⟩] ∨
          (G u).IsWordIn 0 (G u).width a' b' []
            [⟨L ++ (g.dom ++ M), g', R⟩, ⟨L, g, M ++ (g'.cod ++ R)⟩] := by
  have hy' : (G e).IsNode (y.1, x.2) g' := by
    rw [hz]
    exact hy
  obtain ⟨δ, hδ, H⟩ := exists_isWordIn_of_isNode_isNode hG (x₀ := 0) (x₁ := (G e).width)
    (xa := x.1) (xb := y.1) (z₀ := x.2) hx hy' ((G e).isClearLevel_zero_width x.2)
    hx.fst_mem_Ioo.1 hxy hy.fst_mem_Ioo.2 hL hM hR h0
  refine ⟨δ, hδ, fun a' b' h1 h2 h3 h4 => ⟨(H a' b' h1 h2 h3 h4).1, ?_⟩⟩
  filter_upwards [(H a' b' h1 h2 h3 h4).2] with u hu hmorse
  rw [hG.width_eq u e]
  exact hu hmorse

end TangleB
