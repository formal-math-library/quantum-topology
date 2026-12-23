/-
Statics of the word of a tangle diagram: the levels near a regular level, near a level with one
node and near a mark; windows without items are bundles of strands; the word of a window is a
path; windows side by side; existence of the word; the words of the bottom and top levels of
the box.
-/
import Canon.Lemmas.Tangle.MorseWordBasic
import Canon.Lemmas.Tangle.MorseMark
import Canon.Lemmas.Tangle.MorseTurnLayer
import Canon.Lemmas.Tangle.Family
import Canon.Lemmas.Tangle.ProductWords

/-!
# Statics of the word of a tangle diagram

* `TangleB.IsLevelWord.eventually_nhds`, `TangleB.IsLayerAt.eventually_nhds`,
  `TangleB.IsMarkAt.exists_eventually_nhds`, `TangleB.IsItemAt.exists_eventually_nhds`: the levels
  near a regular level, near a level with one node and near the level of a mark.
* `TangleB.IsWordIn.exists_levelWord`: a window without items is a bundle of strands, all its
  levels read the same word.
* `TangleB.IsWordIn.isPath`: the word of a window is a path from the word of its bottom level to
  the word of its top level.
* `TangleB.IsWordIn.addRight`, `TangleB.IsWordIn.addLeft`: a bundle of strands on the right or on
  the left of a window adds its word to every slab.
* `TangleB.exists_isWordIn`: a window all of whose levels are regular or carry one node has a
  word.
* `TangleB.IsLevelWord.eq_botWord`, `TangleB.IsLevelWord.eq_topWord`: the bottom and top levels
  of the box read the words on the bottom and top lines of the tangle.
-/

open Set Filter Autonomous.WordCat
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-! ### The levels near a level -/

/-- A regular level of a tangle stays regular, with the same word, at the nearby heights of the
box. -/
theorem IsLevelWord.eventually_nhds {T : TangleB a c} {x₀ x₁ z₀ : ℝ} {l : List Bool}
    (h : T.IsLevelWord x₀ x₁ z₀ l) :
    ∀ᶠ z in 𝓝 z₀, z ∈ Icc 0 T.height → T.IsLevelWord x₀ x₁ z l := by
  have h1 := IsLevelWord.eventually (isSmoothFamily_const T) (e := 0) h
  have h2 : Tendsto (fun z : ℝ => ((0 : ℝ), z)) (𝓝 z₀) (𝓝 ((0 : ℝ), z₀)) :=
    (Continuous.prodMk_right (0 : ℝ)).tendsto z₀
  exact h2.eventually h1

/-- Near a level with one node, strictly inside the box, the levels below it are regular and
read the source of its slab, and the levels above it are regular and read the target. -/
theorem IsLayerAt.eventually_nhds {T : TangleB a c} {x₀ x₁ z₀ : ℝ} {s : Slab RibbonCat.sig}
    (h : T.IsLayerAt x₀ x₁ z₀ s) (hz : 0 < z₀ ∧ z₀ < T.height) :
    ∀ᶠ z in 𝓝 z₀, (z < z₀ → T.IsLevelWord x₀ x₁ z s.src) ∧
      (z₀ < z → T.IsLevelWord x₀ x₁ z s.tgt) := by
  obtain ⟨ζ, -, hζ, h1⟩ := IsLayerAt.exists_eventually (isSmoothFamily_const T) (e := 0) h hz
  have h2 : Tendsto (fun z : ℝ => ((0 : ℝ), z)) (𝓝 z₀) (𝓝 ((0 : ℝ), z₀)) :=
    (Continuous.prodMk_right (0 : ℝ)).tendsto z₀
  filter_upwards [h2.eventually h1] with z hz'
  rw [hζ] at hz'
  exact hz'.2

/-- Near the level of a mark, strictly inside the box, all other levels are regular and read
one word, and the slabs of the mark form a loop at this word. -/
theorem IsMarkAt.exists_eventually_nhds {T : TangleB a c} {x₀ x₁ z₀ : ℝ} {m : Mark a c}
    {ws : List (Slab RibbonCat.sig)} (h : T.IsMarkAt x₀ x₁ z₀ m ws)
    (hz : 0 < z₀ ∧ z₀ < T.height) :
    ∃ l : List Bool, IsPath l ws l ∧ ∀ᶠ z in 𝓝 z₀, z ≠ z₀ → T.IsLevelWord x₀ x₁ z l := by
  obtain rfl : m.height T = z₀ := h.2.2.1
  obtain ⟨l, hl, h1⟩ := IsMarkAt.exists_eventually (isSmoothFamily_const T) (e := 0) h hz
  have h2 : Tendsto (fun z : ℝ => ((0 : ℝ), z)) (𝓝 (m.height T)) (𝓝 ((0 : ℝ), m.height T)) :=
    (Continuous.prodMk_right (0 : ℝ)).tendsto _
  exact ⟨l, hl, (h2.eventually h1).mono fun z hz' => hz'.2⟩

/-- Near the level of an item, strictly inside the box, the levels below it are regular and
read one word, the levels above it are regular and read one word, and the slabs of the item form
a path from the first word to the second. -/
theorem IsItemAt.exists_eventually_nhds {T : TangleB a c} {x₀ x₁ z₀ : ℝ} {M : List (Mark a c)}
    {ws : List (Slab RibbonCat.sig)} (h : T.IsItemAt x₀ x₁ M z₀ ws)
    (hz : 0 < z₀ ∧ z₀ < T.height) :
    ∃ l l' : List Bool, IsPath l ws l' ∧ ∀ᶠ z in 𝓝 z₀,
      (z < z₀ → T.IsLevelWord x₀ x₁ z l) ∧ (z₀ < z → T.IsLevelWord x₀ x₁ z l') := by
  rcases h with ⟨-, s, hs, rfl⟩ | ⟨m, -, hm, -⟩
  · exact ⟨s.src, s.tgt, ⟨rfl, rfl⟩, hs.eventually_nhds hz⟩
  · obtain ⟨l, hl, h1⟩ := hm.exists_eventually_nhds hz
    exact ⟨l, l, hl, h1.mono fun z hz' => ⟨fun h2 => hz' h2.ne, fun h2 => hz' h2.ne'⟩⟩

/-! ### Windows without items -/

/-- If all levels of an interval of heights of the box are regular in a window, they all read
the same word. -/
theorem exists_isLevelWord_of_forall {T : TangleB a c} {x₀ x₁ a' b' : ℝ} (ha : 0 ≤ a')
    (hb : b' ≤ T.height) (h : ∀ z ∈ Icc a' b', ∃ l, T.IsLevelWord x₀ x₁ z l) :
    ∃ l, ∀ z ∈ Icc a' b', T.IsLevelWord x₀ x₁ z l := by
  rcases (Icc a' b').eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
  · exact ⟨[], fun z hz => absurd hz (by rw [he]; exact notMem_empty z)⟩
  choose! f hf using h
  have hlc : IsLocallyConstant fun z : Icc a' b' => f z := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have h1 := (hf z z.2).eventually_nhds
    have h2 := (continuous_subtype_val.tendsto z).eventually h1
    filter_upwards [h2] with y hy
    exact (hf y y.2).unique (hy ⟨ha.trans y.2.1, y.2.2.trans hb⟩)
  have : PreconnectedSpace (Icc a' b') := Subtype.preconnectedSpace isPreconnected_Icc
  refine ⟨f z₀, fun z hz => ?_⟩
  have h3 := hlc.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨z₀, hz₀⟩
  rw [← h3]
  exact hf z hz

/-- A window without items is a bundle of strands: all its levels read the same word. -/
theorem IsWordIn.exists_levelWord {T : TangleB a c} {x₀ x₁ a' b' : ℝ} (_hab : a' ≤ b')
    (ha : 0 ≤ a') (hb : b' ≤ T.height) (h : T.IsWordIn x₀ x₁ a' b' [] []) :
    ∃ l : List Bool, ∀ z ∈ Icc a' b', T.IsLevelWord x₀ x₁ z l := by
  obtain ⟨zs, ws, -, -, hf, hw, ho⟩ := h
  have hzs : zs = [] := by
    cases hf with
    | nil => rfl
    | cons h1 h2 =>
      obtain ⟨s, -, rfl⟩ := isItemAt_nil_iff.1 h1
      simp at hw
  subst hzs
  exact exists_isLevelWord_of_forall ha hb fun z hz => (ho z hz List.not_mem_nil).1

/-! ### The word of a window is a path -/

/-- The word of a window is a path from the word of its bottom level to the word of its top
level. -/
theorem IsWordIn.isPath {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {M : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (hab : a' ≤ b') (ha : 0 ≤ a') (hb : b' ≤ T.height)
    (h : T.IsWordIn x₀ x₁ a' b' M w) {l l' : List Bool} (hl : T.IsLevelWord x₀ x₁ a' l)
    (hl' : T.IsLevelWord x₀ x₁ b' l') : IsPath l w l' := by
  obtain ⟨zs, ws, hs, hr, hf, rfl, ho⟩ := h
  have key : ∀ (zs : List ℝ) (ws : List (List (Slab RibbonCat.sig))),
      List.Forall₂ (T.IsItemAt x₀ x₁ M) zs ws → ∀ (a' : ℝ) (l : List Bool), a' ≤ b' → 0 ≤ a' →
      zs.Pairwise (· < ·) → (∀ z ∈ zs, a' < z ∧ z < b') →
      (∀ z ∈ Icc a' b', z ∉ zs → ∃ l, T.IsLevelWord x₀ x₁ z l) → T.IsLevelWord x₀ x₁ a' l →
      IsPath l ws.flatten l' := by
    intro zs ws hf
    induction hf with
    | nil =>
      intro a' l hab ha _ _ ho hl
      obtain ⟨l₀, h0⟩ := exists_isLevelWord_of_forall ha hb fun z hz => ho z hz List.not_mem_nil
      rw [hl.unique (h0 a' (left_mem_Icc.2 hab)), hl'.unique (h0 b' (right_mem_Icc.2 hab))]
      exact rfl
    | @cons z wz zs ws hitem _ ih =>
      intro a' l hab ha hs hr ho hl
      rw [List.pairwise_cons] at hs
      have hz := hr z List.mem_cons_self
      obtain ⟨l₁, l₂, hpath, hev⟩ :=
        hitem.exists_eventually_nhds ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩
      -- the levels below the item read the word of the bottom level
      have hbelow : ∀ y ∈ Ico a' z, T.IsLevelWord x₀ x₁ y l := by
        intro y hy
        obtain ⟨l₀, h0⟩ := exists_isLevelWord_of_forall (a' := a') (b' := y) ha
          (hy.2.le.trans (hz.2.le.trans hb)) fun u hu =>
            ho u ⟨hu.1, hu.2.trans (hy.2.le.trans hz.2.le)⟩ fun hmem => by
              rcases List.mem_cons.1 hmem with rfl | hmem
              · exact absurd hy.2 (not_lt.2 hu.2)
              · exact absurd (hs.1 u hmem) (not_lt.2 (hu.2.trans hy.2.le))
        rw [hl.unique (h0 a' (left_mem_Icc.2 hy.1))]
        exact h0 y (right_mem_Icc.2 hy.1)
      have e1 : l = l₁ := by
        have h1 : ∀ᶠ y in 𝓝[<] z, a' < y :=
          (eventually_gt_nhds hz.1).filter_mono nhdsWithin_le_nhds
        have h2 : ∀ᶠ y in 𝓝[<] z, y < z := self_mem_nhdsWithin
        obtain ⟨y, hy1, hy2, hy3⟩ :=
          (h1.and (h2.and (hev.filter_mono nhdsWithin_le_nhds))).exists
        exact (hbelow y ⟨hy1.le, hy2⟩).unique (hy3.1 hy2)
      -- a regular level just above the item
      obtain ⟨v, hz1, hz2, hz3, hz4⟩ : ∃ v, z < v ∧ v < b' ∧ (∀ z' ∈ zs, v < z') ∧
          T.IsLevelWord x₀ x₁ v l₂ := by
        have h1 : ∀ᶠ y in 𝓝[>] z, y < b' :=
          (eventually_lt_nhds hz.2).filter_mono nhdsWithin_le_nhds
        have h2 : ∀ᶠ y in 𝓝[>] z, z < y := self_mem_nhdsWithin
        have h3 : ∀ᶠ y in 𝓝[>] z, ∀ z' ∈ zs, y < z' :=
          (zs.finite_toSet.eventually_all.mpr fun z' hz' =>
            eventually_lt_nhds (hs.1 z' hz')).filter_mono nhdsWithin_le_nhds
        obtain ⟨y, hy1, hy2, hy3, hy4⟩ :=
          (h1.and (h2.and (h3.and (hev.filter_mono nhdsWithin_le_nhds)))).exists
        exact ⟨y, hy2, hy1, hy3, hy4.2 hy2⟩
      have hpath' : IsPath l₂ ws.flatten l' := by
        refine ih v l₂ hz2.le (ha.trans (hz.1.le.trans hz1.le)) hs.2
          (fun z' hz' => ⟨hz3 z' hz', (hr z' (List.mem_cons_of_mem _ hz')).2⟩)
          (fun y hy hn => ho y ⟨hz.1.le.trans (hz1.le.trans hy.1), hy.2⟩ fun hmem => ?_) hz4
        rcases List.mem_cons.1 hmem with rfl | hmem
        · exact absurd hz1 (not_lt.2 hy.1)
        · exact hn hmem
      rw [List.flatten_cons, e1]
      exact hpath.append hpath'
  exact key zs ws hf a' l hab ha hs hr (fun z hz hn => (ho z hz hn).1) hl

/-! ### Windows side by side -/

/-- Windows side by side, strands on the right: if the right window carries no item and its
bottom level reads the word `l`, the word of the union is the word of the left window with `l`
added on the right of every slab. -/
theorem IsWordIn.addRight {T : TangleB a c} {x₀ x₁ x₂ a' b' : ℝ}
    {w : List (Slab RibbonCat.sig)} {l : List Bool} (h : T.IsWordIn x₀ x₁ a' b' [] w)
    (h' : T.IsWordIn x₁ x₂ a' b' [] []) (hl : T.IsLevelWord x₁ x₂ a' l) (hx : x₀ < x₁)
    (hx' : x₁ < x₂) (hab : a' ≤ b') (ha : 0 ≤ a') (hb : b' ≤ T.height) :
    T.IsWordIn x₀ x₂ a' b' [] (w.map (Slab.addRight l)) := by
  obtain ⟨l₀, h0⟩ := h'.exists_levelWord hab ha hb
  obtain rfl : l = l₀ := hl.unique (h0 a' (left_mem_Icc.2 hab))
  obtain ⟨zs, ws, hs, hr, hf, rfl, ho⟩ := h
  refine ⟨zs, ws.map (List.map (Slab.addRight l)), hs, hr, ?_, by rw [List.map_flatten], ?_⟩
  · refine List.forall₂_map_right_iff.2 (forall₂_imp_of_mem hf fun z hz wz hitem => ?_)
    obtain ⟨s, ⟨hclear, x, hx₀, hx₁, hnode, hL, hR⟩, rfl⟩ := isItemAt_nil_iff.1 hitem
    have hz' := h0 z ⟨(hr z hz).1.le, (hr z hz).2.le⟩
    refine isItemAt_nil_iff.2 ⟨s.addRight l, ⟨fun j hj hjz => ⟨(hclear j hj hjz).1,
      (hz'.1 j hj hjz).2⟩, x, hx₀, hx₁.trans hx', hnode, hL, ?_⟩, rfl⟩
    exact hR.append hz'.2 hx₁ hx' fun j hj hjz => (hclear j hj hjz).2
  · intro z hz hn
    obtain ⟨⟨l₁, h1⟩, -⟩ := ho z hz hn
    exact ⟨⟨l₁ ++ l, h1.append (h0 z hz) hx hx'⟩, fun m hm => absurd hm List.not_mem_nil⟩

/-- Windows side by side, strands on the left: if the left window carries no item and its
bottom level reads the word `l`, the word of the union is the word of the right window with `l`
added on the left of every slab. -/
theorem IsWordIn.addLeft {T : TangleB a c} {x₀ x₁ x₂ a' b' : ℝ}
    {w : List (Slab RibbonCat.sig)} {l : List Bool} (h : T.IsWordIn x₁ x₂ a' b' [] w)
    (h' : T.IsWordIn x₀ x₁ a' b' [] []) (hl : T.IsLevelWord x₀ x₁ a' l) (hx : x₀ < x₁)
    (hx' : x₁ < x₂) (hab : a' ≤ b') (ha : 0 ≤ a') (hb : b' ≤ T.height) :
    T.IsWordIn x₀ x₂ a' b' [] (w.map (Slab.addLeft l)) := by
  obtain ⟨l₀, h0⟩ := h'.exists_levelWord hab ha hb
  obtain rfl : l = l₀ := hl.unique (h0 a' (left_mem_Icc.2 hab))
  obtain ⟨zs, ws, hs, hr, hf, rfl, ho⟩ := h
  refine ⟨zs, ws.map (List.map (Slab.addLeft l)), hs, hr, ?_, by rw [List.map_flatten], ?_⟩
  · refine List.forall₂_map_right_iff.2 (forall₂_imp_of_mem hf fun z hz wz hitem => ?_)
    obtain ⟨s, ⟨hclear, x, hx₀, hx₁, hnode, hL, hR⟩, rfl⟩ := isItemAt_nil_iff.1 hitem
    have hz' := h0 z ⟨(hr z hz).1.le, (hr z hz).2.le⟩
    refine isItemAt_nil_iff.2 ⟨s.addLeft l, ⟨fun j hj hjz => ⟨(hz'.1 j hj hjz).1,
      (hclear j hj hjz).2⟩, x, hx.trans hx₀, hx₁, hnode, ?_, hR⟩, rfl⟩
    exact hz'.2.append hL hx hx₀ fun j hj hjz => (hclear j hj hjz).1
  · intro z hz hn
    obtain ⟨⟨l₁, h1⟩, -⟩ := ho z hz hn
    exact ⟨⟨l ++ l₁, (h0 z hz).append h1 hx hx'⟩, fun m hm => absurd hm List.not_mem_nil⟩

/-! ### Existence of the word -/

/-- A window with regular bottom and top levels, all of whose levels are regular or carry one
node, has a word. -/
theorem exists_isWordIn {T : TangleB a c} {x₀ x₁ a' b' : ℝ} (_hab : a' ≤ b') (ha : 0 ≤ a')
    (hb : b' ≤ T.height) {l l' : List Bool} (hl : T.IsLevelWord x₀ x₁ a' l)
    (hl' : T.IsLevelWord x₀ x₁ b' l')
    (h : ∀ z ∈ Icc a' b', (∃ l, T.IsLevelWord x₀ x₁ z l) ∨ ∃ s, T.IsLayerAt x₀ x₁ z s) :
    ∃ w, T.IsWordIn x₀ x₁ a' b' [] w := by
  -- the levels with a node
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {z | z ∈ Icc a' b' ∧ ∃ s, T.IsLayerAt x₀ x₁ z s} := ⟨_, rfl⟩
  have hSsub : S ⊆ Ioo a' b' := by
    rw [hS]
    rintro z ⟨hz, s, hs⟩
    have h1 : z ≠ a' := fun e => hl.not_isLayerAt s (e ▸ hs)
    have h2 : z ≠ b' := fun e => hl'.not_isLayerAt s (e ▸ hs)
    exact ⟨lt_of_le_of_ne hz.1 (Ne.symm h1), lt_of_le_of_ne hz.2 h2⟩
  -- they do not accumulate
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨z₀, hz₀, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact (s := S) hinf
      isCompact_Icc (hSsub.trans Ioo_subset_Icc_self)
    rw [accPt_iff_frequently] at hacc
    have hev : ∀ᶠ y in 𝓝 z₀, y ≠ z₀ → y ∈ Icc a' b' → ∃ l, T.IsLevelWord x₀ x₁ y l := by
      rcases h z₀ hz₀ with ⟨l₀, h0⟩ | ⟨s, hs⟩
      · filter_upwards [h0.eventually_nhds] with y hy _ hy'
        exact ⟨l₀, hy ⟨ha.trans hy'.1, hy'.2.trans hb⟩⟩
      · have hz₀' : z₀ ∈ Ioo a' b' := hSsub (by rw [hS]; exact ⟨hz₀, s, hs⟩)
        filter_upwards [hs.eventually_nhds ⟨ha.trans_lt hz₀'.1, hz₀'.2.trans_le hb⟩]
          with y hy hne _
        rcases lt_or_gt_of_ne hne with h1 | h1
        · exact ⟨_, hy.1 h1⟩
        · exact ⟨_, hy.2 h1⟩
    refine hacc ?_
    filter_upwards [hev] with y hy hys
    rw [hS] at hys
    obtain ⟨hne, hyI, s, hs⟩ := hys
    obtain ⟨l₁, h1⟩ := hy hne hyI
    exact h1.not_isLayerAt s hs
  -- the slab of each of them
  have hex : ∀ z, ∃ wz, z ∈ S → T.IsItemAt x₀ x₁ [] z wz := by
    intro z
    by_cases hz : z ∈ S
    · rw [hS] at hz
      obtain ⟨-, s, hs⟩ := hz
      exact ⟨[s], fun _ => isItemAt_nil_iff.2 ⟨s, hs, rfl⟩⟩
    · exact ⟨[], fun h' => absurd h' hz⟩
  choose g hg using hex
  refine ⟨((hfin.toFinset.sort (· ≤ ·)).map g).flatten, hfin.toFinset.sort (· ≤ ·),
    (hfin.toFinset.sort (· ≤ ·)).map g, (Finset.sortedLT_sort _).pairwise, fun z hz => ?_, ?_,
    rfl, fun z hz hn => ⟨?_, fun m hm => absurd hm List.not_mem_nil⟩⟩
  · rw [Finset.mem_sort, Set.Finite.mem_toFinset] at hz
    exact hSsub hz
  · refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun z hz => ?_)
    rw [Finset.mem_sort, Set.Finite.mem_toFinset] at hz
    exact hg z hz
  · rw [Finset.mem_sort, Set.Finite.mem_toFinset] at hn
    rcases h z hz with h1 | ⟨s, hs⟩
    · exact h1
    · exact absurd (by rw [hS]; exact ⟨hz, s, hs⟩) hn

/-! ### The bottom and top levels -/

/-- A point of a tangle on the bottom or on the top face of the box is an end point of an
arc. -/
theorem exists_arc_of_mem_jets_of_face (T : TangleB a c) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) (hz : j.1.2.2 = 0 ∨ j.1.2.2 = T.height) :
    ∃ i, j = (T.arc i 0, deriv (T.arc i) 0) ∨ j = (T.arc i 1, deriv (T.arc i) 1) := by
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩
  · rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact ⟨i, Or.inl (by rw [← h0])⟩
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact ⟨i, Or.inr (by rw [h1])⟩
    have hbox := T.arc_mem_openBox i t ⟨h0, h1⟩
    rcases hz with hz | hz
    · exact absurd hz hbox.2.2.2.2.1.ne'
    · exact absurd hz hbox.2.2.2.2.2.ne
  · have hbox := T.circle_mem_openBox k t
    rcases hz with hz | hz
    · exact absurd hz hbox.2.2.2.2.1.ne'
    · exact absurd hz hbox.2.2.2.2.2.ne

/-- The bottom level of the box, if it is regular, reads the word on the bottom line of the
tangle. -/
theorem IsLevelWord.eq_botWord {T : TangleB a c} {l : List Bool}
    (h : T.IsLevelWord 0 T.width 0 l) : l = T.botWord := by
  obtain ⟨-, js, hm, hp, hr, rfl⟩ := h
  have hd := T.deriv_arc_snd_snd_of_bot
  have key : T.faceWord false =
      (js.map fun j => (j.1.1, decide (j.2.2.2 < 0))).map Prod.snd := by
    refine T.faceWord_eq_map_snd false (List.pairwise_map.2 hp) fun x s => ?_
    rw [List.mem_map]
    constructor
    · rintro ⟨j, hj, hjx⟩
      obtain ⟨hjets, hz, -, -⟩ := (hm j).1 hj
      have hreg := hr j hj
      obtain ⟨i, rfl | rfl⟩ := T.exists_arc_of_mem_jets_of_face hjets (Or.inl hz)
      · have hs : s = false := by
          rw [← (Prod.mk.inj hjx).2]
          exact decide_eq_false (not_lt.2 ((hd i).1 hz))
        refine ⟨i, ?_⟩
        rw [hs, if_pos rfl, if_neg Bool.false_ne_true]
        exact Prod.ext (Prod.mk.inj hjx).1 (Prod.ext (T.arc_zero_mem i).2.2.1 hz)
      · have hs : s = true := by
          rw [← (Prod.mk.inj hjx).2]
          exact decide_eq_true (lt_of_le_of_ne ((hd i).2 hz) hreg)
        refine ⟨i, ?_⟩
        rw [hs, if_neg (by decide), if_neg Bool.false_ne_true]
        exact Prod.ext (Prod.mk.inj hjx).1 (Prod.ext (T.arc_one_mem i).2.2.1 hz)
    · rintro ⟨i, hi⟩
      rw [if_neg Bool.false_ne_true] at hi
      cases s
      · rw [if_pos rfl] at hi
        have hz : (T.arc i 0).2.2 = 0 := by rw [hi]
        have hmem : (T.arc i 0, deriv (T.arc i) 0) ∈ js :=
          (hm _).2 ⟨Or.inl ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl⟩, hz, (T.arc_zero_mem i).1,
            (T.arc_zero_mem i).2.1⟩
        refine ⟨_, hmem, Prod.ext (by rw [hi]) ?_⟩
        exact decide_eq_false (not_lt.2 ((hd i).1 hz))
      · rw [if_neg (by decide)] at hi
        have hz : (T.arc i 1).2.2 = 0 := by rw [hi]
        have hmem : (T.arc i 1, deriv (T.arc i) 1) ∈ js :=
          (hm _).2 ⟨Or.inl ⟨i, 1, right_mem_Icc.2 zero_le_one, rfl⟩, hz, (T.arc_one_mem i).1,
            (T.arc_one_mem i).2.1⟩
        refine ⟨_, hmem, Prod.ext (by rw [hi]) ?_⟩
        exact decide_eq_true (lt_of_le_of_ne ((hd i).2 hz) (hr _ hmem))
  unfold botWord
  rw [key, List.map_map]
  rfl

/-- The top level of the box, if it is regular, reads the word on the top line of the tangle. -/
theorem IsLevelWord.eq_topWord {T : TangleB a c} {l : List Bool}
    (h : T.IsLevelWord 0 T.width T.height l) : l = T.topWord := by
  obtain ⟨-, js, hm, hp, hr, rfl⟩ := h
  have hd := T.deriv_arc_snd_snd_of_top
  have key : T.faceWord true =
      (js.map fun j => (j.1.1, decide (j.2.2.2 < 0))).map Prod.snd := by
    refine T.faceWord_eq_map_snd true (List.pairwise_map.2 hp) fun x s => ?_
    rw [List.mem_map]
    constructor
    · rintro ⟨j, hj, hjx⟩
      obtain ⟨hjets, hz, -, -⟩ := (hm j).1 hj
      have hreg := hr j hj
      obtain ⟨i, rfl | rfl⟩ := T.exists_arc_of_mem_jets_of_face hjets (Or.inr hz)
      · have hs : s = true := by
          rw [← (Prod.mk.inj hjx).2]
          exact decide_eq_true (lt_of_le_of_ne ((hd i).1 hz) hreg)
        refine ⟨i, ?_⟩
        rw [hs, if_pos rfl, if_pos rfl]
        exact Prod.ext (Prod.mk.inj hjx).1 (Prod.ext (T.arc_zero_mem i).2.2.1 hz)
      · have hs : s = false := by
          rw [← (Prod.mk.inj hjx).2]
          exact decide_eq_false (not_lt.2 ((hd i).2 hz))
        refine ⟨i, ?_⟩
        rw [hs, if_neg Bool.false_ne_true, if_pos rfl]
        exact Prod.ext (Prod.mk.inj hjx).1 (Prod.ext (T.arc_one_mem i).2.2.1 hz)
    · rintro ⟨i, hi⟩
      rw [if_pos rfl] at hi
      cases s
      · rw [if_neg Bool.false_ne_true] at hi
        have hz : (T.arc i 1).2.2 = T.height := by rw [hi]
        have hmem : (T.arc i 1, deriv (T.arc i) 1) ∈ js :=
          (hm _).2 ⟨Or.inl ⟨i, 1, right_mem_Icc.2 zero_le_one, rfl⟩, hz, (T.arc_one_mem i).1,
            (T.arc_one_mem i).2.1⟩
        refine ⟨_, hmem, Prod.ext (by rw [hi]) ?_⟩
        exact decide_eq_false (not_lt.2 ((hd i).2 hz))
      · rw [if_pos rfl] at hi
        have hz : (T.arc i 0).2.2 = T.height := by rw [hi]
        have hmem : (T.arc i 0, deriv (T.arc i) 0) ∈ js :=
          (hm _).2 ⟨Or.inl ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl⟩, hz, (T.arc_zero_mem i).1,
            (T.arc_zero_mem i).2.1⟩
        refine ⟨_, hmem, Prod.ext (by rw [hi]) ?_⟩
        exact decide_eq_true (lt_of_le_of_ne ((hd i).1 hz) (hr _ hmem))
  unfold topWord
  rw [key, List.map_map]
  rfl

end TangleB
