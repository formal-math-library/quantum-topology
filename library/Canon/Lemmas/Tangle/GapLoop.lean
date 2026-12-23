/-
Loops through the gaps of the levels of a tangle.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.SlabSegment
import Canon.Lemmas.Tangle.RegionLoop

/-!
# Loops through the gaps of a level

The gaps of a level are numbered by the points on their left.  The loop through the region of a gap
depends on the level and the number alone.  It does not change along regular levels, and at a node
the gaps on its left and on its right keep their loops.

## Main definitions and results

* `TangleB.gapLoop`: the class of the loop through a gap.
* `TangleB.gapLoop_eq_of_regular`: it is constant along regular levels.
* `TangleB.IsWordIn.gapLoop_of_singleton`: the gaps beside a node.
-/

open Set Filter
open Autonomous.WordCat (Slab Gen)
open scoped Topology

noncomputable section

namespace TangleB

variable {a c : ℕ} {T : TangleB a c} {x x' z z' : ℝ} {l l' : List Bool} {i : ℕ}

/-- A box inside the box of a tangle that contains no point of the tangle. -/
theorem uIcc_subset_complement {p p' : ℝ × ℝ × ℝ}
    (hp : p ∈ Icc 0 T.width ×ˢ (Icc (-1) 1 ×ˢ Icc 0 T.height))
    (hp' : p' ∈ Icc 0 T.width ×ˢ (Icc (-1) 1 ×ˢ Icc 0 T.height))
    (h : ∀ j ∈ T.jets, j.1 ∉ uIcc p p') : uIcc p p' ⊆ T.complement := by
  intro q hq
  have hq' := mem_uIcc_iff.1 hq
  refine ⟨⟨uIcc_subset_Icc hp.1 hp'.1 hq'.1, uIcc_subset_Icc hp.2.1 hp'.2.1 hq'.2.1,
    uIcc_subset_Icc hp.2.2 hp'.2.2 hq'.2.2⟩, fun hc => ?_⟩
  rw [carrier_eq_image_jets] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  exact h j hj hq

/-- The region loops agree when no point of the picture is in the rectangle between two points. -/
theorem regionLoop_eq_of_forall (hx : x ∈ Icc 0 T.width) (hx' : x' ∈ Icc 0 T.width)
    (hz : z ∈ Icc 0 T.height) (hz' : z' ∈ Icc 0 T.height)
    (h : ∀ j ∈ T.jets, j.1.1 ∈ uIcc x x' → j.1.2.2 ∉ uIcc z z') :
    regionLoop T x z = regionLoop T x' z' :=
  regionLoop_eq (uIcc_subset_complement ⟨hx, by norm_num, hz⟩ ⟨hx', by norm_num, hz'⟩
    fun j hj hm => h j hj (mem_uIcc_iff.1 hm).1 (mem_uIcc_iff.1 hm).2.2)

/-- On a level the region loop depends only on the number of points on the left. -/
theorem regionLoop_eq_of_length (hx : x ∈ Icc 0 T.width) (hx' : x' ∈ Icc 0 T.width)
    (hz : z ∈ Icc 0 T.height) (h : T.IsLevelWord 0 x z l) (h' : T.IsLevelWord 0 x' z l')
    (hl : l.length = l'.length) : regionLoop T x z = regionLoop T x' z := by
  wlog hle : x ≤ x' generalizing x x' l l'
  · exact (this hx' hx h' h hl.symm (le_of_not_ge hle)).symm
  refine regionLoop_eq_of_forall hx hx' hz hz fun j hj hjx hjz => ?_
  rw [uIcc_self, mem_singleton_iff] at hjz
  rw [uIcc_of_le hle] at hjx
  have h1 := ncard_levelJets_split hx.1 hle (fun j hj hjz => (h.1 j hj hjz).2)
    h'.2.finite_levelJets
  have hfin := h'.2.finite_levelJets.subset fun j (hj : j ∈ T.levelJets x x' z) =>
    ⟨hj.1, hj.2.1, hx.1.trans_lt hj.2.2.1, hj.2.2.2⟩
  rw [h.2.ncard_levelJets, h'.2.ncard_levelJets, hl, left_eq_add, ncard_eq_zero hfin] at h1
  exact (h1.subset ⟨hj, hjz, lt_of_le_of_ne hjx.1 (h.1 j hj hjz).2.symm,
    lt_of_le_of_ne hjx.2 (h'.1 j hj hjz).2⟩).elim

variable (T) in
/-- The class of the loop through the gap with `i` points on its left on the level `z`; trivial when
there is no such gap. -/
def gapLoop (z : ℝ) (i : ℕ) : (FundamentalGroup T.complement T.basePoint)ᵐᵒᵖ :=
  open Classical in
  if h : ∃ x ∈ Icc 0 T.width, ∃ l, T.IsLevelWord 0 x z l ∧ l.length = i then
    regionLoop T h.choose z else 1

theorem gapLoop_eq (hx : x ∈ Icc 0 T.width) (hz : z ∈ Icc 0 T.height)
    (h : T.IsLevelWord 0 x z l) : gapLoop T z l.length = regionLoop T x z := by
  have he : ∃ x ∈ Icc 0 T.width, ∃ l', T.IsLevelWord 0 x z l' ∧ l'.length = l.length :=
    ⟨x, hx, l, h, rfl⟩
  rw [gapLoop, dif_pos he]
  obtain ⟨h1, l', h2, h3⟩ := he.choose_spec
  exact regionLoop_eq_of_length h1 hx hz h2 h h3

/-- Beyond the last gap of a level. -/
theorem gapLoop_of_lt (h : T.IsLevelWord 0 T.width z l) (hi : l.length < i) :
    gapLoop T z i = 1 := by
  rw [gapLoop, dif_neg]
  rintro ⟨x, hx, l', h', rfl⟩
  rw [← h.2.ncard_levelJets, ← h'.2.ncard_levelJets] at hi
  exact hi.not_ge (ncard_le_ncard (fun j hj => ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.trans_le hx.2⟩)
    h.2.finite_levelJets)


/-- An empty window. -/
theorem isLevelWord_self {x₀ : ℝ} (h : ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ≠ x₀) :
    T.IsLevelWord x₀ x₀ z [] :=
  ⟨fun j hj hjz => ⟨h j hj hjz, h j hj hjz⟩,
    isStrandWord_nil_of_forall_notMem fun _ hj => lt_asymm hj.2.2.1 hj.2.2.2⟩

/-- A window has a gap with `i` points on its left, up to the number of its points. -/
theorem IsLevelWord.exists_gap {x₀ x₁ : ℝ} (h : T.IsLevelWord x₀ x₁ z l) (h₀ : x₀ ≤ x₁)
    (hi : i ≤ l.length) : ∃ x ∈ Icc x₀ x₁, ∃ l₁, T.IsLevelWord x₀ x z l₁ ∧ l₁.length = i := by
  induction i with
  | zero => exact ⟨x₀, ⟨le_rfl, h₀⟩, [], isLevelWord_self fun j hj hjz => (h.1 j hj hjz).1, rfl⟩
  | succ i ih =>
    obtain ⟨x, hx, l₁, hl₁, rfl⟩ := ih (by omega)
    have hc : ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ≠ x := fun j hj hjz => (hl₁.1 j hj hjz).2
    obtain ⟨l₂, hl₂⟩ := h.exists_restrict hx.1 le_rfl fun j hj hjz =>
      ⟨hc j hj hjz, (h.1 j hj hjz).2⟩
    have hn := ncard_levelJets_split hx.1 hx.2 hc h.2.finite_levelJets
    rw [h.2.ncard_levelJets, hl₁.2.ncard_levelJets, hl₂.2.ncard_levelJets] at hn
    have hne : (T.levelJets x x₁ z).Nonempty := by
      rw [← ncard_pos hl₂.2.finite_levelJets, hl₂.2.ncard_levelJets]
      omega
    obtain ⟨j₀, hj₀, hmin⟩ := exists_min_image _ (fun j => j.1.1) hl₂.2.finite_levelJets hne
    obtain ⟨u, hu, hu₁, hfree⟩ := exists_free_right hl₂.2.finite_levelJets hj₀.2.2.1.le hj₀.2.2.2
    have hone : T.levelJets x u z = {j₀} := by
      obtain ⟨js, hm, hp, -⟩ := hl₂.2
      refine eq_singleton_iff_unique_mem.2 ⟨⟨hj₀.1, hj₀.2.1, hj₀.2.2.1, hu⟩, fun j hj => ?_⟩
      have hj' : j ∈ T.levelJets x x₁ z := ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.trans hu₁⟩
      by_contra hne
      exact fst_ne_of_pairwise_fst_lt hp ((hm j).2 hj') ((hm j₀).2 hj₀) hne (le_antisymm
        (not_lt.1 fun hlt => hfree j hj.1 hj.2.1 hlt hj.2.2.2.le) (hmin j hj'))
    have hcu : ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ≠ u := fun j hj hjz e =>
      hfree j hj hjz (hu.trans_eq e.symm) e.le
    obtain ⟨l₃, hl₃⟩ := h.exists_restrict le_rfl hu₁.le fun j hj hjz =>
      ⟨(h.1 j hj hjz).1, hcu j hj hjz⟩
    refine ⟨u, ⟨hx.1.trans (hj₀.2.2.1.trans hu).le, hu₁.le⟩, l₃, hl₃, ?_⟩
    rw [← hl₃.2.ncard_levelJets, ncard_levelJets_split hx.1 (hj₀.2.2.1.trans hu).le hc
      hl₃.2.finite_levelJets, hl₁.2.ncard_levelJets, hone, ncard_singleton]


/-- Over the end of a window the region loop is the same on nearby levels. -/
theorem eventually_regionLoop (hx : x ∈ Icc 0 T.width) (hz : z ∈ Icc 0 T.height)
    {x₀ x₁ : ℝ} (hxx : x = x₀ ∨ x = x₁) (h : T.IsLevelWord x₀ x₁ z l) :
    ∀ᶠ y in 𝓝 z, y ∈ Icc 0 T.height → regionLoop T x y = regionLoop T x z := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h.eventually_nhds
  refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun y hy hy' => ?_⟩
  refine regionLoop_eq_of_forall hx hx hy' hz fun j hj hjx hjz => ?_
  rw [uIcc_self, mem_singleton_iff] at hjx
  have hlev := hball (y := j.1.2.2) ?_ (uIcc_subset_Icc hy' hz hjz)
  · rcases hxx with rfl | rfl
    · exact (hlev.1 j hj rfl).1 hjx
    · exact (hlev.1 j hj rfl).2 hjx
  · rw [Real.dist_eq] at hy ⊢
    rw [abs_sub_comm]
    exact (abs_sub_right_of_mem_uIcc hjz).trans_lt (by rwa [abs_sub_comm])


/-- The gaps of a regular window on the left of the picture keep their loops on nearby levels. -/
theorem IsLevelWord.eventually_gapLoop {u : ℝ} (h : T.IsLevelWord 0 u z l) (hu : u ∈ Icc 0 T.width)
    (hz : z ∈ Icc 0 T.height) (hi : i ≤ l.length) :
    ∀ᶠ y in 𝓝 z, y ∈ Icc 0 T.height → gapLoop T y i = gapLoop T z i := by
  obtain ⟨x, hx, l₁, hl₁, rfl⟩ := h.exists_gap hu.1 hi
  have hx' : x ∈ Icc 0 T.width := ⟨hx.1, hx.2.trans hu.2⟩
  filter_upwards [hl₁.eventually_nhds, eventually_regionLoop hx' hz (Or.inr rfl) hl₁]
    with y h1 h2 hy
  rw [gapLoop_eq hx' hy (h1 hy), gapLoop_eq hx' hz hl₁, h2 hy]

/-- The gaps of a regular window on the right of the picture keep their loops on nearby levels, with
the numbers counted from the left end of the window. -/
theorem IsLevelWord.exists_eventually_gapLoop {v : ℝ} (h : T.IsLevelWord v T.width z l)
    (hv : 0 < v) (hv' : v < T.width) (hz : z ∈ Icc 0 T.height) (hi : i ≤ l.length) :
    ∃ g, ∀ᶠ y in 𝓝 z, y ∈ Icc 0 T.height → ∀ L, T.IsLevelWord 0 v y L →
      gapLoop T y (L.length + i) = g := by
  obtain ⟨x, hx, l₁, hl₁, rfl⟩ := h.exists_gap hv'.le hi
  have hx' : x ∈ Icc 0 T.width := ⟨hv.le.trans hx.1, hx.2⟩
  refine ⟨regionLoop T x z, ?_⟩
  filter_upwards [hl₁.eventually_nhds, eventually_regionLoop hx' hz (Or.inr rfl) hl₁]
    with y h1 h2 hy L hL
  rw [← h2 hy, ← List.length_append]
  rcases hx.1.eq_or_lt with rfl | hlt
  · rw [(h1 hy).2.unique (isLevelWord_self fun j hj hjz => (hL.1 j hj hjz).2).2, List.append_nil]
    exact gapLoop_eq hx' hy hL
  · exact gapLoop_eq hx' hy (hL.append (h1 hy) hv hlt)


/-- The gaps of a regular level keep their loops on nearby levels. -/
theorem IsLevelWord.eventually_gapLoop_all (h : T.IsLevelWord 0 T.width z l)
    (hz : z ∈ Icc 0 T.height) (i : ℕ) :
    ∀ᶠ y in 𝓝 z, y ∈ Icc 0 T.height → gapLoop T y i = gapLoop T z i := by
  rcases le_or_gt i l.length with hi | hi
  · exact h.eventually_gapLoop ⟨T.width_pos.le, le_rfl⟩ hz hi
  · filter_upwards [h.eventually_nhds] with y hy hy'
    rw [gapLoop_of_lt (hy hy') hi, gapLoop_of_lt h hi]

/-- **Gap loops are constant along regular levels.** -/
theorem gapLoop_eq_of_regular {S : Set ℝ} (hS : IsPreconnected S) (hST : S ⊆ Icc 0 T.height)
    (h : ∀ z ∈ S, ∃ l, T.IsLevelWord 0 T.width z l) (hz : z ∈ S) (hz' : z' ∈ S) (i : ℕ) :
    gapLoop T z i = gapLoop T z' i := by
  let _ : TopologicalSpace (FundamentalGroup T.complement T.basePoint)ᵐᵒᵖ := ⊥
  have _ : DiscreteTopology (FundamentalGroup T.complement T.basePoint)ᵐᵒᵖ := ⟨rfl⟩
  refine hS.constant (f := fun z => gapLoop T z i) (fun y hy => ?_) hz hz'
  obtain ⟨l, hl⟩ := h y hy
  have hev : ∀ᶠ w in 𝓝[S] y, gapLoop T w i = gapLoop T y i := by
    filter_upwards [self_mem_nhdsWithin,
      (hl.eventually_gapLoop_all (hST hy) i).filter_mono nhdsWithin_le_nhds] with w hw h'
    exact h' (hST hw)
  exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl


variable {s : Slab RibbonCat.sig} {ζ : ℝ}

/-- The gaps on the right of a node keep their loops. -/
theorem IsLayerAt.exists_gapLoop_right (h : T.IsLayerAt 0 T.width ζ s) (hζ : 0 < ζ ∧ ζ < T.height)
    (i : ℕ) : ∃ g, ∀ᶠ y in 𝓝 ζ,
      (y < ζ → gapLoop T y (s.left.length + s.gen.dom.length + i) = g) ∧
      (ζ < y → gapLoop T y (s.left.length + s.gen.cod.length + i) = g) := by
  obtain ⟨x, u, v, hu, hux, hxv, hv, -, -, -, -, hR, -, hlay, -, -⟩ := h.exists_windows
  have hbox : ∀ᶠ y in 𝓝 ζ, y ∈ Icc 0 T.height := Icc_mem_nhds hζ.1 hζ.2
  have hv0 := hu.trans (hux.trans hxv)
  rcases le_or_gt i s.right.length with hi | hi
  · obtain ⟨g, hg⟩ := hR.exists_eventually_gapLoop hv0 hv ⟨hζ.1.le, hζ.2.le⟩ hi
    refine ⟨g, ?_⟩
    filter_upwards [hg, hlay.eventually_nhds hζ, hbox] with y h1 h2 hy
    exact ⟨fun hlt => by simpa [Slab.src] using h1 hy _ (h2.1 hlt),
      fun hlt => by simpa [Slab.tgt] using h1 hy _ (h2.2 hlt)⟩
  · refine ⟨1, ?_⟩
    filter_upwards [h.eventually_nhds hζ] with y h2
    exact ⟨fun hlt => gapLoop_of_lt (h2.1 hlt) (by simp [Slab.src]; omega),
      fun hlt => gapLoop_of_lt (h2.2 hlt) (by simp [Slab.tgt]; omega)⟩

/-- The node of a window of one slab; below it the gaps have the loops of the lower end of the
window, and above it those of the upper end. -/
theorem IsWordIn.exists_node {z₁ z₂ : ℝ} (h : T.IsWordIn 0 T.width z₁ z₂ [] [s]) (h₁ : 0 ≤ z₁)
    (h₂ : z₂ ≤ T.height) : ∃ ζ, (0 < ζ ∧ ζ < T.height) ∧ T.IsLayerAt 0 T.width ζ s ∧ ∀ i,
      (∀ᶠ y in 𝓝[<] ζ, gapLoop T y i = gapLoop T z₁ i) ∧
      ∀ᶠ y in 𝓝[>] ζ, gapLoop T y i = gapLoop T z₂ i := by
  obtain ⟨ζ, hζ₁, hζ₂, hlay, hreg⟩ := h.exists_layer_of_singleton
  refine ⟨ζ, ⟨h₁.trans_lt hζ₁, hζ₂.trans_le h₂⟩, hlay, fun i => ⟨?_, ?_⟩⟩
  · filter_upwards [Ico_mem_nhdsLT hζ₁] with y hy
    exact gapLoop_eq_of_regular isPreconnected_Ico
      (fun w hw => ⟨h₁.trans hw.1, hw.2.le.trans (hζ₂.le.trans h₂)⟩)
      (fun w hw => hreg w ⟨hw.1, hw.2.le.trans hζ₂.le⟩ hw.2.ne) hy (left_mem_Ico.2 hζ₁) i
  · filter_upwards [Ioc_mem_nhdsGT hζ₂] with y hy
    exact gapLoop_eq_of_regular isPreconnected_Ioc
      (fun w hw => ⟨h₁.trans (hζ₁.le.trans hw.1.le), hw.2.trans h₂⟩)
      (fun w hw => hreg w ⟨hζ₁.le.trans hw.1.le, hw.2⟩ hw.1.ne') hy (right_mem_Ioc.2 hζ₂) i

/-- **The gaps beside a node** keep their loops. -/
theorem IsWordIn.gapLoop_of_singleton {z₁ z₂ : ℝ} (h : T.IsWordIn 0 T.width z₁ z₂ [] [s])
    (h₁ : 0 ≤ z₁) (h₂ : z₂ ≤ T.height) :
    (∀ i ≤ s.left.length, gapLoop T z₁ i = gapLoop T z₂ i) ∧
      ∀ i, gapLoop T z₁ (s.left.length + s.gen.dom.length + i) =
        gapLoop T z₂ (s.left.length + s.gen.cod.length + i) := by
  obtain ⟨ζ, hζ, hlay, hev⟩ := h.exists_node h₁ h₂
  have hbox : ∀ᶠ y in 𝓝 ζ, y ∈ Icc 0 T.height := Icc_mem_nhds hζ.1 hζ.2
  constructor
  · intro i hi
    obtain ⟨x, u, v, hu, hux, hxv, hv, -, -, -, hL, -⟩ := hlay.exists_windows
    have h3 := (hL.eventually_gapLoop ⟨hu.le, (hux.trans (hxv.trans hv)).le⟩
      ⟨hζ.1.le, hζ.2.le⟩ hi).and hbox
    obtain ⟨y, hy, hy'⟩ := ((hev i).1.and (h3.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨w, hw, hw'⟩ := ((hev i).2.and (h3.filter_mono nhdsWithin_le_nhds)).exists
    rw [← hy, ← hw, hy'.1 hy'.2, hw'.1 hw'.2]
  · intro i
    obtain ⟨g, hg⟩ := hlay.exists_gapLoop_right hζ i
    obtain ⟨y, hy, hy', hlt⟩ := ((hev (s.left.length + s.gen.dom.length + i)).1.and
      ((hg.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Iio ζ)))).exists
    obtain ⟨w, hw, hw', hgt⟩ := ((hev (s.left.length + s.gen.cod.length + i)).2.and
      ((hg.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioi ζ)))).exists
    rw [← hy, ← hw, hy'.1 hlt, hw'.2 hgt]

end TangleB
