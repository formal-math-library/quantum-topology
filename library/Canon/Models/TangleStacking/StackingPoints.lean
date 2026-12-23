import Canon.Models.TangleStacking.ImageCriterion
import Canon.Models.TangleStacking.UpperSqueeze

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The labelled points of a tangle: its points, each with the label of its component. -/
def labelledPointsU (T : RibbonTangle Lab) : Set ((ℝ × ℝ × ℝ) × Lab) :=
  {p | ∃ x, T.toFun x = p.1 ∧ T.label (compOf x) = p.2}

/-- A labelled point squeezed into the lower half of the slab. -/
def lowerHalf (p : (ℝ × ℝ × ℝ) × Lab) : (ℝ × ℝ × ℝ) × Lab :=
  ((p.1.1, p.1.2.1, p.1.2.2 / 2), p.2)

/-- A labelled point squeezed into the upper half of the slab. -/
def upperHalf (p : (ℝ × ℝ × ℝ) × Lab) : (ℝ × ℝ × ℝ) × Lab :=
  ((p.1.1, p.1.2.1, (1 + p.1.2.2) / 2), p.2)

/-- A labelled point moved by a map of `ℝ³`. -/
def movePoint (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : (ℝ × ℝ × ℝ) × Lab) : (ℝ × ℝ × ℝ) × Lab :=
  (g p.1, p.2)

/-- The labelled points of a stacking `T₁ T₂` are those of `T₁` in the lower half and those of
`T₂` in the upper half. -/
theorem labelledPoints_of_isStacking {T₁ T₂ T : RibbonTangle Lab} (h : T₁.IsStacking T₂ T) :
    labelledPointsU T = lowerHalf '' labelledPointsU T₁ ∪ upperHalf '' labelledPointsU T₂ := by
  ext ⟨p, a⟩
  constructor
  · rintro ⟨x, rfl, rfl⟩
    rcases const_mem_of_isAssembledFrom h x with hF | hF
    · obtain ⟨q, hq, hqe⟩ := hF
      obtain ⟨c, γ, hγ, rfl⟩ := mem_iUnion.1 hq
      refine Or.inl ⟨(T₁.toFun (γ 0), T₁.label c), ⟨γ 0, rfl, ?_⟩, ?_⟩
      · rw [compOf_of_mem_forwardPaths hγ 0]
      · have e1 := congrFun (congrArg Prod.fst hqe) 0
        have e2 := congrArg Prod.snd hqe
        simp only [flagMap, Function.comp_apply] at e1 e2
        simp only [lowerHalf, e1, e2]
    · obtain ⟨q, hq, hqe⟩ := hF
      obtain ⟨c, γ, hγ, rfl⟩ := mem_iUnion.1 hq
      refine Or.inr ⟨(T₂.toFun (γ 0), T₂.label c), ⟨γ 0, rfl, ?_⟩, ?_⟩
      · rw [compOf_of_mem_forwardPaths hγ 0]
      · have e1 := congrFun (congrArg Prod.fst hqe) 0
        have e2 := congrArg Prod.snd hqe
        simp only [flagMap, Function.comp_apply] at e1 e2
        simp only [upperHalf, e1, e2]
  · rintro (⟨⟨p₁, a₁⟩, ⟨x, hx, hl⟩, he⟩ | ⟨⟨p₁, a₁⟩, ⟨x, hx, hl⟩, he⟩)
    · have hm : (T₁.toFun ∘ fun _ : I => x, T₁.label (compOf x)) ∈ ⋃ c, T₁.flagsOf c :=
        mem_iUnion.2 ⟨_, _, const_mem_forwardPaths x, rfl⟩
      obtain ⟨c, γ, hγ, hq⟩ := mem_iUnion.1 (h.1 (Or.inl (mem_image_of_mem _ hm)))
      have e1 := congrFun (congrArg Prod.fst hq) 0
      have e2 := congrArg Prod.snd hq
      simp only [flagMap, Function.comp_apply] at e1 e2
      simp only at hx hl
      subst hx hl
      simp only [lowerHalf, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨γ 0, e1.symm, ?_⟩
      rw [compOf_of_mem_forwardPaths hγ 0]
      exact e2.symm
    · have hm : (T₂.toFun ∘ fun _ : I => x, T₂.label (compOf x)) ∈ ⋃ c, T₂.flagsOf c :=
        mem_iUnion.2 ⟨_, _, const_mem_forwardPaths x, rfl⟩
      obtain ⟨c, γ, hγ, hq⟩ := mem_iUnion.1 (h.1 (Or.inr (mem_image_of_mem _ hm)))
      have e1 := congrFun (congrArg Prod.fst hq) 0
      have e2 := congrArg Prod.snd hq
      simp only [flagMap, Function.comp_apply] at e1 e2
      simp only at hx hl
      subst hx hl
      simp only [upperHalf, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨γ 0, e1.symm, ?_⟩
      rw [compOf_of_mem_forwardPaths hγ 0]
      exact e2.symm

/-- Equal words have equal entries. -/
theorem getElem_congr_list {α : Type*} {l l' : List α} (h : l = l') (k : ℕ)
    (hk : k < l.length) : l[k] = l'[k]'(h ▸ hk) := by
  subst h
  rfl

/-- The labelled point at height `h` and side `s` of the strip over slot `k` of the word `w`. -/
def stripPoint (w : List (Lab × Bool)) (k : ℕ) (hk : k < w.length) (h : ℝ) (s : I) :
    (ℝ × ℝ × ℝ) × Lab :=
  (ribbonEnd k (w[k]).2 h s, (w[k]).1)

/-- Near the bottom plane every labelled point is on the strip over a slot of the source. -/
theorem mem_bottomStrip {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε) (hε : ε ≤ 1 / 2)
    {p : (ℝ × ℝ × ℝ) × Lab} (hp : p ∈ labelledPointsU T) (hh : p.1.2.2 < ε) :
    ∃ (k : ℕ) (hk : k < T.source.length) (s : I), p = stripPoint T.source k hk p.1.2.2 s := by
  obtain ⟨p₁, a⟩ := p
  obtain ⟨x, hx, hl⟩ := hp
  simp only at hx hl hh
  subst hx hl
  obtain ⟨b, e, t, s, hte, rfl⟩ := hT.2.2 x (Or.inl hh)
  have hb := hT.2.1 b e t s hte
  have hsp := T.slot_spec b e
  rcases hs : T.slot (b, e) with k | k
  · simp only [hs] at hb hsp
    have hsp1 : T.source[(k : ℕ)] = (T.label (.inl b), !e) := hsp.1
    refine ⟨k, k.2, s, ?_⟩
    simp only [stripPoint, hsp1, hb]
    rfl
  · simp only [hs] at hb
    exfalso
    rw [hb] at hh
    simp only [ribbonEnd] at hh
    linarith

/-- Near the bottom plane every point of the strip over a slot of the source is a labelled point
of the tangle. -/
theorem bottomStrip_mem {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε) (k : ℕ)
    (hk : k < T.source.length) {h : ℝ} (h0 : 0 ≤ h) (h1 : h < ε) (h1' : h ≤ 1) (s : I) :
    stripPoint T.source k hk h s ∈ labelledPointsU T := by
  obtain ⟨⟨b, e⟩, hbe⟩ : ∃ be, T.slot be = .inl ⟨k, hk⟩ := ⟨_, T.slot.apply_symm_apply _⟩
  have hsp := T.slot_spec b e
  simp only [hbe] at hsp
  have hsp1 : T.source[k] = (T.label (.inl b), !e) := hsp.1
  obtain ⟨t, ht⟩ : ∃ t : I, |(t : ℝ) - (if e then 1 else 0)| = h := by
    cases e
    · exact ⟨⟨h, h0, h1'⟩, by simp [abs_of_nonneg h0]⟩
    · exact ⟨⟨1 - h, by linarith, by linarith⟩, by simp [abs_of_nonneg h0]⟩
  have hb := hT.2.1 b e t s (by rw [ht]; exact h1)
  simp only [hbe] at hb
  refine ⟨.inl (b, t, s), ?_, ?_⟩
  · show T.toFun (.inl (b, t, s)) = ribbonEnd k (T.source[k]).2 h s
    rw [hb, ht, hsp1]
  · show T.label (.inl b) = (T.source[k]).1
    rw [hsp1]

/-- Near the top plane every labelled point is on the strip over a slot of the target. -/
theorem mem_topStrip {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε) (hε : ε ≤ 1 / 2)
    {p : (ℝ × ℝ × ℝ) × Lab} (hp : p ∈ labelledPointsU T) (hh : 1 - ε < p.1.2.2) :
    ∃ (k : ℕ) (hk : k < T.target.length) (s : I), p = stripPoint T.target k hk p.1.2.2 s := by
  obtain ⟨p₁, a⟩ := p
  obtain ⟨x, hx, hl⟩ := hp
  simp only at hx hl hh
  subst hx hl
  obtain ⟨b, e, t, s, hte, rfl⟩ := hT.2.2 x (Or.inr hh)
  have hb := hT.2.1 b e t s hte
  have hsp := T.slot_spec b e
  rcases hs : T.slot (b, e) with k | k
  · simp only [hs] at hb
    exfalso
    rw [hb] at hh
    simp only [ribbonEnd] at hh
    linarith
  · simp only [hs] at hb hsp
    have hsp1 : T.target[(k : ℕ)] = (T.label (.inl b), e) := hsp.1
    refine ⟨k, k.2, s, ?_⟩
    simp only [stripPoint, hsp1, hb]
    rfl

/-- Near the top plane every point of the strip over a slot of the target is a labelled point of
the tangle. -/
theorem topStrip_mem {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε) (k : ℕ)
    (hk : k < T.target.length) {h : ℝ} (h0 : 1 - ε < h) (h1 : h ≤ 1) (h0' : 0 ≤ h) (s : I) :
    stripPoint T.target k hk h s ∈ labelledPointsU T := by
  obtain ⟨⟨b, e⟩, hbe⟩ : ∃ be, T.slot be = .inr ⟨k, hk⟩ := ⟨_, T.slot.apply_symm_apply _⟩
  have hsp := T.slot_spec b e
  simp only [hbe] at hsp
  have hsp1 : T.target[k] = (T.label (.inl b), e) := hsp.1
  obtain ⟨t, ht⟩ : ∃ t : I, |(t : ℝ) - (if e then 1 else 0)| = 1 - h := by
    cases e
    · exact ⟨⟨1 - h, by linarith, by linarith⟩, by simp [abs_of_nonneg (by linarith : 0 ≤ 1 - h)]⟩
    · refine ⟨⟨h, h0', h1⟩, ?_⟩
      simp only [if_true]
      rw [abs_sub_comm, abs_of_nonneg (by simpa using h1)]
  have hb := hT.2.1 b e t s (by rw [ht]; linarith)
  simp only [hbe] at hb
  refine ⟨.inl (b, t, s), ?_, ?_⟩
  · show T.toFun (.inl (b, t, s)) = ribbonEnd k (T.target[k]).2 h s
    rw [hb, ht, sub_sub_cancel, hsp1]
  · show T.label (.inl b) = (T.target[k]).1
    rw [hsp1]

end TangleStacking
