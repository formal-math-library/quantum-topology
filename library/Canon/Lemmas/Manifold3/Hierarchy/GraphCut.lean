/-
A manifold cut along a surface as a graph over the uncut one.
-/
import Canon.Lemmas.Manifold3.Hierarchy.CutBoundary
import Canon.Lemmas.Manifold3.Hierarchy.SplittingMap
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cutting without thickness

Let `c` be a collar of the surface `S` in `M`, `H` the closed half band `c (S × [0, 1])` and `w` a
function on `H` with value one on `S` and zero on the far end. The graph of `w` over `H`, together
with the closure of the complement of `H` at height zero, is `M` cut along `S` without thickness:
the first projection glues the two copies of `S` at the heights zero and one.

## Main definitions and results

* `Manifold3.graphCut`: the graph.
* `Manifold3.exists_homeomorph_graphCut`: it is the manifold cut along `S`.

This file contains an auxiliary definition and lemmas only.
-/

open Set Topology TopManifold

namespace Manifold3

variable {M : Type} [TopologicalSpace M] {S : Set M} {c : S × ℝ → M} {w : M → ℝ}

/-- The complement of `H` at height zero and the graph of `w` over `H`. -/
def graphCut (H : Set M) (w : M → ℝ) : Set (M × ℝ) :=
  (fun x => (x, (0 : ℝ))) '' closure Hᶜ ∪ (fun x => (x, w x)) '' H

/-- What the collar gives about the closure of the complement of the half band. -/
theorem mem_half_of_mem_closure (hc : IsOpenEmbedding c) {y : S} {s : ℝ}
    (h : c (y, s) ∈ closure (c '' {p | p.2 ∈ Icc (0 : ℝ) 1})ᶜ) : s ≤ 0 ∨ 1 ≤ s := by
  by_contra! hs
  obtain ⟨x, ⟨p, hp, rfl⟩, hx⟩ := mem_closure_iff.1 h _
    (hc.isOpenMap {p : S × ℝ | p.2 ∈ Ioo (0 : ℝ) 1} (isOpen_Ioo.preimage continuous_snd))
    ⟨(y, s), hs, rfl⟩
  exact hx ⟨p, Ioo_subset_Icc_self hp, rfl⟩

/-- Both ends of the half band lie in the closure of its complement. -/
theorem mem_closure_of_end (hc : IsOpenEmbedding c) (y : S) {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) :
    c (y, s) ∈ closure (c '' {p | p.2 ∈ Icc (0 : ℝ) 1})ᶜ := by
  have h : s ∈ closure (Icc (0 : ℝ) 1)ᶜ := by
    rw [closure_compl, interior_Icc, mem_compl_iff, mem_Ioo]
    rintro ⟨h0, h1⟩
    rcases hs with h | h <;> linarith
  refine map_mem_closure (f := fun t => c (y, t))
    (hc.continuous.comp (continuous_const.prodMk continuous_id)) h ?_
  rintro t ht ⟨p, hp, e⟩
  obtain rfl := hc.injective e
  exact ht hp

/-- **The graph is the manifold cut along the surface**, and the projection glues it back. -/
theorem exists_homeomorph_graphCut [T2Space M] [CompactSpace M] (hS : IsCompact S)
    (hc : IsOpenEmbedding c) (h0 : ∀ y : S, c (y, 0) = y)
    (hM2 : TopManifold.IsTopologicalManifold 2 S)
    (hZ : TopManifold.IsTopologicalManifold 3 ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)
    (hw : ContinuousOn w (c '' {p | p.2 ∈ Icc (0 : ℝ) 1}))
    (hw0 : ∀ y : S, w (c (y, 0)) = 1) (hw1 : ∀ y : S, w (c (y, 1)) = 0) :
    Nonempty (↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ≃ₜ
        ↥(graphCut (c '' {p | p.2 ∈ Icc (0 : ℝ) 1}) w)) ∧
      IsSplitting (fun p : ↥(graphCut (c '' {p | p.2 ∈ Icc (0 : ℝ) 1}) w) => p.1.1) S
        {p | p.1.1 ∈ S ∧ p.1.2 = 0} {p | p.1.1 ∈ S ∧ p.1.2 = 1} := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  set H := c '' {p | p.2 ∈ Icc (0 : ℝ) 1}
  set Z := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  set G := graphCut H w
  have hband : ∀ a b : ℝ, IsClosed (c '' {p | p.2 ∈ Icc a b}) := fun a b => by
    rw [show {p : S × ℝ | p.2 ∈ Icc a b} = univ ×ˢ Icc a b by ext; simp]
    exact ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  have hSc : ∀ y s, c (y, s) ∈ S → s = 0 := fun y s h =>
    (congrArg Prod.snd (hc.injective (h0 ⟨_, h⟩))).symm
  -- the height over a point of the upper band
  let lift : M → ℝ := fun x => if x ∈ H then w x else 0
  have hliftH : ∀ x ∈ H, lift x = w x := fun x hx => if_pos hx
  have hlift0 : ∀ y s, 1 ≤ s → lift (c (y, s)) = 0 := fun y s hs => by
    by_cases h : c (y, s) ∈ H
    · obtain ⟨p, hp, e⟩ := h
      obtain rfl := hc.injective e
      obtain rfl : s = 1 := le_antisymm hp.2 hs
      rw [hliftH _ ⟨(y, 1), hp, rfl⟩, hw1]
    · exact if_neg h
  have hlift : ContinuousOn lift (c '' {p | p.2 ∈ Icc (0 : ℝ) 2}) := by
    have he : c '' {p | p.2 ∈ Icc (0 : ℝ) 2} = H ∪ c '' {p | p.2 ∈ Icc (1 : ℝ) 2} := by
      rw [← image_union]
      congr 1
      ext p
      simp only [mem_ofPred_eq, mem_union, mem_Icc]
      constructor
      · rintro ⟨a, b⟩
        rcases le_total p.2 1 with h | h
        exacts [Or.inl ⟨a, h⟩, Or.inr ⟨h, b⟩]
      · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> constructor <;> linarith
    rw [he]
    refine (hw.congr hliftH).union_of_isClosed ?_ (hband 0 1) (hband 1 2)
    exact (continuousOn_const (c := (0 : ℝ))).congr fun x ⟨p, hp, e⟩ => e ▸ hlift0 p.1 p.2 hp.1
  -- the stretch, defined everywhere
  let clamp : ℝ → ℝ := fun t => max (-1) (min 1 t)
  let h : ℝ → ℝ := fun t => (t - clamp t) + clamp (t - clamp t)
  have hh : Continuous h := by fun_prop
  have hh1 : ∀ t, |t| ≤ 1 → h t = 0 := fun t ht => by
    obtain ⟨a, b⟩ := abs_le.1 ht
    simp [h, clamp, a, b]
  have hhup : ∀ t, 1 ≤ t → t ≤ 2 → h t = 2 * (t - 1) := fun t a b => by
    have e : clamp t = 1 := by simp [clamp, a]
    simp only [h, e]
    have : clamp (t - 1) = t - 1 := by
      simp only [clamp]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [this]; ring
  have hhdown : ∀ t, -2 ≤ t → t ≤ -1 → h t = 2 * (t + 1) := fun t a b => by
    have e : clamp t = -1 := by
      simp only [clamp]
      rw [min_eq_right (by linarith), max_eq_left b]
    simp only [h, e]
    have : clamp (t - -1) = t + 1 := by
      simp only [clamp]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    rw [this]; ring
  have hhout : ∀ t, 2 ≤ |t| → h t = t := fun t ht => by
    rcases le_abs.1 ht with a | a
    · have e : clamp t = 1 := by simp [clamp, show (1 : ℝ) ≤ t by linarith]
      simp only [h, e]
      have : clamp (t - 1) = 1 := by simp [clamp, show (1 : ℝ) ≤ t - 1 by linarith]
      rw [this]; ring
    · have e : clamp t = -1 := by
        simp only [clamp]
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      simp only [h, e]
      have : clamp (t - -1) = -1 := by
        simp only [clamp]
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [this]; ring
  let push : M → M := Function.extend c (fun p => c (p.1, h p.2)) id
  have hpush : ∀ y t, push (c (y, t)) = c (y, h t) := fun y t =>
    hc.injective.extend_apply _ _ _
  have hpushid : ∀ x, x ∉ c '' {p | p.2 ∈ Ioo (-2 : ℝ) 2} → push x = x := fun x hx => by
    by_cases hr : x ∈ range c
    · obtain ⟨⟨y, t⟩, rfl⟩ := hr
      rw [hpush, hhout]
      by_contra hlt
      exact hx ⟨(y, t), abs_lt.1 (not_le.1 hlt), rfl⟩
    · exact Function.extend_apply' _ _ _ hr
  have hpushc : Continuous push := continuous_iff_continuousAt.2 fun x => by
    by_cases hr : x ∈ range c
    · obtain ⟨p, rfl⟩ := hr
      refine hc.continuousAt_iff.1 ?_
      rw [show push ∘ c = fun p => c (p.1, h p.2) from funext fun p => hpush p.1 p.2]
      exact (hc.continuous.comp (continuous_fst.prodMk (hh.comp continuous_snd))).continuousAt
    · refine continuousAt_id.congr (Filter.eventuallyEq_of_mem
        ((hband (-2) 2).isOpen_compl.mem_nhds fun ⟨p, _, e⟩ => hr ⟨p, e⟩) fun z hz =>
          (hpushid z fun ⟨p, hp, e⟩ => hz ⟨p, Ioo_subset_Icc_self hp, e⟩).symm)
  -- the height
  set U := c '' {p | p.2 ∈ Icc (1 : ℝ) 2}
  let ht : M → ℝ := fun z => if z ∈ U then lift (push z) else 0
  have hpushU : MapsTo push U (c '' {p | p.2 ∈ Icc (0 : ℝ) 2}) := by
    rintro _ ⟨⟨y, t⟩, ht, rfl⟩
    rw [hpush, hhup t ht.1 ht.2]
    exact ⟨(y, _), ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  have hhtc : ContinuousOn ht Z := by
    set V := Z ∩ (c '' {p | p.2 ∈ Ioo (0 : ℝ) 2})ᶜ
    have hV : IsClosed V := by
      refine IsClosed.inter ?_ ?_ <;>
        exact (hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
    refine ((((hlift.comp hpushc.continuousOn hpushU).congr fun z hz => if_pos hz
      ).union_of_isClosed ?_ (hband 1 2) hV).mono ?_)
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun z hz => ?_
      by_cases hU : z ∈ U
      · obtain ⟨⟨y, t⟩, ht', rfl⟩ := hU
        obtain rfl : t = 2 := le_antisymm ht'.2 (by
          by_contra! hlt
          exact hz.2 ⟨(y, t), ⟨by linarith [ht'.1], hlt⟩, rfl⟩)
        show ht _ = 0
        rw [show ht (c (y, 2)) = lift (push (c (y, 2))) from if_pos ⟨(y, 2), ht', rfl⟩, hpush]
        exact hlift0 _ _ (by rw [hhup 2 (by norm_num) le_rfl]; norm_num)
      · exact if_neg hU
    · intro z hz
      by_cases hU : z ∈ U
      · exact Or.inl hU
      refine Or.inr ⟨hz, ?_⟩
      rintro ⟨⟨y, t⟩, ⟨a, b⟩, rfl⟩
      rcases lt_or_ge t 1 with h1 | h1
      exacts [hz ⟨(y, t), ⟨by linarith, h1⟩, rfl⟩, hU ⟨(y, t), ⟨h1, b.le⟩, rfl⟩]
  -- points of the cut manifold, and their values
  have hcases : ∀ z ∈ Z, (∃ y t, 1 ≤ t ∧ t ≤ 2 ∧ z = c (y, t) ∧
      push z = c (y, 2 * (t - 1)) ∧ ht z = lift (c (y, 2 * (t - 1)))) ∨
      (∃ y t, -2 < t ∧ t ≤ -1 ∧ z = c (y, t) ∧ push z = c (y, 2 * (t + 1)) ∧ ht z = 0) ∨
      (z ∉ c '' {p | p.2 ∈ Ioc (-2 : ℝ) 2} ∧ push z = z ∧ ht z = 0) := by
    intro z hz
    by_cases hb : z ∈ c '' {p | p.2 ∈ Ioc (-2 : ℝ) 2}
    · obtain ⟨⟨y, t⟩, ⟨a, b⟩, rfl⟩ := hb
      rcases le_or_gt 1 t with h1 | h1
      · refine Or.inl ⟨y, t, h1, b, rfl, by rw [hpush, hhup t h1 b], ?_⟩
        rw [show ht (c (y, t)) = lift (push (c (y, t))) from if_pos ⟨(y, t), ⟨h1, b⟩, rfl⟩,
          hpush, hhup t h1 b]
      · have h2 : t ≤ -1 := by
          by_contra! h2
          exact hz ⟨(y, t), ⟨h2, h1⟩, rfl⟩
        refine Or.inr (Or.inl ⟨y, t, a, h2, rfl, by rw [hpush, hhdown t a.le h2], if_neg ?_⟩)
        rintro ⟨p, hp, e⟩
        obtain rfl := hc.injective e
        linarith [hp.1]
    · refine Or.inr (Or.inr ⟨hb, hpushid z fun ⟨p, hp, e⟩ =>
        hb ⟨p, Ioo_subset_Ioc_self hp, e⟩, if_neg ?_⟩)
      rintro ⟨p, hp, e⟩
      exact hb ⟨p, ⟨by linarith [hp.1], hp.2⟩, e⟩
  have hnotH : ∀ z, z ∉ c '' {p | p.2 ∈ Ioc (-2 : ℝ) 2} → z ∉ H := fun z hz ⟨p, hp, e⟩ =>
    hz ⟨p, ⟨by linarith [hp.1], by linarith [hp.2]⟩, e⟩
  have hmaps : ∀ z ∈ Z, (push z, ht z) ∈ G := by
    intro z hz
    rcases hcases z hz with ⟨y, t, a, b, -, e1, e2⟩ | ⟨y, t, a, b, -, e1, e2⟩ | ⟨hb, e1, e2⟩
    · rw [e1, e2]
      by_cases hs : 2 * (t - 1) ≤ 1
      · have hm : c (y, 2 * (t - 1)) ∈ H := ⟨(y, _), ⟨by linarith, hs⟩, rfl⟩
        rw [hliftH _ hm]
        exact Or.inr ⟨_, hm, rfl⟩
      · rw [hlift0 _ _ (by linarith)]
        exact Or.inl ⟨_, mem_closure_of_end hc y (Or.inr (by linarith)), rfl⟩
    · rw [e1, e2]
      exact Or.inl ⟨_, mem_closure_of_end hc y (Or.inl (by linarith)), rfl⟩
    · rw [e1, e2]
      exact Or.inl ⟨_, subset_closure (hnotH z hb), rfl⟩
  have hinj : ∀ z ∈ Z, ∀ z' ∈ Z, push z = push z' → ht z = ht z' → z = z' := by
    intro z hz z' hz' e1 e2
    rcases hcases z hz with ⟨y, t, a, b, rfl, p1, p2⟩ | ⟨y, t, a, b, rfl, p1, p2⟩ |
        ⟨hb, p1, p2⟩ <;>
      rcases hcases z' hz' with ⟨y', t', a', b', rfl, q1, q2⟩ | ⟨y', t', a', b', rfl, q1, q2⟩ |
        ⟨hb', q1, q2⟩
    all_goals rw [p1, q1] at e1; rw [p2, q2] at e2
    · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 (hc.injective e1)
      obtain rfl : t = t' := by simpa using e
      rfl
    · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 (hc.injective e1)
      simp only at e
      obtain rfl : t = 1 := by linarith
      exact absurd e2 (by simp [hliftH _ ⟨(y, 0), by simp, rfl⟩, hw0])
    · refine absurd ⟨(y, _), ?_, e1⟩ hb'
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 (hc.injective e1)
      simp only at e
      obtain rfl : t' = 1 := by linarith
      exact absurd e2 (by simp [hliftH _ ⟨(y, 0), by simp, rfl⟩, hw0])
    · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 (hc.injective e1)
      obtain rfl : t = t' := by simpa using e
      rfl
    · exact absurd ⟨(y, _), ⟨by linarith, by linarith⟩, e1⟩ hb'
    · exact absurd ⟨(y', _), ⟨by linarith, by linarith⟩, e1.symm⟩ hb
    · exact absurd ⟨(y', _), ⟨by linarith, by linarith⟩, e1.symm⟩ hb
    · exact e1
  have hsurj : ∀ g ∈ G, ∃ z ∈ Z, (push z, ht z) = g := by
    have hZc : ∀ y t, t ≤ -1 ∨ 1 ≤ t → c (y, t) ∈ Z := fun y t ht ⟨p, hp, e⟩ => by
      obtain rfl := hc.injective e
      rcases ht with h | h <;> linarith [hp.1, hp.2]
    have hup : ∀ y s, 0 ≤ s → s ≤ 2 →
        ∃ z ∈ Z, (push z, ht z) = (c (y, s), lift (c (y, s))) := fun y s a b => by
      have ht' : s / 2 + 1 ∈ Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
      refine ⟨c (y, s / 2 + 1), hZc y _ (Or.inr ht'.1), ?_⟩
      have e : 2 * (s / 2 + 1 - 1) = s := by ring
      rw [show ht (c (y, s / 2 + 1)) = lift (push (c (y, s / 2 + 1))) from
        if_pos ⟨(y, _), ht', rfl⟩, hpush, hhup _ ht'.1 ht'.2, e]
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, ⟨⟨y, s⟩, ⟨a, b⟩, rfl⟩, rfl⟩)
    · by_cases hb : x ∈ c '' {p | p.2 ∈ Ioc (-2 : ℝ) 2}
      · obtain ⟨⟨y, s⟩, ⟨a, b⟩, rfl⟩ := hb
        rcases mem_half_of_mem_closure hc hx with hs | hs
        · have ht' : s / 2 - 1 ≤ -1 := by linarith
          refine ⟨c (y, s / 2 - 1), hZc y _ (Or.inl ht'), ?_⟩
          have e : 2 * (s / 2 - 1 + 1) = s := by ring
          rw [hpush, hhdown _ (by linarith) ht', e, show ht (c (y, s / 2 - 1)) = 0 from if_neg ?_]
          rintro ⟨p, hp, e'⟩
          obtain rfl := hc.injective e'
          linarith [hp.1]
        · obtain ⟨z, hz, e⟩ := hup y s (by linarith) b
          exact ⟨z, hz, e.trans (by rw [hlift0 _ _ hs])⟩
      · refine ⟨x, fun ⟨p, hp, e⟩ => hb ⟨p, ⟨by linarith [hp.1], by linarith [hp.2]⟩, e⟩, ?_⟩
        rw [hpushid x fun ⟨p, hp, e⟩ => hb ⟨p, Ioo_subset_Ioc_self hp, e⟩,
          show ht x = 0 from if_neg fun ⟨p, hp, e⟩ =>
            hb ⟨p, ⟨by linarith [hp.1], hp.2⟩, e⟩]
    · obtain ⟨z, hz, e⟩ := hup y s a (by linarith)
      exact ⟨z, hz, e.trans (by rw [hliftH _ ⟨(y, s), ⟨a, b⟩, rfl⟩])⟩
  -- the homeomorphism
  have hZcl : IsClosed Z :=
    (hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZcl.isCompact
  let F : Z → G := fun z => ⟨(push z, ht z), hmaps z z.2⟩
  have hF : Function.Bijective F := ⟨fun a b e => Subtype.ext
    (hinj a a.2 b b.2 (congrArg (fun g : G => g.1.1) e) (congrArg (fun g : G => g.1.2) e)),
    fun g => let ⟨z, hz, e⟩ := hsurj g g.2; ⟨⟨z, hz⟩, Subtype.ext e⟩⟩
  have hFc : Continuous F := ((hpushc.comp continuous_subtype_val).prodMk
    (continuousOn_iff_continuous_domRestrict.1 hhtc)).subtype_mk _
  let Φ : Z ≃ₜ G := hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF)
  refine ⟨⟨Φ⟩, ?_⟩
  set q : G → M := fun p => p.1.1
  have hHcl : IsClosed (closure Hᶜ) := isClosed_closure
  have hheight : ∀ p : G, p.1.1 ∈ S → p.1.2 = 0 ∨ p.1.2 = 1 := by
    rintro ⟨g, (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)⟩ hS
    · exact Or.inl rfl
    · refine Or.inr ?_
      show w x = 1
      have e : c (⟨x, hS⟩, 0) = x := h0 ⟨x, hS⟩
      exact e ▸ hw0 ⟨x, hS⟩
  have hoff : ∀ p : G, p.1.1 ∉ S → ∀ p' : G, p'.1.1 = p.1.1 → p' = p := by
    rintro ⟨⟨x, r⟩, hp⟩ hx ⟨⟨x', r'⟩, hp'⟩ (rfl : x' = x)
    have key : ∀ r, (x', r) ∈ G → (x' ∈ H → r = w x') ∧ (x' ∉ H → r = 0) := by
      rintro r (⟨u, hu, e⟩ | ⟨u, hu, e⟩) <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      · refine ⟨fun hH => ?_, fun _ => rfl⟩
        obtain ⟨⟨y, s⟩, ⟨a, b⟩, rfl⟩ := hH
        rcases mem_half_of_mem_closure hc hu with hs | hs
        · obtain rfl : s = 0 := le_antisymm hs a
          refine absurd ?_ hx
          show c (y, 0) ∈ S
          rw [h0 y]
          exact y.2
        · obtain rfl : s = 1 := le_antisymm b hs
          exact (hw1 y).symm
      · exact ⟨fun _ => rfl, fun h => absurd hu h⟩
    refine Subtype.ext (Prod.ext rfl ?_)
    by_cases hH : x' ∈ H
    · exact ((key r' hp').1 hH).trans ((key r hp).1 hH).symm
    · exact ((key r' hp').2 hH).trans ((key r hp).2 hH).symm
  have hmem0 : ∀ y : S, ((y : M), (0 : ℝ)) ∈ G := fun y =>
    Or.inl ⟨y, h0 y ▸ mem_closure_of_end hc y (Or.inl le_rfl), rfl⟩
  have hmem1 : ∀ y : S, ((y : M), (1 : ℝ)) ∈ G := fun y =>
    Or.inr ⟨y, h0 y ▸ ⟨(y, 0), by simp, rfl⟩, Prod.ext rfl (h0 y ▸ hw0 y)⟩
  refine ⟨continuous_fst.comp continuous_subtype_val, fun x => ?_,
    (hS.isClosed.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const),
    (hS.isClosed.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const),
    disjoint_left.2 fun p hp hp' => zero_ne_one (hp.2.symm.trans hp'.2), ?_, ?_,
    fun p hp p' hp' e => Subtype.ext (Prod.ext e (hp.2.trans hp'.2.symm)),
    fun p hp p' hp' e => Subtype.ext (Prod.ext e (hp.2.trans hp'.2.symm)), ?_,
    fun p hp p' _ e => (hoff p hp p' e.symm).symm, ?_⟩
  · by_cases hH : x ∈ H
    · exact ⟨⟨(x, w x), Or.inr ⟨x, hH, rfl⟩⟩, rfl⟩
    · exact ⟨⟨(x, 0), Or.inl ⟨x, subset_closure hH, rfl⟩⟩, rfl⟩
  · exact Subset.antisymm (image_subset_iff.2 fun p hp => hp.1)
      fun x hx => ⟨⟨(x, 0), hmem0 ⟨x, hx⟩⟩, ⟨hx, rfl⟩, rfl⟩
  · exact Subset.antisymm (image_subset_iff.2 fun p hp => hp.1)
      fun x hx => ⟨⟨(x, 1), hmem1 ⟨x, hx⟩⟩, ⟨hx, rfl⟩, rfl⟩
  · ext p
    exact ⟨fun hp => (hheight p hp).imp (fun h => ⟨hp, h⟩) fun h => ⟨hp, h⟩,
      fun hp => hp.elim (fun h => h.1) fun h => h.1⟩
  -- the boundary
  have hcb : ∀ (y : S) s, c (y, s) ∈ boundary 3 M ↔ y ∈ boundary 2 S := fun y s => by
    rw [mem_boundary_iff_of_isOpenEmbedding hc]
    constructor
    · intro hb
      by_contra hy
      obtain ⟨χ, hχ⟩ | ⟨χ, hχ, h⟩ := hM2.exists_chart y
      · obtain ⟨Θ, hΘ⟩ := exists_chart_prod (k := 2) (m := 1) ⟨χ, hχ⟩
          ⟨((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
            (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, mem_univ s⟩
        exact notMem_boundary_of_mem_source Θ hΘ hb
      · exact hy ⟨χ, hχ, h⟩
    · rintro ⟨χ, hχ, h⟩
      exact (mem_boundary_prod_iff (k := 2) (m := 1) ⟨χ, hχ⟩
        ⟨((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
          (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, mem_univ s⟩).2 ⟨χ, hχ, h⟩
  rw [← preimage_boundary Φ.symm, boundary_compl_band hM2 hc (hband (-1) 1) hZ]
  ext g
  obtain ⟨z, rfl⟩ := Φ.surjective g
  have hval : (Φ z : M × ℝ) = (push z, ht z) := rfl
  simp only [mem_preimage, Homeomorph.symm_apply_apply, mem_union, mem_ofPred_eq, q, hval]
  have hb : push z ∈ boundary 3 M ↔ (z : M) ∈ boundary 3 M := by
    rcases hcases z z.2 with ⟨y, t, -, -, e, e1, -⟩ | ⟨y, t, -, -, e, e1, -⟩ | ⟨-, e1, -⟩
    · rw [e1, e, hcb, hcb]
    · rw [e1, e, hcb, hcb]
    · rw [e1]
  have he : (z : M) ∈ c '' {p | p.2 = -1 ∨ p.2 = 1} ↔ push z ∈ S := by
    constructor
    · rintro ⟨⟨y, t⟩, ht', e⟩
      rw [← e, hpush, hh1 t (by rcases ht' with (h : t = _) | (h : t = _) <;> simp [h]), h0]
      exact y.2
    · intro hS
      rcases hcases z z.2 with ⟨y, t, a, b, e, e1, -⟩ | ⟨y, t, a, b, e, e1, -⟩ | ⟨hb', e1, -⟩
      · have := hSc y _ (e1 ▸ hS)
        exact ⟨(y, t), Or.inr (show t = 1 by linarith), e.symm⟩
      · have := hSc y _ (e1 ▸ hS)
        exact ⟨(y, t), Or.inl (show t = -1 by linarith), e.symm⟩
      · rw [e1] at hS
        exact absurd ⟨(⟨_, hS⟩, 0), ⟨by norm_num, by norm_num⟩, h0 _⟩ hb'
  rw [hb, he, or_assoc]
  refine or_congr_right ⟨fun hS => ?_, fun h => h.elim (fun h => h.1) fun h => h.1⟩
  exact (hheight (Φ z) hS).imp (fun h => ⟨hS, h⟩) fun h => ⟨hS, h⟩

end Manifold3
