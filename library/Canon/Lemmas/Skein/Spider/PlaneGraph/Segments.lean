/-
Labelled plane sets made of straight segments.
-/
import Canon.Lemmas.Jordan.StraightFan
import Canon.Lemmas.Skein.Spider.PlaneGraph.StraightLegs
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Labelled plane sets made of straight segments

Coloured straight segments in the plane are a labelled plane graph, if two segments or three meet at
each of their ends and have there the colours of a strand or of a vertex.

## Main definition

* `Skein.PlanarWebSignature.segmentColours`: the colours that one sees along the segments.

## Main result

* `Skein.PlanarWebSignature.exists_isWebPoint`: coloured segments are a labelled plane graph.
-/

open Complex Set Topology Filter AffineMap

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature} {J : Type*} (a b : J → ℂ) (c : J → S.Colour)

/-- The end of a segment. -/
def tip (l : J × Bool) : ℂ := bif l.2 then b l.1 else a l.1

/-- The colour of a segment read towards one of its ends. -/
def tint (l : J × Bool) : S.Colour := bif l.2 then c l.1 else S.dual (c l.1)

/-- The colours that one sees from `w` when one looks at `w'`. -/
def segmentColours (w w' : ℂ) : Set S.Colour :=
  {c' | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, lineMap (a j) (b j) s = w ∧
    lineMap (a j) (b j) t = w' ∧ (s < t ∧ c' = c j ∨ t < s ∧ c' = S.dual (c j))}

variable {a b c} {G : Set ℂ} {ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)} {z : ℂ}

/-- The points of a segment, seen from one of them, towards the second end. -/
theorem lineMap_eq_right {p q z : ℂ} {τ : ℝ} (hz : lineMap p q τ = z) (r : ℝ) :
    z + r • (q - z) = lineMap p q (τ + r * (1 - τ)) := by
  rw [← hz]
  simp only [lineMap_apply_module]
  module

/-- The points of a segment, seen from one of them, towards the first end. -/
theorem lineMap_eq_left {p q z : ℂ} {τ : ℝ} (hz : lineMap p q τ = z) (r : ℝ) :
    z + r • (p - z) = lineMap p q (τ - r * τ) := by
  rw [← hz]
  simp only [lineMap_apply_module]
  module

/-- Near a point the segments through it consist of their legs there, with the colours that one sees
along them. -/
theorem eventually_segmentColours {x : S.Piece} (hx' : x.cod ≠ []) {l : ℕ → J × Bool}
    (hab : ∀ j, a j ≠ b j)
    (hfin : ∀ᶠ w in 𝓝 z, ∀ j, w ∈ segment ℝ (a j) (b j) → z ∈ segment ℝ (a j) (b j))
    (hl : ∀ m : J × Bool, z ∈ segment ℝ (a m.1) (b m.1) ∧ tip a b m ≠ z ↔
      ∃ k < x.cod.length, l k = m)
    (hc : ∀ k < x.cod.length, x.cod[k]? = some (tint c (l k))) :
    (∀ᶠ w in 𝓝 z, (∃ j, w ∈ segment ℝ (a j) (b j)) ↔
      ∃ k < x.cod.length, ∃ s : ℝ, 0 ≤ s ∧ w = z + s • (tip a b (l k) - z)) ∧
    ∀ᶠ w in 𝓝 z, ∀ᶠ w' in 𝓝 w, ∀ c', c' ∈ segmentColours a b c w w' ↔
      ∃ (k : ℕ) (c₀ : S.Colour), x.cod[k]? = some c₀ ∧ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
        w = z + s • (tip a b (l k) - z) ∧ w' = z + t • (tip a b (l k) - z) ∧
          (s < t ∧ c' = c₀ ∨ t < s ∧ c' = S.dual c₀) := by
  have hn : 0 < x.cod.length := List.length_pos_iff.2 hx'
  have hleg (k : ℕ) (hk : k < x.cod.length) := (hl (l k)).2 ⟨k, hk, rfl⟩
  have hshort : ∀ᶠ w in 𝓝 z, ∀ k < x.cod.length, ∀ s : ℝ, 0 ≤ s →
      w = z + s • (tip a b (l k) - z) → s ≤ 1 := by
    have : ∀ᶠ w in 𝓝 z, ∀ k ∈ Finset.range x.cod.length, dist w z < ‖tip a b (l k) - z‖ :=
      (Finset.range _).eventually_all.2 fun k hk =>
        Metric.ball_mem_nhds z (norm_pos_iff.2 (sub_ne_zero.2 (hleg k (Finset.mem_range.1 hk)).2))
    filter_upwards [this] with w hw k hk s hs h
    have := hw k (Finset.mem_range.2 hk)
    rw [h, dist_self_add_left, norm_smul, Real.norm_of_nonneg hs] at this
    by_contra! h₁
    nlinarith [norm_nonneg (tip a b (l k) - z)]
  -- the two legs on a segment through `z`
  have hright {j : J} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hz : lineMap (a j) (b j) τ = z)
      (h : τ < 1) : ∃ k < x.cod.length, l k = (j, true) ∧
        ∀ s, lineMap (a j) (b j) s = z + ((s - τ) / (1 - τ)) • (tip a b (l k) - z) := by
    obtain ⟨k, hk, e⟩ := (hl (j, true)).1 ⟨by
      rw [segment_eq_image_lineMap]
      exact ⟨τ, hτ, hz⟩, fun h' => h.ne (lineMap_injective ℝ (hab j) (by
        rw [hz, lineMap_apply_one]; exact h'.symm))⟩
    refine ⟨k, hk, e, fun s => ?_⟩
    rw [e, tip, cond_true, lineMap_eq_right hz, div_mul_cancel₀ _ (sub_pos.2 h).ne',
      add_sub_cancel]
  have hleft {j : J} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hz : lineMap (a j) (b j) τ = z)
      (h : 0 < τ) : ∃ k < x.cod.length, l k = (j, false) ∧
        ∀ s, lineMap (a j) (b j) s = z + ((τ - s) / τ) • (tip a b (l k) - z) := by
    obtain ⟨k, hk, e⟩ := (hl (j, false)).1 ⟨by
      rw [segment_eq_image_lineMap]
      exact ⟨τ, hτ, hz⟩, fun h' => h.ne' (lineMap_injective ℝ (hab j) (by
        rw [hz, lineMap_apply_zero]; exact h'.symm))⟩
    refine ⟨k, hk, e, fun s => ?_⟩
    rw [e, tip, cond_false, lineMap_eq_left hz, div_mul_cancel₀ _ h.ne', sub_sub_cancel]
  constructor
  · filter_upwards [hfin, hshort] with w h₁ h₂
    constructor
    · rintro ⟨j, hw⟩
      have hz := h₁ j hw
      rw [segment_eq_image_lineMap] at hw hz
      obtain ⟨s, hs, rfl⟩ := hw
      obtain ⟨τ, hτ, hz⟩ := hz
      rcases lt_trichotomy s τ with h | rfl | h
      · obtain ⟨k, hk, -, e⟩ := hleft hτ hz (hs.1.trans_lt h)
        exact ⟨k, hk, _, div_nonneg (sub_pos.2 h).le hτ.1, e s⟩
      · exact ⟨0, hn, 0, le_rfl, by simpa using hz⟩
      · obtain ⟨k, hk, -, e⟩ := hright hτ hz (h.trans_le hs.2)
        exact ⟨k, hk, _, div_nonneg (sub_pos.2 h).le (sub_nonneg.2 hτ.2), e s⟩
    · rintro ⟨k, hk, s, hs, h⟩
      refine ⟨(l k).1, (convex_segment _ _).segment_subset (hleg k hk).1 (y := tip a b (l k)) ?_ ?_⟩
      · rcases l k with ⟨j, - | -⟩
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      · rw [segment_eq_image']
        exact ⟨s, ⟨hs, h₂ k hk s hs h⟩, h.symm⟩
  · have hnear : ∀ᶠ w in 𝓝 z, ∀ᶠ w' in 𝓝 w, w = z ∨ dist w' w < dist w z := by
      refine .of_forall fun w => ?_
      by_cases h : w = z
      · exact .of_forall fun _ => .inl h
      · filter_upwards [Metric.ball_mem_nhds w (dist_pos.2 h)] with w' hw' using .inr hw'
    filter_upwards [hfin, hshort, eventually_eventually_nhds.2 hfin,
      eventually_eventually_nhds.2 hshort, hnear] with w h₁ h₂ h₃ h₄ h₅
    filter_upwards [h₃, h₄, h₅] with w' h₃ h₄ h₅ c'
    constructor
    · rintro ⟨j, s, hs, t, ht, rfl, rfl, h⟩
      have hz := h₁ j (by rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩)
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨τ, hτ, hz⟩ := hz
      have hside : τ ≤ s ∧ τ ≤ t ∨ s ≤ τ ∧ t ≤ τ := by
        rcases h₅ with h₅ | h₅
        · obtain rfl := lineMap_injective ℝ (hab j) (h₅.trans hz.symm)
          simpa using le_total s t
        · rw [← hz, dist_lineMap_lineMap, dist_lineMap_lineMap] at h₅
          have := abs_lt.1 (lt_of_mul_lt_mul_right h₅ dist_nonneg)
          rw [Real.dist_eq] at this
          rcases le_total τ s with h | h
          · rw [abs_of_nonneg (sub_nonneg.2 h)] at this
            exact .inl ⟨h, by linarith⟩
          · rw [abs_of_nonpos (sub_nonpos.2 h)] at this
            exact .inr ⟨h, by linarith⟩
      rcases hside with ⟨h₆, h₇⟩ | ⟨h₆, h₇⟩
      · have hτ' : τ < 1 := by
          rcases h with h | h
          exacts [h₆.trans_lt (h.1.trans_le ht.2), h₇.trans_lt (h.1.trans_le hs.2)]
        have hτ₁ := sub_pos.2 hτ'
        obtain ⟨k, hk, e, e'⟩ := hright hτ hz hτ'
        refine ⟨k, _, hc k hk, _, _, div_nonneg (sub_nonneg.2 h₆) hτ₁.le,
          div_nonneg (sub_nonneg.2 h₇) hτ₁.le, e' s, e' t, ?_⟩
        rw [div_lt_div_iff_of_pos_right hτ₁, div_lt_div_iff_of_pos_right hτ₁, sub_lt_sub_iff_right,
          sub_lt_sub_iff_right, e]
        exact h
      · have hτ' : 0 < τ := by
          rcases h with h | h
          exacts [(hs.1.trans_lt h.1).trans_le h₇, (ht.1.trans_lt h.1).trans_le h₆]
        obtain ⟨k, hk, e, e'⟩ := hleft hτ hz hτ'
        refine ⟨k, _, hc k hk, _, _, div_nonneg (sub_nonneg.2 h₆) hτ'.le,
          div_nonneg (sub_nonneg.2 h₇) hτ'.le, e' s, e' t, ?_⟩
        rw [div_lt_div_iff_of_pos_right hτ', div_lt_div_iff_of_pos_right hτ', sub_lt_sub_iff_left,
          sub_lt_sub_iff_left, e, tint, cond_false, S.dual_dual, or_comm]
        exact h
    · rintro ⟨k, c₀, hk, s, t, hs, ht, e, e', h⟩
      have hk' := (List.getElem?_eq_some_iff.1 hk).1
      obtain rfl : tint c (l k) = c₀ := Option.some_injective _ ((hc k hk').symm.trans hk)
      have hs₁ := h₂ k hk' s hs e
      have ht₁ := h₄ k hk' t ht e'
      obtain ⟨hz, hne⟩ := hleg k hk'
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨τ, hτ, hz⟩ := hz
      generalize l k = m at *
      obtain ⟨j, - | -⟩ := m
      · simp only [tip, cond_false] at e e' hne hz
        have hτ' : 0 < τ := hτ.1.lt_of_ne fun h' => hne (by rw [← hz, ← h', lineMap_apply_zero])
        rw [lineMap_eq_left hz] at e e'
        refine ⟨j, _, ⟨?_, ?_⟩, _, ⟨?_, ?_⟩, e.symm, e'.symm, ?_⟩ <;> try nlinarith [hτ.2]
        rw [sub_lt_sub_iff_left, sub_lt_sub_iff_left, mul_lt_mul_iff_left₀ hτ',
          mul_lt_mul_iff_left₀ hτ', or_comm]
        simpa [tint, S.dual_dual] using h
      · simp only [tip, cond_true] at e e' hne hz
        have hτ' : 0 < 1 - τ := sub_pos.2 <| hτ.2.lt_of_ne fun h' => hne (by
          rw [← hz, h', lineMap_apply_one])
        rw [lineMap_eq_right hz] at e e'
        refine ⟨j, _, ⟨?_, ?_⟩, _, ⟨?_, ?_⟩, e.symm, e'.symm, ?_⟩ <;> try nlinarith [hτ.1]
        rw [add_lt_add_iff_left, add_lt_add_iff_left, mul_lt_mul_iff_left₀ hτ',
          mul_lt_mul_iff_left₀ hτ']
        exact h

/-- The segments have the legs `l 0, l 1, …` at the point `z`, with the colours of the piece `x`. -/
structure HasLegs (a b : J → ℂ) (c : J → S.Colour) (z : ℂ) (x : S.Piece) (l : ℕ → J × Bool) :
    Prop where
  /-- All legs of the piece are drawn upwards. -/
  dom_eq : x.dom = []
  /-- The piece has legs. -/
  cod_ne : x.cod ≠ []
  /-- These are all legs at the point. -/
  leg_iff : ∀ m : J × Bool, z ∈ segment ℝ (a m.1) (b m.1) ∧ tip a b m ≠ z ↔
    ∃ k < x.cod.length, l k = m
  /-- They have the colours of the legs of the piece. -/
  colour_eq : ∀ k < x.cod.length, x.cod[k]? = some (tint c (l k))
  /-- A homeomorphism of the plane takes them to the legs of the drawn piece. -/
  exists_homeomorph : ∃ ψ : ℂ ≃ₜ ℂ, (∀ w, 0 ≤ w.im → ψ w = w) ∧
    ∀ᶠ s : ℝ in 𝓝[≥] 0, ∀ k < x.cod.length, ψ (z + s • (tip a b (l k) - z)) =
      piecePoint ([], x, []) + s • legDirection x.cod.length k

/-- A point of a strand has the legs of a cup. -/
theorem exists_hasLegs_cup (hz : z.im < 0) {l₀ l₁ : J × Bool}
    (hl : ∀ m : J × Bool, z ∈ segment ℝ (a m.1) (b m.1) ∧ tip a b m ≠ z ↔ m = l₀ ∨ m = l₁)
    (hc : tint c l₁ = S.dual (tint c l₀)) (hne : ¬ SameRay ℝ (tip a b l₀ - z) (tip a b l₁ - z)) :
    ∃ c₀ l, HasLegs a b c z (.cup c₀) l := by
  have key {l₀ l₁ : J × Bool} {m : ℂ}
      (hl : ∀ m : J × Bool, z ∈ segment ℝ (a m.1) (b m.1) ∧ tip a b m ≠ z ↔ m = l₀ ∨ m = l₁)
      (hc : tint c l₁ = S.dual (tint c l₀))
      (hm : Jordan.IsFan ![tip a b l₀ - z, m, tip a b l₁ - z]) :
      HasLegs a b c z (.cup (tint c l₀)) fun k => if k = 0 then l₀ else l₁ := by
    have hv : Jordan.IsFan ![legDirection 2 0, I, legDirection 2 1] :=
      .of_pos (by simp [legDirection]) (by simp [legDirection]; norm_num)
    obtain ⟨ψ, h₁, h₂⟩ := hm.exists_homeomorph hv (isOpen_lt continuous_im continuous_const)
      (convex_halfSpace_im_lt 0) hz (p := piecePoint ([], .cup (tint c l₀), []))
      (by simp [piecePoint])
    refine ⟨rfl, by simp [Piece.cod], fun m => ?_, fun k hk => ?_, ψ, fun w hw => ?_, ?_⟩
    · rw [hl]
      constructor
      · rintro (rfl | rfl)
        exacts [⟨0, by simp [Piece.cod], rfl⟩, ⟨1, by simp [Piece.cod], rfl⟩]
      · rintro ⟨k, -, rfl⟩
        split_ifs
        exacts [.inl rfl, .inr rfl]
    · have hk : k < 2 := hk
      interval_cases k
      exacts [rfl, congrArg some hc.symm]
    · exact h₁ w hw.not_gt
    · filter_upwards [h₂] with s hs k hk
      have hk : k < 2 := hk
      interval_cases k
      exacts [hs 0, hs 2]
  obtain ⟨m, h | h⟩ := Jordan.exists_isFan hne
  · exact ⟨_, _, key hl hc h⟩
  · exact ⟨_, _, key (fun m => (hl m).trans or_comm) (by rw [hc, S.dual_dual]) h⟩

/-- A point at which three segments meet has the legs of a vertex. -/
theorem exists_hasLegs_vertex (hz : z.im < 0) {l : Fin 3 → J × Bool}
    (hl : ∀ m : J × Bool, z ∈ segment ℝ (a m.1) (b m.1) ∧ tip a b m ≠ z ↔ ∃ k, l k = m)
    (hc : ∀ σ : Equiv.Perm (Fin 3), ∃ v, S.legs v = List.ofFn fun k => tint c (l (σ k)))
    (hne : Pairwise fun i j => ¬ SameRay ℝ (tip a b (l i) - z) (tip a b (l j) - z)) :
    ∃ v l, HasLegs a b c z (.vertex v) l := by
  obtain ⟨σ, hσ⟩ := Jordan.exists_isFan_comp hne
  obtain ⟨v, hv⟩ := hc σ
  have hn : (S.legs v).length = 3 := by simp [hv]
  have ht : Jordan.IsFan fun k : Fin 3 => legDirection 3 k :=
    .of_pos (by simp [legDirection]) (by simp [legDirection])
  obtain ⟨ψ, h₁, h₂⟩ := hσ.exists_homeomorph ht (isOpen_lt continuous_im continuous_const)
    (convex_halfSpace_im_lt 0) hz (p := piecePoint ([], .vertex v, [])) (by simp [piecePoint])
  refine ⟨v, fun k => l (σ (Fin.ofNat 3 k)), rfl, fun h => ?_, fun m => ?_, fun k hk => ?_, ψ,
    fun w hw => h₁ w hw.not_gt, ?_⟩
  · simp [show S.legs v = [] from h] at hn
  · rw [hl]
    exact ⟨fun ⟨k, hk⟩ => ⟨σ.symm k, (σ.symm k).2.trans_eq hn.symm, by simpa using hk⟩,
      fun ⟨k, _, h⟩ => ⟨_, h⟩⟩
  · have hk : k < 3 := hn ▸ hk
    change (S.legs v)[k]? = _
    rw [hv]
    interval_cases k <;> rfl
  · filter_upwards [h₂] with s hs k hk
    have hk : k < 3 := hn ▸ hk
    have e : (Piece.vertex v).cod.length = 3 := hn
    rw [e]
    interval_cases k
    exacts [hs 0, hs 1, hs 2]

/-- **Coloured segments are a labelled plane graph** near every point at which two of them meet with
dual colours, or three with the colours of a vertex. -/
theorem exists_isWebPoint (hab : ∀ j, a j ≠ b j)
    (hfin : ∀ z, ∀ᶠ w in 𝓝 z, ∀ j, w ∈ segment ℝ (a j) (b j) → z ∈ segment ℝ (a j) (b j))
    (hmeet : ∀ i j z w, z ≠ w → z ∈ segment ℝ (a i) (b i) → w ∈ segment ℝ (a i) (b i) →
      z ∈ segment ℝ (a j) (b j) → w ∈ segment ℝ (a j) (b j) → i = j)
    {A : Set ℂ} (hA : ∀ z ∈ A, z.im < 0)
    (hlegs : ∀ z ∈ A, z ∈ ⋃ j, segment ℝ (a j) (b j) →
      (∃ l₀ l₁ : J × Bool, l₀ ≠ l₁ ∧ tint c l₁ = S.dual (tint c l₀) ∧
        ∀ m : J × Bool, z ∈ segment ℝ (a m.1) (b m.1) ∧ tip a b m ≠ z ↔ m = l₀ ∨ m = l₁) ∨
      ∃ l : Fin 3 → J × Bool, Function.Injective l ∧
        (∀ σ : Equiv.Perm (Fin 3), ∃ v, S.legs v = List.ofFn fun k => tint c (l (σ k))) ∧
        ∀ m : J × Bool, z ∈ segment ℝ (a m.1) (b m.1) ∧ tip a b m ≠ z ↔ ∃ k, l k = m) :
    ∃ ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex),
      (∀ z w c', .inl c' ∈ ν z w ↔ c' ∈ segmentColours a b c z w) ∧
      (∀ z w v', .inr v' ∈ ν z w → ∃ v, ∀ c' ∈ S.legs v, ∃ l : J × Bool, tint c l = c' ∧
        z ∈ segment ℝ (a l.1) (b l.1)) ∧
      ∀ z ∈ A, z ∈ ⋃ j, segment ℝ (a j) (b j) → IsWebPoint (⋃ j, segment ℝ (a j) (b j)) ν z := by
  set G : Set ℂ := ⋃ j, segment ℝ (a j) (b j) with hG
  have hne {z : ℂ} {l l' : J × Bool} (hl : z ∈ segment ℝ (a l.1) (b l.1) ∧ tip a b l ≠ z)
      (hl' : z ∈ segment ℝ (a l'.1) (b l'.1) ∧ tip a b l' ≠ z) (h : l ≠ l') :
      ¬ SameRay ℝ (tip a b l - z) (tip a b l' - z) := by
    intro h₁
    have h₀ := sub_ne_zero.2 hl.2
    have h₀' := sub_ne_zero.2 hl'.2
    have htip (l : J × Bool) : tip a b l ∈ segment ℝ (a l.1) (b l.1) := by
      rcases l with ⟨j, - | -⟩
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    by_cases hj : l.1 = l'.1
    · obtain ⟨j, σ⟩ := l
      obtain ⟨j', σ'⟩ := l'
      obtain rfl : j = j' := hj
      have h₂ : SameRay ℝ (z - a j) (b j - z) := mem_segment_iff_sameRay.1 hl.1
      have key (h : SameRay ℝ (a j - z) (b j - z)) (h₀ : a j - z ≠ 0) (h₀' : b j - z ≠ 0) :
          False := by
        have := h.trans h₂.symm fun h => absurd h h₀'
        rw [← neg_sub (a j) z] at this
        exact h₀ (eq_zero_of_sameRay_self_neg this)
      cases σ <;> cases σ' <;> first | exact h rfl | exact key h₁ h₀ h₀' | exact key h₁.symm h₀' h₀
    · obtain ⟨r, hr, e⟩ := h₁.exists_pos_left h₀ h₀'
      have hm (l : J × Bool) (hl : z ∈ segment ℝ (a l.1) (b l.1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
          z + s • (tip a b l - z) ∈ segment ℝ (a l.1) (b l.1) :=
        (convex_segment _ _).segment_subset hl (htip l) (by
          rw [segment_eq_image']
          exact ⟨s, hs, rfl⟩)
      have hs : 0 < min r 1 := lt_min hr one_pos
      refine hj (hmeet _ _ z (z + min r 1 • (tip a b l - z)) ?_ hl.1
        (hm l hl.1 ⟨hs.le, min_le_right _ _⟩) hl'.1 ?_)
      · rw [ne_eq, left_eq_add, smul_eq_zero]
        exact fun h => h.elim hs.ne' h₀
      · have := hm l' hl'.1 (s := min r 1 / r)
          ⟨(div_pos hs hr).le, (div_le_one hr).2 (min_le_left _ _)⟩
        rwa [← e, smul_smul, div_mul_cancel₀ _ hr.ne'] at this
  -- a point has a vertex if three legs leave it
  let Q (z : ℂ) : Prop := ∃ l : Fin 3 → J × Bool, Function.Injective l ∧
    ∀ k, z ∈ segment ℝ (a (l k).1) (b (l k).1)
  have hQ (z : ℂ) : ∀ᶠ w in 𝓝 z, w ≠ z → ¬ Q w := by
    filter_upwards [hfin z] with w hw hwz ⟨l, hl, h⟩
    have h₁ (k) : (l k).1 = (l 0).1 := hmeet _ _ w z hwz (h k) (hw _ (h k)) (h 0) (hw _ (h 0))
    have h₂ : Function.Injective fun k => (l k).2 := fun i k e =>
      hl (Prod.ext ((h₁ i).trans (h₁ k).symm) e)
    simpa using Fintype.card_le_of_injective _ h₂
  have hF (z : ℂ) (hz : z ∈ A ∩ G) : ∃ (x : S.Piece) (l : ℕ → J × Bool),
      HasLegs a b c z x l ∧ (¬ Q z → ∀ v, x ≠ .vertex v) := by
    rcases hlegs z hz.1 hz.2 with ⟨l₀, l₁, h₁, h₂, h₃⟩ | ⟨l, h₁, h₂, h₃⟩
    · obtain ⟨c₀, l, h⟩ := exists_hasLegs_cup (hA z hz.1) h₃ h₂
        (hne ((h₃ l₀).2 (.inl rfl)) ((h₃ l₁).2 (.inr rfl)) h₁)
      exact ⟨_, l, h, fun _ v => by simp⟩
    · obtain ⟨v, l', h⟩ := exists_hasLegs_vertex (hA z hz.1) h₃ h₂ fun i j hij =>
        hne ((h₃ (l i)).2 ⟨i, rfl⟩) ((h₃ (l j)).2 ⟨j, rfl⟩) (h₁.ne hij)
      exact ⟨_, l', h, fun h' => absurd ⟨l, h₁, fun k => ((h₃ (l k)).2 ⟨k, rfl⟩).1⟩ h'⟩
  choose x l hxl using hF
  refine ⟨fun z w => .inl '' segmentColours a b c z w ∪ {a' | ∃ h : z ∈ A ∩ G, Q z ∧
    ∃ v, x z h = .vertex v ∧ ∃ i, a' = .inr (S.turn^[i] v) ∧
      (w = z ∨ i < (S.legs v).length ∧ ∃ s : ℝ, 0 ≤ s ∧ w = z + s • (tip a b (l z h i) - z))},
    fun z w c' => by simp, fun z w v' h => ?_, fun z hz hzG => ?_⟩
  · obtain ⟨_, -, h⟩ | ⟨h, -, v, hx, -⟩ := h
    · cases h
    obtain ⟨h', -⟩ := hxl z h
    rw [hx] at h'
    refine ⟨v, fun c' hc' => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc'
    exact ⟨l z h k, (Option.some_injective _ ((List.getElem?_eq_getElem hk).symm.trans
      (h'.colour_eq k hk))).symm, ((h'.leg_iff _).2 ⟨k, hk, rfl⟩).1⟩
  obtain ⟨h, hv⟩ := hxl z ⟨hz, hzG⟩
  obtain ⟨ψ, h₁, h₂⟩ := h.exists_homeomorph
  obtain ⟨h₃, h₄⟩ := eventually_segmentColours h.cod_ne hab (hfin z) h.leg_iff h.colour_eq
  refine isWebPoint_of_legs h.dom_eq h.cod_ne h₁ h₂ (by simpa [hG] using h₃) ?_
  filter_upwards [h₄, hQ z] with w h₄ h₅ hw
  filter_upwards [nhdsWithin_le_nhds h₄] with w' h₄
  ext a'
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨c', hc', rfl⟩
      obtain ⟨k, c₀, hk, s, t, hs, ht, e, e', h⟩ := (h₄ c').1 hc'
      exact ⟨k, c₀, hk, s, t, hs, ht, e, e', by simpa using h⟩
    · rintro ⟨k, c₀, hk, s, t, hs, ht, e, e', ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
      · exact ⟨_, (h₄ _).2 ⟨k, c₀, hk, s, t, hs, ht, e, e', .inl ⟨h, rfl⟩⟩, rfl⟩
      · exact ⟨_, (h₄ _).2 ⟨k, c₀, hk, s, t, hs, ht, e, e', .inr ⟨h, rfl⟩⟩, rfl⟩
  · by_cases hwz : w = z
    · subst hwz
      constructor
      · rintro ⟨_, _, v, hx, i, ha, h⟩
        exact ⟨v, hx, rfl, i, ha, h⟩
      · rintro ⟨v, hx, -, i, ha, h⟩
        exact ⟨⟨hz, hzG⟩, not_not.1 fun h' => hv h' v hx, v, hx, i, ha, h⟩
    · exact iff_of_false (fun ⟨_, h, _⟩ => h₅ hwz h) fun ⟨_, _, h, _⟩ => hwz h

end Skein.PlanarWebSignature
