/-
The top layer of a plane graph.
-/
import Canon.Lemmas.Skein.Spider.Drawn
import Canon.Lemmas.Skein.Spider.StarGraph.Cut

/-!
# The top layer of a plane graph

Webs with one colour and one vertex of each valency are plane graphs without labels. A plane graph
in the lower half plane whose part above the graph of a function is a layer is drawn as a layered
web when the part below is.

## Main definitions

* `Skein.plainSignature`: one colour and one vertex with any number of legs.

## Main results

* `Skein.IsStarGraph.isDrawn_of_layer`

This file contains lemmas and auxiliary definitions only.
-/

open Set Complex Jordan

namespace Skein

/-- Webs without labels: there is one colour, and one vertex with each number of legs. -/
abbrev plainSignature : PlanarWebSignature where
  Colour := Unit
  Vertex := ℕ
  dual := id
  dual_dual _ := rfl
  legs n := List.replicate n ()
  turn := id
  legs_turn n := by simp
  turn_orbit _ := .inl rfl

namespace IsStarGraph

open PlanarWebSignature

variable {Λ Λ' : Type*} {V V' : Set ℂ} {a : Λ → Set ℂ} {c f : Λ → ℂ}

/-- **The top layer.** -/
theorem isDrawn_of_layer {x : plainSignature.Layer}
    (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) (x.1 ++ x.2.1.cod ++ x.2.2).length V a c f)
    {u g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, g t < 0) (hu : Continuous u) (hm : StrictMono u)
    (hs : Function.Surjective u) (hul : ∀ t : ℝ, t ≤ x.1.length - 1 → u t = t)
    (hur : ∀ t : ℝ, x.1.length + x.2.1.cod.length ≤ t →
      u t = t + (x.2.1.dom.length - x.2.1.cod.length))
    {c₀ : ℂ} (hc₀ : (x.1.length - 1 < c₀.re ∧ c₀.re < x.1.length + x.2.1.cod.length) ∧
      g c₀.re < c₀.im ∧ c₀.im < 0) {q : Fin x.2.1.dom.length ⊕ Fin x.2.1.cod.length → ℂ}
    {b : Fin x.2.1.dom.length ⊕ Fin x.2.1.cod.length → Set ℂ}
    (hql : ∀ i, (q (.inl i)).im = g (q (.inl i)).re ∧ u (q (.inl i)).re = x.1.length + (i : ℕ))
    (hqr : ∀ i, q (.inr i) = ⟨x.1.length + (i : ℕ), 0⟩) (hb : ∀ j, IsArc (b j) c₀ (q j))
    (hsub : ∀ j, ∀ z ∈ b j, z ≠ q j → (x.1.length - 1 < z.re ∧
      z.re < x.1.length + x.2.1.cod.length) ∧ g z.re < z.im ∧ z.im < 0)
    (hd : ∀ i j, i ≠ j → b i ∩ b j = {c₀})
    (hV : V = V' ∪ {z | (∃ v, x.2.1 = .vertex v) ∧ z = c₀}) (hV' : ∀ z ∈ V', z.im < g z.re)
    {e : Λ' → Λ} (he : Function.Injective e) (hc : ∀ n, (c (e n)).im < g (c (e n)).re)
    (hlegs : ∀ n, (∀ z ∈ a (e n), z.im < g z.re) ∧ (∀ m, f m = f (e n) → m ∈ range e) ∨
      (f (e n)).im = 0 ∧ (∀ z ∈ a (e n), g z.re ≤ z.im → z.re = (f (e n)).re) ∨
      ∃ j, f (e n) = c₀ ∧ a (e n) ∩ {z | g z.re ≤ z.im} = b (.inl j))
    (hdom : ∀ j, ∃ n, a (e n) ∩ {z | g z.re ≤ z.im} = b (.inl j))
    (hcod : ∀ j, ∃ m ∉ range e, a m = b (.inr j)) (hrest : ∀ m ∉ range e, ∃ j, a m = b (.inr j))
    (hcentre : ∀ n m, c m = c (e n) → m ∈ range e)
    (ih : ∀ (V'' : Set ℂ) (a' : Λ' → Set ℂ) (c' f' : Λ' → ℂ),
      IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) (x.1 ++ x.2.1.dom ++ x.2.2).length
        V'' a' c' f' →
      V''.ncard = V'.ncard → (∀ n, (f' n).im < 0 → (f (e n)).im < 0 ∧ f (e n) ≠ c₀) →
      IsDrawn (S := plainSignature) (x.1 ++ x.2.1.dom ++ x.2.2) V'' (V'' ∪ ⋃ n, a' n)) :
    IsDrawn (S := plainSignature) (x.1 ++ x.2.1.cod ++ x.2.2) V (V ∪ ⋃ n, a n) := by
  simp only [List.length_append] at h
  -- the ends of the graph
  have hfoot : ∀ m j, a m = b (.inr j) → f m = q (.inr j) := fun m j hmb => by
    by_contra hne
    have h1 : (q (.inr j)).im < 0 := h.inner m _ (hmb ▸ (hb _).right_mem) (Ne.symm hne)
    rw [hqr] at h1
    exact lt_irrefl _ h1
  have hrim : ∀ n, (f (e n)).im = 0 → ∃ k < x.1.length + x.2.1.cod.length + x.2.2.length,
      f (e n) = (k : ℕ) ∧ (k < x.1.length ∨ x.1.length + x.2.1.cod.length ≤ k) := by
    intro n hn
    rcases h.foot (e n) with ⟨h1, -⟩ | ⟨k, h2, h1, h3⟩
    · exact absurd hn (show (f (e n)).im < 0 from h1).ne
    · refine ⟨k, h2, h1, ?_⟩
      by_contra! hk
      obtain ⟨m, hm, hmb⟩ := hcod ⟨k - x.1.length, by lia⟩
      refine hm (h3 m ?_ ▸ mem_range_self n)
      rw [hfoot m _ hmb, hqr, h1]
      refine Complex.ext ?_ (by simp)
      simp only [natCast_re]
      rw [Nat.cast_sub hk.1]
      ring
  have hspec : ∀ n, ∃ q', (∀ z ∈ a (e n), z.im < g z.re) ∧ q' = f (e n) ∧
        (∀ m, f m = f (e n) → m ∈ range e) ∨
      ∃ τ, IsArc τ (f (e n)) q' ∧ a (e n) ∩ {z | g z.re ≤ z.im} = τ ∧
        (∀ z ∈ τ, z.im = g z.re ↔ z = q') ∧ c (e n) ∉ τ ∧
        ∃ k : ℕ, k < x.1.length + x.2.1.dom.length + x.2.2.length ∧ u q'.re = k := by
    intro n
    rcases hlegs n with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, h1, h2⟩
    · exact ⟨_, Or.inl ⟨h1, rfl, h2⟩⟩
    · obtain ⟨k, hsk, hk, hk'⟩ := hrim n h1
      have h3 := (h.isArc (e n)).inter_above_eq_segment hg hg0 h1 (hc n) fun z hz hz' =>
        ⟨h2 z hz hz', h.im_nonpos hz⟩
      refine ⟨⟨(f (e n)).re, g (f (e n)).re⟩, Or.inr ⟨_, isArc_segment fun e' => ?_, h3,
        fun z hz => ?_, fun h4 => ?_, ?_⟩⟩
      · have := congrArg Complex.im e'
        rw [h1] at this
        exact (hg0 _).ne' this
      · obtain ⟨h4, -⟩ := (mem_segment_vertical h1 (hg0 _)).1 hz
        exact ⟨fun h5 => Complex.ext h4 (by rw [h5, h4]), fun h5 => by rw [h5]⟩
      · exact (hc n).not_ge (h3.symm.subset h4).2
      · rw [hk, natCast_re]
        rcases hk' with h4 | h4
        · refine ⟨k, by lia, hul _ ?_⟩
          rw [le_sub_iff_add_le]
          exact_mod_cast h4
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h4
          refine ⟨x.1.length + x.2.1.dom.length + i, by lia, ?_⟩
          rw [hur _ (by exact_mod_cast h4)]
          push_cast
          ring
    · refine ⟨q (.inl j), Or.inr ⟨_, h1 ▸ hb _, h2, fun z hz => ⟨fun h4 => ?_, fun h4 => ?_⟩,
        fun h4 => (hc n).not_ge (h2.symm.subset h4).2, x.1.length + j, by lia, ?_⟩⟩
      · by_contra h5
        exact (hsub _ z hz h5).2.1.ne' h4
      · rw [h4, (hql j).1]
      · rw [(hql j).2]
        push_cast
        rfl
  choose q' hq' using hspec
  have hon : ∀ n, ∀ z ∈ a (e n), z.im = g z.re → q' n = z := fun n z hz hz' => by
    rcases hq' n with ⟨h1, -⟩ | ⟨τ, -, h1, h2, -⟩
    · exact absurd hz' (h1 z hz).ne
    · exact ((h2 z (h1.subset ⟨hz, hz'.ge⟩)).1 hz').symm
  -- the strands
  have hstrand : ∀ k : ℕ, (k < x.1.length ∨ ∃ i < x.2.2.length,
      k = x.1.length + x.2.1.cod.length + i) → ∃ n, f (e n) = k ∧
      ∀ z : ℂ, z.re = k → g z.re ≤ z.im → z.im ≤ 0 → z ∈ a (e n) := by
    intro k hk
    obtain ⟨m, hm⟩ := h.place k (by lia)
    have hme : m ∈ range e := by
      by_contra hme
      obtain ⟨j, hj⟩ := hrest m hme
      have h1 : (x.1.length + (j : ℕ) : ℝ) = k := by
        simpa [hqr] using congrArg Complex.re ((hfoot m j hj).symm.trans hm)
      have h2 : x.1.length + (j : ℕ) = k := by exact_mod_cast h1
      have := j.2
      lia
    obtain ⟨n, rfl⟩ := hme
    have h0 : (f (e n)).im = 0 := by simp [hm]
    refine ⟨n, hm, fun z h1 h2 h3 => ?_⟩
    rcases hlegs n with ⟨h4, -⟩ | ⟨-, h4⟩ | ⟨j, h4, -⟩
    · exact absurd (h4 _ (h.isArc _).right_mem) (h0 ▸ (hg0 _).not_gt)
    · have h5 := (h.isArc (e n)).inter_above_eq_segment hg hg0 h0 (hc n) fun z hz hz' =>
        ⟨h4 z hz hz', h.im_nonpos hz⟩
      refine (h5.symm.subset ((mem_segment_vertical h0 (hg0 _)).2 ⟨?_, ?_, h3⟩)).1
      · simp [h1, hm]
      · rwa [hm, natCast_re, ← h1]
    · exact absurd (h4 ▸ h0) hc₀.2.2.ne
  have hplace : ∀ k < x.1.length + x.2.1.dom.length + x.2.2.length,
      ∃ n, (q' n).im = g (q' n).re ∧ u (q' n).re = k := by
    intro k hk
    have hend : ∀ i : ℕ, (i < x.1.length ∨ ∃ j < x.2.2.length,
        i = x.1.length + x.2.1.cod.length + j) → u i = k →
        ∃ n, (q' n).im = g (q' n).re ∧ u (q' n).re = k := fun i hi hik => by
      obtain ⟨n, -, hn⟩ := hstrand i hi
      rw [← hik]
      exact ⟨n, by rw [hon n ⟨i, g i⟩ (hn _ rfl le_rfl (hg0 _).le) rfl],
        by rw [hon n ⟨i, g i⟩ (hn _ rfl le_rfl (hg0 _).le) rfl]⟩
    rcases lt_or_ge k x.1.length with h1 | h1
    · exact hend k (Or.inl h1) (hul _ (by rw [le_sub_iff_add_le]; exact_mod_cast h1))
    rcases lt_or_ge k (x.1.length + x.2.1.dom.length) with h2 | h2
    · obtain ⟨n, hn⟩ := hdom ⟨k - x.1.length, by lia⟩
      have h3 := hql ⟨k - x.1.length, by lia⟩
      refine ⟨n, ?_⟩
      rw [hon n _ (hn.symm.subset (hb _).right_mem).1 h3.1, h3.2, Nat.cast_sub h1]
      exact ⟨h3.1, by ring⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
      refine hend (x.1.length + x.2.1.cod.length + i) (Or.inr ⟨i, by lia, rfl⟩) ?_
      rw [hur _ (by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])]
      push_cast
      ring
  have hcG : c₀ ∈ V ∪ ⋃ n, a n := by
    have hin : Fin x.2.1.dom.length ⊕ Fin x.2.1.cod.length → c₀ ∈ V ∪ ⋃ n, a n := by
      rintro (j | j)
      · obtain ⟨n, hn⟩ := hdom j
        exact Or.inr (mem_iUnion.2 ⟨e n, (hn.symm.subset (hb _).left_mem).1⟩)
      · obtain ⟨m, -, hm⟩ := hcod j
        exact Or.inr (mem_iUnion.2 ⟨m, hm.symm.subset (hb _).left_mem⟩)
    obtain ⟨l, p, r⟩ := x
    rcases p with p | p | v
    · exact hin (.inr ⟨0, Nat.succ_pos 1⟩)
    · exact hin (.inl ⟨0, Nat.succ_pos 1⟩)
    · exact Or.inl (hV ▸ Or.inr ⟨⟨v, rfl⟩, rfl⟩)
  have hunion : V ∪ ⋃ n, a n = (⋃ j, b j) ∪ strandsAbove x g ∪ {c₀} ∪
      (V' ∪ ⋃ n, a (e n) ∩ {z | z.im ≤ g z.re}) := by
    refine Subset.antisymm (union_subset ?_ (iUnion_subset fun m z hz => ?_))
      (union_subset (union_subset (union_subset (iUnion_subset ?_)
      fun z ⟨⟨i, hi, hzi⟩, h1, h2⟩ => ?_) (singleton_subset_iff.2 hcG)) (union_subset ?_
      (iUnion_subset fun n => (inter_subset_left.trans (subset_iUnion a (e n))).trans
      subset_union_right)))
    · rw [hV]
      rintro z (hz | ⟨-, rfl⟩)
      · exact Or.inr (Or.inl hz)
      · exact Or.inl (Or.inr rfl)
    · by_cases hme : m ∈ range e
      · obtain ⟨n, rfl⟩ := hme
        rcases le_total z.im (g z.re) with h1 | h1
        · exact Or.inr (Or.inr (mem_iUnion.2 ⟨n, hz, h1⟩))
        · refine Or.inl (Or.inl ?_)
          rcases hlegs n with ⟨h2, -⟩ | ⟨h2, h3⟩ | ⟨j, -, h2⟩
          · exact absurd (h2 z hz) h1.not_gt
          · obtain ⟨k, hsk, hk, hk'⟩ := hrim n h2
            refine Or.inr ⟨⟨k, hk'.imp id fun h4 => ⟨k - (x.1.length + x.2.1.cod.length), by lia,
              by lia⟩, ?_⟩, h1, h.im_nonpos hz⟩
            rw [h3 z hz h1, hk, natCast_re]
          · exact Or.inl (mem_iUnion.2 ⟨_, h2.subset ⟨hz, h1⟩⟩)
      · obtain ⟨j, hj⟩ := hrest m hme
        exact Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨_, hj.subset hz⟩)))
    · rintro (j | j)
      · obtain ⟨n, hn⟩ := hdom j
        exact ((hn.symm.subset.trans inter_subset_left).trans (subset_iUnion a (e n))).trans
          subset_union_right
      · obtain ⟨m, -, hm⟩ := hcod j
        exact (hm.symm.subset.trans (subset_iUnion a m)).trans subset_union_right
    · obtain ⟨n, -, hn⟩ := hstrand i hi
      exact Or.inr (mem_iUnion.2 ⟨e n, hn z hzi h1 h2⟩)
    · exact (subset_union_left.trans hV.ge).trans subset_union_left
  have hFi : Function.Injective fun z : ℂ => (⟨u z.re, z.im - g z.re⟩ : ℂ) := fun z w e => by
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    have h3 : z.re = w.re := hm.injective h1
    simp only [h3] at h2
    exact Complex.ext h3 (by linarith)
  rw [hunion, hV]
  refine IsDrawn.of_layer hg hg0 hu hm hs hul hur hc₀ hql hqr hb hsub hd (fun z hz => ?_)
    (fun z hz => (hV' z hz).le) ?_
  · rcases hz with hz | hz
    · exact (hV' z hz).le
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact hn.2
  · have key := h.cut he hg hg0 hu hm.injective hs (subset_union_left.trans hV.ge) hV' hq' hplace
      hcentre fun n hn => (hV ▸ hn).resolve_right fun h1 => (hc n).not_gt (h1.2 ▸ hc₀.2.1)
    rw [image_union, image_iUnion]
    refine ih _ _ _ _ (by simpa only [List.length_append] using key)
      (ncard_image_of_injective _ hFi) fun n hn => ?_
    have hn' : (q' n).im < g (q' n).re := sub_neg.1 hn
    rcases hq' n with ⟨h1, h2, -⟩ | ⟨τ, h1, -, h2, -⟩
    · rw [h2] at hn'
      exact ⟨hn'.trans (hg0 _), fun h3 => (h3 ▸ hn').not_gt hc₀.2.1⟩
    · exact absurd ((h2 _ h1.right_mem).2 rfl) hn'.ne

end IsStarGraph

end Skein
