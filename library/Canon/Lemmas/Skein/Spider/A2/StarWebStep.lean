/-
The top layer of a plane A2 web.
-/
import Canon.Lemmas.Skein.Spider.A2.StarWebCut
import Canon.Lemmas.Skein.Spider.A2.StarWebUpright
import Canon.Lemmas.Skein.Spider.Drawn
import Canon.Skein.Spider.A2Signature

/-!
# The top layer of a plane A2 web

A plane A2 web in the lower half plane whose part above a graph is a layer is drawn as a layered
web when the part below the graph is.

## Main results

* `Skein.A2.IsStarWeb.isDrawn_of_layer`
-/

open Set Complex Jordan

namespace Skein.A2.IsStarWeb

open PlanarWebSignature

/-- An arc and one of its ends determine the other end. -/
private theorem isArc_left_unique {A : Set ℂ} {p p' q : ℂ} (h : IsArc A p q)
    (h' : IsArc A p' q) : p = p' := by
  obtain ⟨γ, hγ, hγi, rfl, rfl, rfl⟩ := h
  obtain ⟨δ, hδ, hδi, hA, rfl, h1⟩ := h'
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨t, ht, ht0⟩ := hA.symm.subset (mem_image_of_mem γ h01)
  by_contra hne
  have hK : IsPreconnected (γ '' Ioc 0 1) :=
    isPreconnected_Ioc.image γ (hγ.mono Ioc_subset_Icc_self)
  have hF : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → IsClosed (δ '' Icc a b) := fun a b ha hb =>
    (isCompact_Icc.image_of_continuousOn (hδ.mono (Icc_subset_Icc ha hb))).isClosed
  have hcov : γ '' Ioc 0 1 ⊆ δ '' Icc 0 t ∪ δ '' Icc t 1 := by
    rw [← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2, hA]
    rintro _ ⟨s, hs, rfl⟩
    exact mem_image_of_mem γ (Ioc_subset_Icc_self hs)
  have hl : δ 0 ∈ γ '' Ioc 0 1 := by
    obtain ⟨s, hs, hs0⟩ := hA.subset (mem_image_of_mem δ h01)
    exact ⟨s, ⟨hs.1.lt_of_ne fun h => hne ((congrArg γ h).trans hs0), hs.2⟩, hs0⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, ⟨v, hv, hvs⟩, ⟨w, hw, hws⟩⟩ :=
    isPreconnected_closed_iff.1 hK _ _ (hF 0 t le_rfl ht.2) (hF t 1 ht.1 le_rfl) hcov
      ⟨δ 0, hl, ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩⟩
      ⟨γ 1, ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩, ⟨1, ⟨ht.2, le_rfl⟩, h1⟩⟩
  have hvw : v = w :=
    hδi ⟨hv.1, hv.2.trans ht.2⟩ ⟨ht.1.trans hw.1, hw.2⟩ (hvs.trans hws.symm)
  have hvt : v = t := le_antisymm hv.2 (hw.1.trans_eq hvw.symm)
  have hs0 : s = 0 :=
    hγi (Ioc_subset_Icc_self hs) h01 (hvs.symm.trans ((congrArg δ hvt).trans ht0))
  exact hs.1.ne' hs0

variable {Λ Λ' : Type*} {s : List ℤˣ} {a : Λ → Set ℂ} {c f : Λ → ℂ} {σ : Λ → ℤˣ}

/-- **The top layer.** The vertices of the web are the centres of its trivalent stars, which are the
centres at which two legs have the same sign. The hypothesis `hv` says that the piece of the layer
is a vertex just when it has more than two legs that go up. -/
theorem isDrawn_of_layer {x : signature.Layer}
    (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) (x.1 ++ x.2.1.cod ++ x.2.2) a c f σ)
    (hx : x.2.1.dom.length + x.2.1.cod.length ≠ 0)
    (hv : (∃ v, x.2.1 = Piece.vertex v) ↔ 2 < x.2.1.cod.length)
    {u g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, g t < 0) (hu : Continuous u) (hm : StrictMono u)
    (hs : Function.Surjective u) (hul : ∀ t : ℝ, t ≤ x.1.length - 1 → u t = t)
    (hur : ∀ t : ℝ, x.1.length + x.2.1.cod.length ≤ t →
      u t = t + (x.2.1.dom.length - x.2.1.cod.length))
    {c₀ : ℂ} {q : Fin x.2.1.dom.length ⊕ Fin x.2.1.cod.length → ℂ}
    {b : Fin x.2.1.dom.length ⊕ Fin x.2.1.cod.length → Set ℂ}
    (hql : ∀ i, (q (.inl i)).im = g (q (.inl i)).re ∧ u (q (.inl i)).re = x.1.length + (i : ℕ))
    (hqr : ∀ i, q (.inr i) = ⟨x.1.length + (i : ℕ), 0⟩) (hb : ∀ j, IsArc (b j) c₀ (q j))
    (hsub : ∀ j, ∀ z ∈ b j, z ≠ q j → (x.1.length - 1 < z.re ∧
      z.re < x.1.length + x.2.1.cod.length) ∧ g z.re < z.im ∧ z.im < 0)
    (hd : ∀ i j, i ≠ j → b i ∩ b j = {c₀})
    {e : Λ' → Λ} (he : Function.Injective e) (hc : ∀ n, (c (e n)).im < g (c (e n)).re)
    (hlegs : ∀ n, (∀ z ∈ a (e n), z.im < g z.re) ∧ (∀ m, f m = f (e n) → m ∈ range e) ∨
      (f (e n)).im = 0 ∧ (∀ z ∈ a (e n), g z.re ≤ z.im → z.re = (f (e n)).re) ∨
      ∃ j, f (e n) = c₀ ∧ a (e n) ∩ {z | g z.re ≤ z.im} = b (.inl j) ∧
        x.2.1.dom[j] = σ (e n))
    (hdom : ∀ j, ∃ n, a (e n) ∩ {z | g z.re ≤ z.im} = b (.inl j))
    (hcod : ∀ j, ∃ m ∉ range e, a m = b (.inr j)) (hrest : ∀ m ∉ range e, ∃ j, a m = b (.inr j))
    (hcentre : ∀ n m, c m = c (e n) → m ∈ range e)
    (ih : ∀ (a' : Λ' → Set ℂ) (c' f' : Λ' → ℂ), IsStarWeb {z | z.im < 0} (fun k => (k : ℂ))
      (x.1 ++ x.2.1.dom ++ x.2.2) a' c' f' (σ ∘ e) →
      (∀ n, (f' n).im < 0 → (f (e n)).im < 0 ∧ f (e n) ≠ c₀) →
      IsDrawn (S := signature) (x.1 ++ x.2.1.dom ++ x.2.2)
        {z : ℂ | ∃ l m : Λ', l ≠ m ∧ c' l = z ∧ c' m = z ∧ σ (e l) = σ (e m)} (⋃ n, a' n)) :
    IsDrawn (S := signature) (x.1 ++ x.2.1.cod ++ x.2.2)
      {z : ℂ | ∃ l m : Λ, l ≠ m ∧ c l = z ∧ c m = z ∧ σ l = σ m} (⋃ n, a n) := by
  have hbox : (x.1.length - 1 < c₀.re ∧ c₀.re < x.1.length + x.2.1.cod.length) ∧
      g c₀.re < c₀.im ∧ c₀.im < 0 := by
    obtain ⟨j⟩ : Nonempty (Fin x.2.1.dom.length ⊕ Fin x.2.1.cod.length) := by
      rw [← Fintype.card_pos_iff, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      exact Nat.pos_of_ne_zero hx
    exact hsub j c₀ (hb j).left_mem (hb j).ne
  have hc₀ : g c₀.re < c₀.im ∧ c₀.im < 0 := hbox.2
  -- the ends of the web
  have hfoot : ∀ m j, a m = b (.inr j) → f m = q (.inr j) := fun m j hmb => by
    by_contra hne
    have h1 : (q (.inr j)).im < 0 := h.inner m _ (hmb ▸ (hb _).right_mem) (Ne.symm hne)
    rw [hqr] at h1
    exact lt_irrefl _ h1
  have hrim : ∀ n, (f (e n)).im = 0 → ∃ k : ℕ, f (e n) = k ∧
      (x.1 ++ x.2.1.cod ++ x.2.2)[k]? = some (σ (e n)) ∧
      (k < x.1.length ∨ x.1.length + x.2.1.cod.length ≤ k) := by
    intro n hn
    rcases h.foot (e n) with ⟨h1, -⟩ | ⟨k, h1, h2, h3⟩
    · exact absurd hn (show (f (e n)).im < 0 from h1).ne
    · refine ⟨k, h1, h2, ?_⟩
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
        ∃ k : ℕ, u q'.re = k ∧ (x.1 ++ x.2.1.dom ++ x.2.2)[k]? = some (σ (e n)) := by
    intro n
    rcases hlegs n with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, h1, h2, h3⟩
    · exact ⟨_, Or.inl ⟨h1, rfl, h2⟩⟩
    · obtain ⟨k, hk, hsk, hk'⟩ := hrim n h1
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
        · refine ⟨k, hul _ ?_, by rw [← hsk]; simp [List.getElem?_append, h4]⟩
          rw [le_sub_iff_add_le]
          exact_mod_cast h4
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h4
          refine ⟨x.1.length + x.2.1.dom.length + i, ?_, ?_⟩
          · rw [hur _ (by exact_mod_cast h4)]
            push_cast
            ring
          · rw [← hsk, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
            simp
    · refine ⟨q (.inl j), Or.inr ⟨_, h1 ▸ hb _, h2, fun z hz => ⟨fun h4 => ?_, fun h4 => ?_⟩,
        fun h4 => (hc n).not_ge (h2.symm.subset h4).2, x.1.length + j, ?_, ?_⟩⟩
      · by_contra h5
        exact (hsub _ z hz h5).2.1.ne' h4
      · rw [h4, (hql j).1]
      · rw [(hql j).2]
        push_cast
        rfl
      · rw [← h3]
        simp [List.getElem?_append]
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
    obtain ⟨m, hm⟩ := h.place k (by simp only [List.length_append]; lia)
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
    · exact absurd (h4 ▸ h0) hc₀.2.ne
  have hplace : ∀ k < (x.1 ++ x.2.1.dom ++ x.2.2).length, ∃ n, (q' n).im = g (q' n).re ∧
      u (q' n).re = k := by
    intro k hk
    simp only [List.length_append] at hk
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
  have hunion : ⋃ n, a n = (⋃ j, b j) ∪ strandsAbove x g ∪
      ⋃ n, a (e n) ∩ {z | z.im ≤ g z.re} := by
    refine Subset.antisymm (iUnion_subset fun m z hz => ?_) (union_subset (union_subset
      (iUnion_subset ?_) fun z ⟨⟨i, hi, hzi⟩, h1, h2⟩ => ?_) (iUnion_subset fun n =>
      inter_subset_left.trans (subset_iUnion a (e n))))
    · by_cases hme : m ∈ range e
      · obtain ⟨n, rfl⟩ := hme
        rcases le_total z.im (g z.re) with h1 | h1
        · exact Or.inr (mem_iUnion.2 ⟨n, hz, h1⟩)
        · refine Or.inl ?_
          rcases hlegs n with ⟨h2, -⟩ | ⟨h2, h3⟩ | ⟨j, -, h2, -⟩
          · exact absurd (h2 z hz) h1.not_gt
          · obtain ⟨k, hk, hsk, hk'⟩ := hrim n h2
            have hklen := (List.getElem?_eq_some_iff.1 hsk).1
            simp only [List.length_append] at hklen
            refine Or.inr ⟨⟨k, hk'.imp id fun h4 => ⟨k - (x.1.length + x.2.1.cod.length), by lia,
              by lia⟩, ?_⟩, h1, h.im_nonpos hz⟩
            rw [h3 z hz h1, hk, natCast_re]
          · exact Or.inl (mem_iUnion.2 ⟨_, h2.subset ⟨hz, h1⟩⟩)
      · obtain ⟨j, hj⟩ := hrest m hme
        exact Or.inl (Or.inl (mem_iUnion.2 ⟨_, hj.subset hz⟩))
    · rintro (j | j)
      · obtain ⟨n, hn⟩ := hdom j
        exact (hn.symm.subset.trans inter_subset_left).trans (subset_iUnion a (e n))
      · obtain ⟨m, -, hm⟩ := hcod j
        exact hm.symm.subset.trans (subset_iUnion a m)
    · obtain ⟨n, -, hn⟩ := hstrand i hi
      exact mem_iUnion.2 ⟨e n, hn z hzi h1 h2⟩
  -- the vertices
  have hcen : ∀ m j, a m = b (.inr j) → c m = c₀ := fun m j hmb => by
    have h1 := h.isArc m
    rw [hmb, hfoot m j hmb] at h1
    exact isArc_left_unique h1 (hb _)
  have hout : ∀ m, c m = c₀ → ∃ j, a m = b (.inr j) := fun m hmc => hrest m (by
    rintro ⟨n, rfl⟩
    have h1 := hc n
    rw [hmc] at h1
    exact absurd h1 hc₀.1.not_gt)
  have hleg : ∀ (m m' : Λ) (i j : Fin x.2.1.cod.length), a m = b (.inr i) →
      a m' = b (.inr j) → m = m' → (i : ℕ) = j := by
    intro m m' i j hi hj hmm
    rw [← hmm] at hj
    have h1 := ((hqr i).symm.trans ((hfoot m i hi).symm.trans (hfoot m j hj))).trans (hqr j)
    have h2 : (x.1.length : ℝ) + (i : ℕ) = x.1.length + (j : ℕ) := congrArg Complex.re h1
    have h3 := add_left_cancel h2
    exact_mod_cast h3
  have hinj : ∀ (m m' : Λ) (i j : Fin x.2.1.cod.length), a m = b (.inr i) →
      a m' = b (.inr j) → (i : ℕ) = j → m = m' := by
    intro m m' i j hi hj hij
    have h1 : f m' = f m := by rw [hfoot m i hi, hfoot m' j hj, Fin.ext hij]
    rcases h.foot m with ⟨h2, -⟩ | ⟨k, -, -, h2⟩
    · have h3 : (f m).im < 0 := h2
      rw [hfoot m i hi, hqr] at h3
      exact absurd h3 (lt_irrefl _)
    · exact (h2 m' h1).symm
  have hpiece : 2 < x.2.1.cod.length ↔
      ∃ l m : Λ, l ≠ m ∧ c l = c₀ ∧ c m = c₀ ∧ σ l = σ m := by
    constructor
    · intro hk
      obtain ⟨m₀, -, h0⟩ := hcod ⟨0, by omega⟩
      obtain ⟨m₁, -, h1⟩ := hcod ⟨1, by omega⟩
      obtain ⟨m₂, -, h2⟩ := hcod ⟨2, hk⟩
      have hc0 := hcen m₀ _ h0
      rcases h.centre m₀ with ⟨m, -, -, -, h3⟩ | ⟨m, n, h3, -, -, h4, -, h5, -⟩
      · rcases h3 m₁ ((hcen m₁ _ h1).trans hc0.symm) with h4 | h4
        · exact absurd (show (1 : ℕ) = 0 from hleg _ _ _ _ h1 h0 h4) (by decide)
        · rcases h3 m₂ ((hcen m₂ _ h2).trans hc0.symm) with h5 | h5
          · exact absurd (show (2 : ℕ) = 0 from hleg _ _ _ _ h2 h0 h5) (by decide)
          · exact absurd (show (1 : ℕ) = 2 from hleg _ _ _ _ h1 h2 (h4.trans h5.symm))
              (by decide)
      · exact ⟨m₀, m, h3.symm, hc0, h4.trans hc0, h5.symm⟩
    · rintro ⟨l, m, hlm, hl, hm1, hσ⟩
      rcases h.centre l with ⟨m', -, -, h1, h2⟩ | ⟨m₁, m₂, h1, h2, h3, h4, h5, -⟩
      · rcases h2 m (hm1.trans hl.symm) with h3 | h3
        · exact absurd h3.symm hlm
        · rw [← h3, ← hσ] at h1
          rcases Int.units_eq_one_or (σ l) with h4 | h4
          · rw [h4] at h1
            exact absurd h1 (by decide)
          · rw [h4] at h1
            exact absurd h1 (by decide)
      · obtain ⟨i, hi⟩ := hout l hl
        obtain ⟨i₁, hi₁⟩ := hout m₁ (h4.trans hl)
        obtain ⟨i₂, hi₂⟩ := hout m₂ (h5.trans hl)
        have n1 : (i₁ : ℕ) ≠ i := fun h7 => h1 (hinj _ _ _ _ hi₁ hi h7)
        have n2 : (i₂ : ℕ) ≠ i := fun h7 => h2 (hinj _ _ _ _ hi₂ hi h7)
        have n3 : (i₁ : ℕ) ≠ i₂ := fun h7 => h3 (hinj _ _ _ _ hi₁ hi₂ h7)
        have l0 := i.isLt
        have l1 := i₁.isLt
        have l2 := i₂.isLt
        omega
  have hverts : {z : ℂ | ∃ l m : Λ, l ≠ m ∧ c l = z ∧ c m = z ∧ σ l = σ m} =
      {z : ℂ | ∃ l m : Λ', l ≠ m ∧ c (e l) = z ∧ c (e m) = z ∧ σ (e l) = σ (e m)} ∪
        {z : ℂ | (∃ v, x.2.1 = Piece.vertex v) ∧ z = c₀} := by
    ext z
    constructor
    · rintro ⟨l, m, hlm, rfl, h2, h3⟩
      by_cases hle : l ∈ range e
      · obtain ⟨n, rfl⟩ := hle
        obtain ⟨k, rfl⟩ := hcentre n m h2
        exact Or.inl ⟨n, k, fun h4 => hlm (congrArg e h4), rfl, h2, h3⟩
      · obtain ⟨j, hj⟩ := hrest l hle
        have h4 := hcen l j hj
        exact Or.inr ⟨hv.2 (hpiece.2 ⟨l, m, hlm, h4, h2.trans h4, h3⟩), h4⟩
    · rintro (⟨l, m, hlm, h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact ⟨e l, e m, he.ne hlm, h1, h2, h3⟩
      · rw [h2]
        exact hpiece.1 (hv.1 h1)
  -- the centre of the piece is on its legs
  have hmem : c₀ ∈ ⋃ j, b j := by
    obtain ⟨j⟩ : Nonempty (Fin x.2.1.dom.length ⊕ Fin x.2.1.cod.length) := by
      rw [← Fintype.card_pos_iff, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      exact Nat.pos_of_ne_zero hx
    exact mem_iUnion.2 ⟨j, (hb j).left_mem⟩
  have hadd : ∀ B T G : Set ℂ, c₀ ∈ B → B ∪ T ∪ G = B ∪ T ∪ {c₀} ∪ G := fun B T G hB => by
    have hBT : ({c₀} : Set ℂ) ⊆ B ∪ T := singleton_subset_iff.2 (Or.inl hB)
    rw [union_eq_self_of_subset_right hBT]
  rw [hunion, hadd _ _ _ hmem, hverts]
  refine IsDrawn.of_layer hg hg0 hu hm hs hul hur hbox hql hqr hb hsub hd (fun z hz => ?_) ?_ ?_
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    exact hn.2
  · rintro _ ⟨l, m, -, rfl, -⟩
    exact (hc l).le
  · rw [image_iUnion]
    convert ih _ _ _ (h.cut he hg hg0 hu hm.injective hs hq' hplace hcentre) fun n hn => ?_ using 1
    · ext z
      constructor
      · rintro ⟨_, ⟨l, m, hlm, rfl, h2, h3⟩, rfl⟩
        exact ⟨l, m, hlm, rfl, congrArg (fun z : ℂ => (⟨u z.re, z.im - g z.re⟩ : ℂ)) h2, h3⟩
      · rintro ⟨l, m, hlm, rfl, h2, h3⟩
        have h4 : (c (e m)).re = (c (e l)).re := hm.injective (congrArg Complex.re h2)
        have h5 : (c (e m)).im - g (c (e m)).re = (c (e l)).im - g (c (e l)).re :=
          congrArg Complex.im h2
        rw [h4] at h5
        exact ⟨c (e l), ⟨l, m, hlm, rfl, Complex.ext h4 (sub_left_inj.1 h5), h3⟩, rfl⟩
    · have hn' : (q' n).im < g (q' n).re := sub_neg.1 hn
      rcases hq' n with ⟨h1, h2, -⟩ | ⟨τ, h1, -, h2, -⟩
      · rw [h2] at hn'
        exact ⟨hn'.trans (hg0 _), fun h3 => (h3 ▸ hn').not_gt hc₀.1⟩
      · exact absurd ((h2 _ h1.right_mem).2 rfl) hn'.ne

end Skein.A2.IsStarWeb
