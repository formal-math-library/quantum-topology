/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackJoined
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackPieces
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackBands
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Respeed
import Canon.Lemmas.Skein.EndGluing.Main
import Canon.Lemmas.Skein.EndGluing.Window

/-!
# The stack of two families of straight relative links

The copies of two families of straight relative links of the cylinder in its two half-size
copies fit together to a family of straight relative links: the rectangles of the two families
which end on the inner lines are glued, end to end, to closed bands and to longer rectangles
(`Skein.EndGluing.IsJoined.exists_glued`), and the free ends, on the outer lines, are brought back
to unit speed (`Skein.RelKauffmanCylinder.exists_isStraight_of_speed`).

## Main results

* `Skein.RelKauffmanCylinder.exists_isRelFamily_stack`: the stack of two families.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open EndGluing

variable {k n₁ m₁ n₂ m₂ : ℕ} {ξ : Fin k → ℝ → E3}

/-- **The stack of two families of straight relative links** is a family of straight relative
links: it sweeps out the stacks of the members at the times `0` and `1`, its closed bands contain
the copies of the closed bands, and the copies of the rectangles are, away from their ends, windows
of its bands and rectangles. -/
theorem exists_isRelFamily_stack (hξ : IsStackPts ξ) {d : ℝ} (hd : 0 < d)
    {b₁ : ℝ → Fin n₁ → ℝ × ℝ → E3} {a₁ : ℝ → Fin m₁ → ℝ × ℝ → E3}
    {b₂ : ℝ → Fin n₂ → ℝ × ℝ → E3} {a₂ : ℝ → Fin m₂ → ℝ × ℝ → E3}
    (h₁ : IsRelFamily ξ b₁ a₁) (hs₁ : ∀ u ∈ Icc (0 : ℝ) 1, IsStraight d (a₁ u))
    (h₂ : IsRelFamily ξ b₂ a₂) (hs₂ : ∀ u ∈ Icc (0 : ℝ) 1, IsStraight d (a₂ u)) :
    ∃ (N M : ℕ) (b : ℝ → Fin N → ℝ × ℝ → E3) (a : ℝ → Fin M → ℝ × ℝ → E3) (d' : ℝ),
      0 < d' ∧ IsRelFamily ξ b a ∧ (∀ u ∈ Icc (0 : ℝ) 1, IsStraight d' (a u)) ∧
      (∀ u ∈ ({0, 1} : Set ℝ), bandSet (b u) ∪ arcSet (a u) =
        stackSet (bandSet (b₁ u) ∪ arcSet (a₁ u)) (bandSet (b₂ u) ∪ arcSet (a₂ u))) ∧
      (∀ i, ∃ i', ∀ q, b 0 i' q = stackUp (b₁ 0 i q)) ∧
      (∀ i, ∃ i', ∀ q, b 0 i' q = stackDown (b₂ 0 i q)) ∧
      (∀ j, IsWindow (b 0) (a 0) d fun q => stackUp (a₁ 0 j q)) ∧
      ∀ j, IsWindow (b 0) (a 0) d fun q => stackDown (a₂ 0 j q) := by
  classical
  -- a smaller depth
  set d₁ : ℝ := min d (1 / 4) with hd₁def
  have hd₁ : 0 < d₁ := lt_min hd (by norm_num)
  have hd₁d : d₁ ≤ d := min_le_left _ _
  have hd₁4 : d₁ ≤ 1 / 4 := min_le_right _ _
  have hs₁' : ∀ u ∈ Icc (0 : ℝ) 1, IsStraight d₁ (a₁ u) := fun u hu j s hs t ht =>
    hs₁ u hu j s ⟨hs.1, hs.2.trans hd₁d⟩ t ht
  have hs₂' : ∀ u ∈ Icc (0 : ℝ) 1, IsStraight d₁ (a₂ u) := fun u hu j s hs t ht =>
    hs₂ u hu j s ⟨hs.1, hs.2.trans hd₁d⟩ t ht
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0d : (0 : ℝ) ∈ Icc (0 : ℝ) d₁ := ⟨le_rfl, hd₁.le⟩
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  -- the pieces are joined; their gluing
  obtain ⟨mate, ρ, hJ, hfree₁, hfree₂⟩ := exists_isJoined_stackPiece hξ hd₁ h₁ hs₁' h₂ hs₂'
  obtain ⟨N, M, B, A, e₀, e₁, K, hBs, hBf, hAs, hAd, hAinj, hBA, hU, hW, hE, hF⟩ := hJ.exists_glued
  obtain ⟨hGdef, hGint, hGset⟩ := isBandDeformation_stackBands h₁ h₂
  -- the points of the glued bands and rectangles are points of pieces
  have hcyl : ∀ u p, ∀ q ∈ rect, stackPiece a₁ a₂ u p q ∈ cyl := fun u p q hq =>
    stackPiece_mem_cyl h₁ h₂ u p hq
  have hpiece : ∀ u y, y ∈ bandSet (B u) ∪ arcSet (A u) →
      ∃ p, ∃ q ∈ rect, stackPiece a₁ a₂ u p q = y := by
    intro u y hy
    rw [hU u] at hy
    simpa using hy
  have hBmem : ∀ u i s t, |t| ≤ 1 → B u i (s, t) ∈ bandSet (B u) ∪ arcSet (A u) :=
    fun u i s t ht => Or.inl ⟨i, s, t, ht, rfl⟩
  have hAmem : ∀ u j, ∀ p ∈ rect, A u j p ∈ bandSet (B u) ∪ arcSet (A u) := fun u j p hp =>
    Or.inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩
  -- the copies of the closed bands are disjoint from the pieces
  have hGpiece : ∀ u, ∀ y ∈ bandSet (stackBands b₁ b₂ u), ∀ p, ∀ q ∈ rect,
      y ≠ stackPiece a₁ a₂ u p q := by
    intro u y hy p q hq
    rw [hGset u] at hy
    rcases hy with ⟨z, ⟨i, s, t, ht, rfl⟩, rfl⟩ | ⟨z, ⟨i, s, t, ht, rfl⟩, rfl⟩
    · exact stackUp_band_ne_stackPiece h₁ h₂ u i s ht p hq
    · exact stackDown_band_ne_stackPiece h₁ h₂ u i s ht p hq
  -- the free ends of the pieces are the ends of the rectangles
  have hfreeA : ∀ h', mate h' = none → ∀ u, ∀ τ ∈ Icc (-1 : ℝ) 1,
      ∃ j, endChart (stackPiece a₁ a₂ u) h' (0, τ) = A u j (0, τ) ∨
        endChart (stackPiece a₁ a₂ u) h' (0, τ) = A u j (1, -τ) := by
    intro h' hm u τ hτ
    obtain ⟨j, rfl | rfl⟩ := hF h' hm
    · refine ⟨j, Or.inl ?_⟩
      have := ((hE j).2.2.2 u 0 h00 τ hτ).1
      rw [zero_div] at this
      exact this.symm
    · refine ⟨j, Or.inr ?_⟩
      have := ((hE j).2.2.2 u 0 h00 (-τ) (hneg τ hτ)).2
      rw [zero_div, sub_zero, neg_neg] at this
      exact this.symm
  -- a point of a piece on the boundary of the cylinder is a point of an end of a rectangle
  have hfr : ∀ u p, ∀ q ∈ rect, stackPiece a₁ a₂ u p q ∈ frontier cyl →
      ∃ j, ∃ τ ∈ Icc (-1 : ℝ) 1, stackPiece a₁ a₂ u p q = A u j (0, τ) ∨
        stackPiece a₁ a₂ u p q = A u j (1, τ) := by
    rintro u (j | j) q hq hfr'
    · obtain ⟨e, τ, hτ, hy1, heq⟩ := stackPiece_inl_mem_frontier hξ h₁ a₂ u j hq hfr'
      obtain ⟨j', h' | h'⟩ := hfreeA _ ((hfree₁ j e).2 hy1) u τ hτ
      · exact ⟨j', τ, hτ, Or.inl (heq.trans h')⟩
      · exact ⟨j', -τ, hneg τ hτ, Or.inr (heq.trans h')⟩
    · obtain ⟨e, τ, hτ, hy1, heq⟩ := stackPiece_inr_mem_frontier hξ h₂ a₁ u j hq hfr'
      obtain ⟨j', h' | h'⟩ := hfreeA _ ((hfree₂ j e).2 hy1) u τ hτ
      · exact ⟨j', τ, hτ, Or.inl (heq.trans h')⟩
      · exact ⟨j', -τ, hneg τ hτ, Or.inr (heq.trans h')⟩
  -- the rectangles run along the chords over their ends, at half the speed of the pieces
  have hfreeEnd : ∀ h', mate h' = none → ∃ i, ∀ u, ∀ x ∈ Icc (0 : ℝ) d₁, ∀ t ∈ Icc (-1 : ℝ) 1,
      endChart (stackPiece a₁ a₂ u) h' (x, t) = chordPoint (x / 2) (ξ i (-t)) := by
    rintro ⟨j | j, e⟩ hm
    · exact exists_stackPiece_inl_end hξ h₁ hs₁' a₂ j e ((hfree₁ j e).1 hm)
    · exact exists_stackPiece_inr_end hξ h₂ hs₂' a₁ j e ((hfree₂ j e).1 hm)
  have hend : ∀ j, ∃ i i', (∀ u, ∀ x ∈ Icc (0 : ℝ) d₁, ∀ t ∈ Icc (-1 : ℝ) 1,
        A u j (x / K j, t) = chordPoint (x / 2) (ξ i (-t))) ∧
      ∀ u, ∀ x ∈ Icc (0 : ℝ) d₁, ∀ t ∈ Icc (-1 : ℝ) 1,
        A u j (1 - x / K j, t) = chordPoint (x / 2) (ξ i' t) := by
    intro j
    obtain ⟨i, hi⟩ := hfreeEnd (e₀ j) (hE j).2.1
    obtain ⟨i', hi'⟩ := hfreeEnd (e₁ j) (hE j).2.2.1
    refine ⟨i, i', fun u x hx t ht => ?_, fun u x hx t ht => ?_⟩
    · rw [((hE j).2.2.2 u x ⟨hx.1, hx.2.trans (by linarith)⟩ t ht).1]
      exact hi u x hx t ht
    · rw [((hE j).2.2.2 u x ⟨hx.1, hx.2.trans (by linarith)⟩ t ht).2,
        hi' u x hx (-t) (hneg t ht), neg_neg]
  choose i₀ i₁ hend₀ hend₁ using hend
  have hA0 : ∀ u j, ∀ t ∈ Icc (-1 : ℝ) 1, A u j (0, t) = ξ (i₀ j) (-t) := fun u j t ht => by
    have := hend₀ j u 0 h0d t ht
    rwa [zero_div, zero_div, chordPoint_zero] at this
  have hA1 : ∀ u j, ∀ t ∈ Icc (-1 : ℝ) 1, A u j (1, t) = ξ (i₁ j) t := fun u j t ht => by
    have := hend₁ j u 0 h0d t ht
    rwa [zero_div, zero_div, sub_zero, chordPoint_zero] at this
  -- the closed bands of the stack
  have hBdef : IsBandDeformation 𝓘(ℝ, E3) fun u => Fin.append (stackBands b₁ b₂ u) (B u) := by
    refine hGdef.append ⟨fun i => (hBs i).contMDiff, fun u _ => hBf u⟩ fun u _ => ?_
    rw [Set.disjoint_left]
    intro y hy1 ⟨i, s, t, ht, hy2⟩
    obtain ⟨p, q, hq, hpq⟩ := hpiece u _ (hBmem u i s t ht)
    exact hGpiece u y hy1 p q hq (hy2.symm.trans hpq.symm)
  -- the family before the free ends are brought back to unit speed
  have hfam : IsRelFamily ξ (fun u => Fin.append (stackBands b₁ b₂ u) (B u)) A := by
    refine ⟨fun i => contMDiff_iff_contDiff.1 (hBdef.1 i), hAs, fun u hu => ?_⟩
    refine ⟨hBdef.2 u hu, fun i s t ht => ?_, fun j => ?_, fun j p hp => ?_, hAinj u,
      fun i j s t ht p hp => ?_, fun j p hp => ?_,
      fun j => ⟨i₀ j, i₁ j, fun t ht => ⟨hA0 u j t ht, hA1 u j t ht⟩⟩, fun i => ?_⟩
    · -- the closed bands lie in the interior
      induction i using Fin.addCases with
      | left i =>
        beta_reduce
        rw [Fin.append_left]
        exact hGint u i s t ht
      | right i =>
        beta_reduce
        rw [Fin.append_right]
        obtain ⟨p, q, hq, hpq⟩ := hpiece u _ (hBmem u i s t ht)
        by_contra hni
        have hfr' : stackPiece a₁ a₂ u p q ∈ frontier cyl := by
          rw [hpq]
          exact ⟨subset_closure (hpq ▸ hcyl u p q hq), hni⟩
        obtain ⟨j, τ, hτ, h' | h'⟩ := hfr u p q hq hfr'
        · exact hBA u i j s t ht (0, τ) ⟨h00, hτ⟩ (hpq.symm.trans h')
        · exact hBA u i j s t ht (1, τ) ⟨h11, hτ⟩ (hpq.symm.trans h')
    · -- the rectangles are smooth
      have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ((u, q) : ℝ × ℝ × ℝ)) rect := by
        apply ContDiff.contDiffOn
        fun_prop
      exact ((hAs j).comp h1 fun q hq => ⟨mem_univ _, hq⟩).contMDiffOn
    · -- and immersed
      rw [mfderivWithin_eq_fderivWithin]
      exact hAd u j p hp
    · -- the closed bands are disjoint from the rectangles
      induction i using Fin.addCases with
      | left i =>
        beta_reduce
        rw [Fin.append_left]
        obtain ⟨p', q, hq, hpq⟩ := hpiece u _ (hAmem u j p hp)
        rw [← hpq]
        exact hGpiece u _ ⟨i, s, t, ht, rfl⟩ p' q hq
      | right i =>
        beta_reduce
        rw [Fin.append_right]
        exact hBA u i j s t ht p hp
    · -- the rectangles meet the boundary in their ends
      obtain ⟨p', q, hq, hpq⟩ := hpiece u _ (hAmem u j p hp)
      refine ⟨hpq ▸ hcyl u p' q hq, ?_⟩
      rw [mem_regionBoundary_cyl_iff_frontier]
      constructor
      · intro hfr'
        rw [← hpq] at hfr'
        obtain ⟨j', τ, hτ, h' | h'⟩ := hfr u p' q hq hfr'
        · have := (hAinj u j j' p hp (0, τ) ⟨h00, hτ⟩ (hpq.symm.trans h')).2
          exact Or.inl (congrArg Prod.fst this)
        · have := (hAinj u j j' p hp (1, τ) ⟨h11, hτ⟩ (hpq.symm.trans h')).2
          exact Or.inr (congrArg Prod.fst this)
      · obtain ⟨s, t⟩ := p
        rintro (h0 | h1)
        · obtain rfl : s = 0 := h0
          rw [hA0 u j t hp.2, ← mem_regionBoundary_cyl_iff_frontier]
          exact hξ.framed.2.2.2 _ _ (hneg t hp.2)
        · obtain rfl : s = 1 := h1
          rw [hA1 u j t hp.2, ← mem_regionBoundary_cyl_iff_frontier]
          exact hξ.framed.2.2.2 _ _ hp.2
    · -- every framed point is an end of a rectangle
      have key : ∃ h', mate h' = none ∧
          ∀ u, endChart (stackPiece a₁ a₂ u) h' (0, 0) = ξ i 0 := by
        rcases exists_stackPiece_end_eq hξ h₁ h₂ i with ⟨j, e, hy, hc⟩ | ⟨j, e, hy, hc⟩
        · exact ⟨(Sum.inl j, e), (hfree₁ j e).2 hy, hc⟩
        · exact ⟨(Sum.inr j, e), (hfree₂ j e).2 hy, hc⟩
      obtain ⟨h', hm, hc⟩ := key
      obtain ⟨j, h'' | h''⟩ := hfreeA h' hm u 0 h0I
      · exact ⟨j, Or.inl (h''.symm.trans (hc u))⟩
      · rw [neg_zero] at h''
        exact ⟨j, Or.inr (h''.symm.trans (hc u))⟩
  -- the depth, in the lengthwise variable, to which all the rectangles run along the chords
  set Ks : ℝ := ∑ j, (K j : ℝ) + 1 with hKsdef
  have hKKs : ∀ j, (K j : ℝ) ≤ Ks := fun j => by
    have := Finset.single_le_sum (f := fun j => (K j : ℝ)) (fun j _ => Nat.cast_nonneg (K j))
      (Finset.mem_univ j)
    linarith
  have hKpos : ∀ j, (0 : ℝ) < K j := fun j => Nat.cast_pos.2 (hE j).1
  have hKs1 : 1 ≤ Ks := by
    have : (0 : ℝ) ≤ ∑ j, (K j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg (K j)
    linarith
  set δ : ℝ := d₁ / Ks with hδdef
  have hδ : 0 < δ := div_pos hd₁ (by linarith)
  have hδd : δ ≤ d₁ := div_le_self hd₁.le hKs1
  have hδK : ∀ j, δ ≤ d₁ / K j := fun j =>
    div_le_div_of_nonneg_left hd₁.le (hKpos j) (hKKs j)
  have hsp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      A u j (s, t) = chordPoint (K j / 2 * s) (A u j (0, t)) ∧
      A u j (1 - s, t) = chordPoint (K j / 2 * s) (A u j (1, t)) := by
    intro u _ j s hs t ht
    have hx : (K j : ℝ) * s ∈ Icc (0 : ℝ) d₁ := by
      refine ⟨mul_nonneg (hKpos j).le hs.1, ?_⟩
      have := hs.2.trans (hδK j)
      rwa [le_div_iff₀ (hKpos j), mul_comm] at this
    have e : (K j : ℝ) * s / K j = s := mul_div_cancel_left₀ s (hKpos j).ne'
    have e' : (K j : ℝ) * s / 2 = K j / 2 * s := by ring
    have h1 := hend₀ j u _ hx t ht
    have h2 := hend₁ j u _ hx t ht
    rw [e, e'] at h1 h2
    rw [hA0 u j t ht, hA1 u j t ht]
    exact ⟨h1, h2⟩
  obtain ⟨a', d', hd', hfam', hstr', hmid, harc⟩ := exists_isStraight_of_speed hfam hδ
    (by linarith) (κ := fun j => (K j : ℝ) / 2) (fun j => by have := hKpos j; positivity) hsp
  -- a point of a piece away from its ends is away from the ends of its rectangle
  have hmargin : ∀ j, ∀ y : ℝ, d₁ ≤ y → y ≤ K j - d₁ →
      δ ≤ y / K j ∧ y / K j ≤ 1 - δ := by
    intro j y h1 h2
    constructor
    · exact (hδK j).trans (div_le_div_of_nonneg_right h1 (hKpos j).le)
    · have : y / K j ≤ 1 - d₁ / K j := by
        rw [div_le_iff₀ (hKpos j)]
        have : (1 - d₁ / K j) * K j = K j - d₁ := by
          rw [sub_mul, one_mul, div_mul_cancel₀ _ (hKpos j).ne']
        linarith
      linarith [hδK j]
  -- every piece is a window of the family at the time `0`
  have hwin : ∀ p, IsWindow (Fin.append (stackBands b₁ b₂ 0) (B 0)) (a' 0) d₁
      (stackPiece a₁ a₂ 0 p) := by
    intro p
    rcases hW p with ⟨i, α, w, e, hw, he, h⟩ | ⟨j, k', hk', h | h⟩
    · refine Or.inl ⟨Fin.natAdd (n₁ + n₂) i, α, w, e, hw, he, fun x hx t ht => ?_⟩
      rw [Fin.append_right]
      exact h 0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩ t ht
    · have hk'' : (k' : ℝ) + 1 ≤ K j := by exact_mod_cast hk'
      refine Or.inr ⟨j, k' / K j, 1 / K j, 1, one_div_ne_zero (hKpos j).ne', by simp,
        fun x hx t ht => ?_⟩
      have e : (k' : ℝ) / K j + 1 / K j * x = (k' + x) / K j := by ring
      have hm := hmargin j (k' + x) (by linarith [hx.1, (Nat.cast_nonneg k' : (0 : ℝ) ≤ k')])
        (by linarith [hx.2])
      rw [e, one_mul]
      refine ⟨by linarith [hm.1], by linarith [hm.2], ?_⟩
      rw [hmid 0 j _ hm t]
      exact h 0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩ t ht
    · have hk'' : (k' : ℝ) + 1 ≤ K j := by exact_mod_cast hk'
      refine Or.inr ⟨j, (k' + 1) / K j, -(1 / K j), -1,
        neg_ne_zero.2 (one_div_ne_zero (hKpos j).ne'), by simp, fun x hx t ht => ?_⟩
      have e : ((k' : ℝ) + 1) / K j + -(1 / K j) * x = (k' + 1 - x) / K j := by ring
      have hm := hmargin j (k' + 1 - x)
        (by linarith [hx.2, (Nat.cast_nonneg k' : (0 : ℝ) ≤ k')]) (by linarith [hx.1])
      rw [e, neg_one_mul]
      refine ⟨by linarith [hm.1], by linarith [hm.2], ?_⟩
      rw [hmid 0 j _ hm (-t)]
      exact h 0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩ t ht
  refine ⟨n₁ + n₂ + N, M, fun u => Fin.append (stackBands b₁ b₂ u) (B u), a', d', hd', hfam',
    hstr', fun u hu => ?_, fun i => ?_, fun i => ?_, fun j => ?_, fun j => ?_⟩
  · -- the sets swept out at the times `0` and `1`
    have hst : Real.smoothTransition u = u := by
      rcases hu with rfl | rfl
      · exact Real.smoothTransition.zero
      · exact Real.smoothTransition.one
    rw [harc u, bandSet_append, hGset u, union_assoc, hU u, iUnion_stackPiece, hst]
    simp only [stackSet, image_union]
    ac_rfl
  · refine ⟨Fin.castAdd N (Fin.castAdd n₂ i), fun q => ?_⟩
    simp [stackBands, Real.smoothTransition.zero]
  · refine ⟨Fin.castAdd N (Fin.natAdd n₁ i), fun q => ?_⟩
    simp [stackBands, Real.smoothTransition.zero]
  · have h := (hwin (Sum.inl j)).mono hd₁d
    simpa [stackPiece, Real.smoothTransition.zero] using h
  · have h := (hwin (Sum.inr j)).mono hd₁d
    simpa [stackPiece, Real.smoothTransition.zero] using h

end RelKauffmanCylinder

end Skein
