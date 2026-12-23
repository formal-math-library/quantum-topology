/-
Replacing the end of a rectangle of a relative framed link by a family of ends.
-/
import Canon.Lemmas.Skein.Relative.Reedge

/-!
# Replacing the end of a rectangle

Let `(b, a)` parametrise a relative framed link in a region `N`.  A map `g` of the rectangle
`[0, η] × [-1, 1]`, `η < 1`, which is an embedded surface in `N` meeting the boundary of `N` in
its side of depth `0`, which is the end `e` of the rectangle `a j` on the framed point and near
the depth `η`, and which meets the link only in that end of `a j`, can be put in the place of
the end of `a j` (`Skein.replaceEnd`).

## Main results

* `Skein.IsRelLinkParam.bandSet_union_arcSet_update_replaceEnd`: the set swept out is the old
  one with the old end replaced by the image of `g`; this needs nothing of `g`.
* `Skein.IsRelLinkParam.isRelLinkParam_update_replaceEnd_of_ends`: the result parametrises a
  relative framed link, with the framed points in which the new rectangles end; the side of `g`
  of depth `0` need not be the old end here.
* `Skein.IsRelLinkParam.isRelLinkParam_update_replaceEnd`: when it is, the framed points are the
  old ones.
* `Skein.IsRelLinkParam.isRelFamily_update_replaceEnd`: a smooth family of such maps gives a
  family of relative framed links.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **The set swept out after the replacement of an end.**  The closed bands `b` and the
rectangles `a` of a parametrised relative framed link, with the end `e` of `a j` replaced to the
depth `η ≤ 1` by any map `X`, sweep out the old link without the old end, together with the
image of `X`. -/
theorem IsRelLinkParam.bandSet_union_arcSet_update_replaceEnd (hp : IsRelLinkParam I N ξ b a)
    (j : Fin m) (e : Bool) {η : ℝ} (hη1 : η ≤ 1) (X : ℝ × ℝ → W) :
    bandSet b ∪ arcSet (Function.update a j (replaceEnd (a j) e η X)) =
      ((bandSet b ∪ arcSet a) \ endGerm (a j) e '' (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1)) ∪
        X '' (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1) := by
  classical
  have hsub := rect_subset_of_le hη1
  ext x
  constructor
  · rintro (hx | hx)
    · refine Or.inl ⟨Or.inl hx, ?_⟩
      rintro ⟨q, hq, rfl⟩
      obtain ⟨i, s, t, ht, hx⟩ := hx
      exact hp.band_ne_endGerm i j e s t ht (hsub hq) hx
    · obtain ⟨j₁, p, hp₁, rfl⟩ := exists_of_mem_arcSet hx
      by_cases hj : j₁ = j
      · subst hj
        rw [Function.update_self]
        by_cases hd : (endFlip e p).1 ≤ η
        · refine Or.inr ⟨endFlip e p, ⟨⟨(endFlip_mem hp₁).1.1, hd⟩, (endFlip_mem hp₁).2⟩, ?_⟩
          rw [replaceEnd, if_pos hd]
        · rw [replaceEnd, if_neg hd]
          refine Or.inl ⟨Or.inr (mem_arcSet_of_mem_rect a j₁ hp₁), ?_⟩
          rintro ⟨q, hq, hqx⟩
          have h1 := (hp.eq_of_endGerm_eq (hsub hq) hp₁ hqx).2
          rw [← h1, endFlip_endFlip] at hd
          exact hd hq.1.2
      · rw [Function.update_of_ne hj]
        refine Or.inl ⟨Or.inr (mem_arcSet_of_mem_rect a j₁ hp₁), ?_⟩
        rintro ⟨q, hq, hqx⟩
        exact hp.arc_ne_endGerm hj e hp₁ (hsub hq) hqx.symm
  · rintro (⟨hx | hx, hxX⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl hx
    · obtain ⟨j₁, p, hp₁, rfl⟩ := exists_of_mem_arcSet hx
      refine Or.inr ?_
      by_cases hj : j₁ = j
      · subst hj
        have hd : ¬(endFlip e p).1 ≤ η := fun hd =>
          hxX ⟨endFlip e p, ⟨⟨(endFlip_mem hp₁).1.1, hd⟩, (endFlip_mem hp₁).2⟩, by
            rw [endGerm_apply, endFlip_endFlip]⟩
        have h1 : Function.update a j₁ (replaceEnd (a j₁) e η X) j₁ p = a j₁ p := by
          rw [Function.update_self, replaceEnd, if_neg hd]
        rw [← h1]
        exact mem_arcSet_of_mem_rect _ j₁ hp₁
      · have h1 : Function.update a j (replaceEnd (a j) e η X) j₁ p = a j₁ p := by
          rw [Function.update_of_ne hj]
        rw [← h1]
        exact mem_arcSet_of_mem_rect _ j₁ hp₁
    · refine Or.inr ?_
      have h1 : Function.update a j (replaceEnd (a j) e η X) j (endFlip e q) = X q := by
        rw [Function.update_self, replaceEnd, endFlip_endFlip, if_pos hq.1.2]
      rw [← h1]
      exact mem_arcSet_of_mem_rect _ j (endFlip_mem (hsub hq))

/-- **Replacing the end of a rectangle, with new framed points.**  Let `(b, a)` parametrise a
relative framed link in the region `N` and let `g` be a map of the rectangle
`[0, η] × [-1, 1]`, `η < 1`, which is smooth, immersed and injective there, lies in `N` and
meets the boundary of `N` exactly in its side of depth `0`; which is the end `e` of the
rectangle `a j` at the depths from `η'` on, for some `η' < η`; and which meets the link only in
the end of `a j` to the depth `η`.  Then the bands, with the end `e` of `a j` replaced by `g` to
the depth `η`, parametrise a relative framed link with the framed points `ξ'`, as soon as the
ends of the new rectangles are the framed points `ξ'` and every framed point `ξ' i` is such an
end. -/
theorem IsRelLinkParam.isRelLinkParam_update_replaceEnd_of_ends (hp : IsRelLinkParam I N ξ b a)
    (j : Fin m) (e : Bool) {η η' : ℝ} (hη'η : η' < η) (hη1 : η < 1) {g : ℝ × ℝ → W}
    (hgs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1))
    (hgη : ∀ q ∈ Icc η' η ×ˢ Icc (-1 : ℝ) 1, g q = endGerm (a j) e q)
    (hgimm : ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I g (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1) q))
    (hginj : InjOn g (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1))
    (hgbd : ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1,
      g q ∈ N ∧ (g q ∈ regionBoundary I N ↔ q.1 = 0))
    (hgL : ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1, g q ∈ bandSet b ∪ arcSet a →
      g q ∈ endGerm (a j) e '' (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1)) {ξ' : Fin k → ℝ → W}
    (hends : ∀ j', ∃ i i', ∀ t ∈ Icc (-1 : ℝ) 1,
      Function.update a j (replaceEnd (a j) e η g) j' (0, t) = ξ' i (-t) ∧
        Function.update a j (replaceEnd (a j) e η g) j' (1, t) = ξ' i' t)
    (hall : ∀ i, ∃ j', Function.update a j (replaceEnd (a j) e η g) j' (0, 0) = ξ' i 0 ∨
      Function.update a j (replaceEnd (a j) e η g) j' (1, 0) = ξ' i 0) :
    IsRelLinkParam I N ξ' b (Function.update a j (replaceEnd (a j) e η g)) := by
  classical
  have hsub := rect_subset_of_le hη1.le
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ × ℝ → W, G = endGerm (replaceEnd (a j) e η g) e := ⟨_, rfl⟩
  have hGle : ∀ q : ℝ × ℝ, q.1 ≤ η → G q = g q := fun q hq => by
    rw [hGdef]
    exact endGerm_replaceEnd_of_le _ _ _ hq
  have hGlt : ∀ q : ℝ × ℝ, η < q.1 → G q = endGerm (a j) e q := fun q hq => by
    rw [hGdef]
    exact endGerm_replaceEnd_of_lt _ _ _ hq
  -- from the depth `η'` on the new rectangle is the old one
  have hGfar : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, η' ≤ q.1 → G q = endGerm (a j) e q := by
    intro q hq hq'
    rcases le_or_gt q.1 η with h1 | h1
    · rw [hGle q h1]
      exact hgη q ⟨⟨hq', h1⟩, hq.2⟩
    · exact hGlt q h1
  -- a point of the new rectangle is a point of the old one or misses the link
  have hGL : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, G q = endGerm (a j) e p ∧ (q.1 ≤ η → p.1 ≤ η)) ∨
        G q ∉ bandSet b ∪ arcSet a := by
    intro q hq
    rcases le_or_gt q.1 η with h1 | h1
    · rw [hGle q h1]
      by_cases h2 : g q ∈ bandSet b ∪ arcSet a
      · obtain ⟨p, hp', h3⟩ := hgL q ⟨⟨hq.1.1, h1⟩, hq.2⟩ h2
        exact Or.inl ⟨p, hsub hp', h3.symm, fun _ => hp'.1.2⟩
      · exact Or.inr h2
    · exact Or.inl ⟨q, hq, hGlt q h1, fun h2 => absurd h2 (not_le.2 h1)⟩
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    refine KRel.contMDiffOn_of_eqOn_cover (U := {q : ℝ × ℝ | q.1 < η})
      (V := {q : ℝ × ℝ | η' < q.1}) (isOpen_lt continuous_fst continuous_const)
      (isOpen_lt continuous_const continuous_fst) (fun q _ => ?_) (hgs.mono ?_)
      ((hp.contMDiffOn_endGerm j e).mono inter_subset_left)
      (fun q hq => hGle q (le_of_lt hq.2)) (fun q hq => hGfar q hq.1 (le_of_lt hq.2))
    · rcases lt_or_ge q.1 η with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (hη'η.trans_le h1)
    · exact fun q hq => ⟨⟨hq.1.1.1, le_of_lt hq.2⟩, hq.1.2⟩
  have himm : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I G (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q) := by
    intro q hq
    rcases lt_or_ge q.1 η with h1 | h1
    · have hU : {p : ℝ × ℝ | p.1 < η} ∈ 𝓝 q :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds h1
      rw [KRel.mfderivWithin_eq_of_eqOn_nhds hU hq (fun y hy => hGle y (le_of_lt hy.2))]
      have hset : (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 < η} =
          (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 < η} := by
        ext p
        constructor
        · rintro ⟨⟨⟨h0, -⟩, h2⟩, h3⟩
          exact ⟨⟨⟨h0, le_of_lt h3⟩, h2⟩, h3⟩
        · rintro ⟨⟨⟨h0, -⟩, h2⟩, h3⟩
          exact ⟨⟨⟨h0, (le_of_lt h3).trans hη1.le⟩, h2⟩, h3⟩
      rw [← mfderivWithin_inter hU, hset, mfderivWithin_inter hU]
      exact hgimm q ⟨⟨hq.1.1, h1.le⟩, hq.2⟩
    · have hV : {p : ℝ × ℝ | η' < p.1} ∈ 𝓝 q :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds (hη'η.trans_le h1)
      rw [KRel.mfderivWithin_eq_of_eqOn_nhds hV hq (fun y hy => hGfar y hy.1 (le_of_lt hy.2))]
      exact hp.injective_mfderivWithin_endGerm j e hq
  have hinj : InjOn G (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    have key : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        q.1 ≤ η → η < q'.1 → G q ≠ G q' := by
      intro q hq q' hq' h1 h2 heq
      rw [hGlt q' h2] at heq
      rcases hGL q hq with ⟨p, hp', h3, h4⟩ | h3
      · have h5 := hp.injOn_endGerm j e hp' hq' (h3.symm.trans heq)
        rw [h5] at h4
        exact absurd (h4 h1) (not_le.2 h2)
      · exact h3 (Or.inr (heq ▸ endGerm_mem_arcSet a j e hq'))
    intro q hq q' hq' heq
    rcases le_or_gt q.1 η with h1 | h1 <;> rcases le_or_gt q'.1 η with h2 | h2
    · rw [hGle q h1, hGle q' h2] at heq
      exact hginj ⟨⟨hq.1.1, h1⟩, hq.2⟩ ⟨⟨hq'.1.1, h2⟩, hq'.2⟩ heq
    · exact absurd heq (key q hq q' hq' h1 h2)
    · exact absurd heq.symm (key q' hq' q hq h2 h1)
    · rw [hGlt q h1, hGlt q' h2] at heq
      exact hp.injOn_endGerm j e hq hq' heq
  have ha' : replaceEnd (a j) e η g = endGerm G e := by
    rw [hGdef]
    exact (endGerm_endGerm _ e).symm
  rw [ha'] at hends hall ⊢
  refine hp.update_endGerm_of_ends j e hsm himm hinj (fun q hq => ?_) (fun i s t ht q hq => ?_)
    (fun j' hj' p' hp' q hq => ?_) hends hall
  · rcases le_or_gt q.1 η with h1 | h1
    · rw [hGle q h1]
      have h2 := hgbd q ⟨⟨hq.1.1, h1⟩, hq.2⟩
      exact ⟨h2.1, h2.2.trans ⟨Or.inl, fun h3 => h3.resolve_right fun h4 => by linarith⟩⟩
    · rw [hGlt q h1]
      refine ⟨?_, hp.endGerm_mem_regionBoundary_iff j e hq⟩
      rw [endGerm_apply]
      exact (hp.2.2.2.2.2.2.1 j _ (endFlip_mem hq)).1
  · rcases hGL q hq with ⟨p, hp', h3, -⟩ | h3
    · rw [h3]
      exact hp.band_ne_endGerm i j e s t ht hp'
    · exact fun h2 => h3 (Or.inl ⟨i, s, t, ht, h2⟩)
  · rcases hGL q hq with ⟨p, hp'', h3, -⟩ | h3
    · rw [h3]
      exact hp.arc_ne_endGerm hj' e hp' hp''
    · exact fun h2 => h3 (Or.inr (h2 ▸ mem_arcSet_of_mem_rect a j' hp'))

/-- **Replacing the end of a rectangle.**  Let `(b, a)` parametrise a relative framed link in
the region `N` and let `g` be a map of the rectangle `[0, η] × [-1, 1]`, `η < 1`, which is
smooth, immersed and injective there, lies in `N` and meets the boundary of `N` exactly in its
side of depth `0`, where it is the end `e` of the rectangle `a j`; which is this end of `a j`
at the depths from `η'` on, for some `η' < η`; and which meets the link only in the end of
`a j` to the depth `η`.  Then the bands, with the end `e` of `a j` replaced by `g` to the depth
`η`, parametrise a relative framed link with the same framed points. -/
theorem IsRelLinkParam.isRelLinkParam_update_replaceEnd (hp : IsRelLinkParam I N ξ b a)
    (j : Fin m) (e : Bool) {η η' : ℝ} (hη'η : η' < η) (hη1 : η < 1) {g : ℝ × ℝ → W}
    (hgs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1))
    (hgη : ∀ q ∈ Icc η' η ×ˢ Icc (-1 : ℝ) 1, g q = endGerm (a j) e q)
    (hg0 : ∀ t ∈ Icc (-1 : ℝ) 1, g (0, t) = endGerm (a j) e (0, t))
    (hgimm : ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I g (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1) q))
    (hginj : InjOn g (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1))
    (hgbd : ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1,
      g q ∈ N ∧ (g q ∈ regionBoundary I N ↔ q.1 = 0))
    (hgL : ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1, g q ∈ bandSet b ∪ arcSet a →
      g q ∈ endGerm (a j) e '' (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1)) :
    IsRelLinkParam I N ξ b (Function.update a j (replaceEnd (a j) e η g)) := by
  classical
  -- the new rectangle has the two end lines of the old one
  have hline : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 →
      replaceEnd (a j) e η g p = a j p := by
    intro p hp' hpe
    rw [replaceEnd]
    split_ifs with h
    · have h1 : endFlip e p = (0, (endFlip e p).2) :=
        Prod.ext (((endFlip_fst_eq_iff e p).2 hpe).resolve_right (h.trans_lt hη1).ne) rfl
      rw [h1, hg0 _ (endFlip_mem hp').2, ← h1, endGerm_apply, endFlip_endFlip]
    · rfl
  have hupd : ∀ j', ∀ t ∈ Icc (-1 : ℝ) 1,
      Function.update a j (replaceEnd (a j) e η g) j' (0, t) = a j' (0, t) ∧
        Function.update a j (replaceEnd (a j) e η g) j' (1, t) = a j' (1, t) := by
    intro j' t ht
    by_cases hj' : j' = j
    · subst hj'
      rw [Function.update_self]
      exact ⟨hline (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩ (Or.inl rfl),
        hline (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht⟩ (Or.inr rfl)⟩
    · rw [Function.update_of_ne hj']
      exact ⟨rfl, rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine hp.isRelLinkParam_update_replaceEnd_of_ends j e hη'η hη1 hgs hgη hgimm hginj hgbd hgL
    (fun j' => ?_) fun i => ?_
  · obtain ⟨i, i', h⟩ := hp.2.2.2.2.2.2.2.1 j'
    exact ⟨i, i', fun t ht => ⟨(hupd j' t ht).1.trans (h t ht).1, (hupd j' t ht).2.trans (h t ht).2⟩⟩
  · obtain ⟨j', h⟩ := hp.2.2.2.2.2.2.2.2 i
    exact ⟨j', h.imp (hupd j' 0 h0).1.trans (hupd j' 0 h0).2.trans⟩

/-- **A family of replacements of the end of a rectangle.**  Let `(b, a)` parametrise a relative
framed link in the region `N` and let `X v` be maps of the rectangle `[0, η] × [-1, 1]`,
`η < 1`, smooth jointly in the time `v` and the point, which at all times are the end `e` of
the rectangle `a j` at the depths from `η'` on, for some `η' < η`, and which at the times of
`[0, 1]` are as in `Skein.IsRelLinkParam.isRelLinkParam_update_replaceEnd`: embedded surfaces in
`N` which meet the boundary of `N` exactly in their side of depth `0`, where they are the end
of `a j`, and which meet the link only in the end of `a j` to the depth `η`.  Then the bands,
with the end `e` of `a j` replaced by `X v`, are a family of relative framed links. -/
theorem IsRelLinkParam.isRelFamily_update_replaceEnd (hp : IsRelLinkParam I N ξ b a)
    (j : Fin m) (e : Bool) {η η' : ℝ} (hη'η : η' < η) (hη1 : η < 1) {X : ℝ → ℝ × ℝ → W}
    (hXs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => X q.1 q.2)
      (univ ×ˢ (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1)))
    (hXη : ∀ v, ∀ q ∈ Icc η' η ×ˢ Icc (-1 : ℝ) 1, X v q = endGerm (a j) e q)
    (hX0 : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, X v (0, t) = endGerm (a j) e (0, t))
    (hXimm : ∀ v ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (X v) (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1) q))
    (hXinj : ∀ v ∈ Icc (0 : ℝ) 1, InjOn (X v) (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1))
    (hXbd : ∀ v ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1,
      X v q ∈ N ∧ (X v q ∈ regionBoundary I N ↔ q.1 = 0))
    (hXL : ∀ v ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1,
      X v q ∈ bandSet b ∪ arcSet a →
        X v q ∈ endGerm (a j) e '' (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1)) :
    IsRelFamily I N ξ (fun _ => b) fun v => Function.update a j (replaceEnd (a j) e η (X v)) := by
  classical
  have hslice : ∀ v : ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (X v) (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1) := by
    intro v
    have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((v, q) : ℝ × ℝ × ℝ) :=
      contDiff_const.prodMk contDiff_id
    exact hXs.comp hc.contMDiff.contMDiffOn fun q hq => ⟨mem_univ _, hq⟩
  -- the family of the new rectangles, read from the end, is smooth
  have hfam : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun x : ℝ × ℝ × ℝ => endGerm (replaceEnd (a j) e η (X x.1)) e x.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    have hσ : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => endFlip e x.2 :=
      (contDiff_endFlip e).comp contDiff_snd
    refine KRel.contMDiffOn_of_eqOn_cover (U := {x : ℝ × ℝ × ℝ | x.2.1 < η})
      (V := {x : ℝ × ℝ × ℝ | η' < x.2.1}) (f := fun x : ℝ × ℝ × ℝ => X x.1 x.2)
      (g := fun x : ℝ × ℝ × ℝ => a j (endFlip e x.2))
      (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const)
      (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)) (fun x _ => ?_)
      (hXs.mono fun x hx => ?_)
      (((hp.2.2.1 j).comp hσ.contMDiff.contMDiffOn fun x hx => ?_).mono inter_subset_left)
      (fun x hx => endGerm_replaceEnd_of_le _ _ _ (le_of_lt hx.2)) (fun x hx => ?_)
    · rcases lt_or_ge x.2.1 η with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (hη'η.trans_le h1)
    · exact ⟨mem_univ _, ⟨hx.1.2.1.1, le_of_lt hx.2⟩, hx.1.2.2⟩
    · exact endFlip_mem hx.2
    · rw [← endGerm_apply (a j) e x.2]
      rcases le_or_gt x.2.1 η with h1 | h1
      · rw [endGerm_replaceEnd_of_le _ _ _ h1]
        exact hXη x.1 x.2 ⟨⟨le_of_lt hx.2, h1⟩, hx.1.2.2⟩
      · exact endGerm_replaceEnd_of_lt _ _ _ h1
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => ((x.1, endFlip e x.2) : ℝ × ℝ × ℝ) :=
    contDiff_fst.prodMk ((contDiff_endFlip e).comp contDiff_snd)
  have hconst := hp.isRelFamily_const
  refine ⟨hconst.1, fun j' => ?_, fun v hv => ?_⟩
  · by_cases hj' : j' = j
    · subst hj'
      have h1 := hfam.comp hc.contMDiff.contMDiffOn
        (s := univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
        fun x hx => ⟨mem_univ _, endFlip_mem hx.2⟩
      refine h1.congr fun x _ => ?_
      simp only [Function.update_self, Function.comp_apply, endGerm_eq_comp_endFlip,
        endFlip_endFlip]
    · refine (hconst.2.1 j').congr fun x _ => ?_
      simp only [Function.update_of_ne hj']
  · exact hp.isRelLinkParam_update_replaceEnd j e hη'η hη1 (hslice v) (hXη v) (hX0 v hv)
      (hXimm v hv) (hXinj v hv) (hXbd v hv) (hXL v hv)

end Skein
