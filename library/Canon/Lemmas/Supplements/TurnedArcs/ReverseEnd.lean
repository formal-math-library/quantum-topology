/-
A relative framed link with one of its framed points reversed.
-/
import Canon.Lemmas.Skein.Relative.ReplaceEnd

/-!
# Reversing a framed point

Replace an end of a rectangle of a relative framed link by an embedded rectangle which arrives at
the framed point the other way round.  The result is a relative framed link for the framed points
in which this one is run through backwards.

## Main results

* `Supplements.TurnedArcs.isRelLinkParam_update_replaceEnd_reverse`: the bands with the new end
  parametrise such a relative framed link.
-/

open scoped Manifold ContDiff Topology
open Set Skein

noncomputable section

namespace Supplements.TurnedArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **Reversing a framed point.**  Let the end `e` of the rectangle `a j` of a parametrised
relative framed link be the framed point `ξ i`.  Let `g` be a map of the rectangle
`[0, η] × [-1, 1]`, `0 ≤ η < 1`, which is smooth, immersed and injective there, lies in `N` and
meets the boundary of `N` exactly in its side of depth `0`, where it is the end of `a j` run
through backwards; which is the end of `a j` at the depths from `η'` on, for some `η' < η`; and
which meets the link only in the end of `a j` to the depth `η`.  Then the bands, with the end `e`
of `a j` replaced by `g` to the depth `η`, parametrise a relative framed link for the framed
points in which `ξ i` is run through backwards. -/
theorem isRelLinkParam_update_replaceEnd_reverse (hp : IsRelLinkParam I N ξ b a) (j : Fin m)
    (e : Bool) {η η' : ℝ} (hη : 0 ≤ η) (hη'η : η' < η) (hη1 : η < 1) {g : ℝ × ℝ → W}
    (hgs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1))
    (hgη : ∀ q ∈ Icc η' η ×ˢ Icc (-1 : ℝ) 1, g q = endGerm (a j) e q)
    (hg0 : ∀ t ∈ Icc (-1 : ℝ) 1, g (0, t) = endGerm (a j) e (0, -t))
    (hgimm : ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I g (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1) q))
    (hginj : InjOn g (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1))
    (hgbd : ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1,
      g q ∈ N ∧ (g q ∈ regionBoundary I N ↔ q.1 = 0))
    (hgL : ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1, g q ∈ bandSet b ∪ arcSet a →
      g q ∈ endGerm (a j) e '' (Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1)) {i : Fin k}
    (hi : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) :
    IsRelLinkParam I N (Function.update ξ i fun t => ξ i (-t)) b
      (Function.update a j (replaceEnd (a j) e η g)) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hr0 : ((0, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨le_rfl, zero_le_one⟩, h0⟩
  have hr1 : ((1, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨zero_le_one, le_rfl⟩, h0⟩
  -- the new rectangle to the depth `η` and beyond it
  have hle : ∀ p : ℝ × ℝ, (endFlip e p).1 ≤ η → replaceEnd (a j) e η g p = g (endFlip e p) :=
    fun p h => by rw [replaceEnd, if_pos h]
  have hlt : ∀ p : ℝ × ℝ, η < (endFlip e p).1 → replaceEnd (a j) e η g p = a j p :=
    fun p h => by rw [replaceEnd, if_neg (not_le.2 h)]
  -- a point which is the middle of the framed point `ξ i` is the middle of the end of `a j`
  have hmid : ∀ j', ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j' p = ξ i 0 →
      j = j' ∧ endFlip e (0, 0) = p :=
    fun j' p hp' h => hp.eq_of_endGerm_eq hr0 hp' ((hi 0 h0).trans h.symm)
  have hne : ∀ i', i' ≠ i → (Function.update ξ i fun t => ξ i (-t)) i' = ξ i' :=
    fun i' hi' => Function.update_of_ne hi' _ _
  refine hp.isRelLinkParam_update_replaceEnd_of_ends j e hη'η hη1 hgs hgη hgimm hginj hgbd hgL
    (fun j' => ?_) fun i' => ?_
  · obtain ⟨i₁, i₂, h⟩ := hp.2.2.2.2.2.2.2.1 j'
    have hm1 : i₁ = i → j = j' ∧ endFlip e (0, 0) = (0, 0) := by
      rintro rfl
      exact hmid j' _ hr0 (by rw [(h 0 h0).1, neg_zero])
    have hm2 : i₂ = i → j = j' ∧ endFlip e (0, 0) = (1, 0) := by
      rintro rfl
      exact hmid j' _ hr1 (h 0 h0).2
    by_cases hj' : j' = j
    · subst hj'
      rw [Function.update_self]
      cases e
      · have hi₂ : i₂ ≠ i := fun h1 => zero_ne_one (congrArg Prod.fst (hm2 h1).2)
        refine ⟨i, i₂, fun t ht => ⟨?_, ?_⟩⟩
        · rw [hle (0, t) hη, Function.update_self]
          exact (hg0 (-t) (hneg t ht)).trans (hi _ (hneg _ (hneg t ht)))
        · rw [hlt (1, t) hη1, hne i₂ hi₂]
          exact (h t ht).2
      · have hi₁ : i₁ ≠ i := fun h1 => by
          have h2 := congrArg Prod.fst (hm1 h1).2
          change (1 : ℝ) - 0 = 0 at h2
          norm_num at h2
        refine ⟨i₁, i, fun t ht => ⟨?_, ?_⟩⟩
        · rw [hlt _ (by change η < 1 - 0; linarith), hne i₁ hi₁]
          exact (h t ht).1
        · have h1 : endFlip true (1, t) = (0, t) := Prod.ext (sub_self 1) rfl
          rw [hle _ (by rw [h1]; exact hη), h1, Function.update_self]
          exact (hg0 t ht).trans (hi _ (hneg t ht))
    · refine ⟨i₁, i₂, ?_⟩
      rw [Function.update_of_ne hj', hne i₁ fun h1 => hj' (hm1 h1).1.symm,
        hne i₂ fun h1 => hj' (hm2 h1).1.symm]
      exact h
  · -- the middles of the ends and of the framed points are the old ones
    have hend : ∀ j', ∀ s : ℝ, s = 0 ∨ s = 1 →
        Function.update a j (replaceEnd (a j) e η g) j' (s, 0) = a j' (s, 0) := by
      intro j' s hs
      by_cases hj' : j' = j
      · subst hj'
        rw [Function.update_self]
        rcases le_or_gt (endFlip e (s, 0)).1 η with h1 | h1
        · have h2 : endFlip e (s, 0) = (0, 0) :=
            Prod.ext (((endFlip_fst_eq_iff e (s, 0)).2 hs).resolve_right (h1.trans_lt hη1).ne)
              (by cases e; exacts [neg_zero, rfl])
          rw [hle _ h1, h2, hg0 0 h0, neg_zero, ← h2, endGerm_apply, endFlip_endFlip]
        · exact hlt _ h1
      · rw [Function.update_of_ne hj']
    have hi' : (Function.update ξ i fun t => ξ i (-t)) i' 0 = ξ i' 0 := by
      by_cases h1 : i' = i
      · subst h1
        rw [Function.update_self, neg_zero]
      · rw [hne i' h1]
    obtain ⟨j', h⟩ := hp.2.2.2.2.2.2.2.2 i'
    refine ⟨j', ?_⟩
    rw [hend j' 0 (Or.inl rfl), hend j' 1 (Or.inr rfl), hi']
    exact h

end Supplements.TurnedArcs
