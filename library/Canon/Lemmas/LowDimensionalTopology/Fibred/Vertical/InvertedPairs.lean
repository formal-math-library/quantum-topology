/-
No product of two odd involutions of a vertical vertex is kept up to inversion.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Standard

/-!
# Pairs of reflections and normal cyclic subgroups

A reflection that differs from the first and the last letter of a word lengthens it by
conjugation.  So in a mirror group with three letters over
a torsion-free base the product of two odd involutions is kept up to inversion by all only if it
is trivial.  A vertical vertex with a reflection has three letters.

## Main results

* `LowDimensionalTopology.MirrorGroup.eq_one_of_normalized_of_letters`.
* `LowDimensionalTopology.Fibred.IsVerticalShape.eq_of_normalized_pair`.
-/

open LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.MirrorGroup

variable {G ι : Type*} [Group G] {H : ι → Subgroup G}

/-- **An element over the identity of the base that all reflections keep or invert is trivial**
when three reflections differ. -/
theorem eq_one_of_normalized_of_letters {a b c : Letter H} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {w : MirrorGroup H} (hw : toBase H w = 1)
    (hn : ∀ s, reflection H s * w * reflection H s = w ∨
      reflection H s * w * reflection H s = w⁻¹) : w = 1 := by
  by_contra hne
  set l := word w with hldef
  have hl : IsReducedWord l := isReducedWord_word w
  have hv : wordVal H l = w := wordVal_word_of_toBase_eq_one hw
  have hl0 : l ≠ [] := fun e => hne (by rw [← hv, e, wordVal_nil])
  obtain ⟨s, hs1, hs2⟩ : ∃ s, s ≠ l.head hl0 ∧ s ≠ l.getLast hl0 := by
    by_cases ha : a ≠ l.head hl0 ∧ a ≠ l.getLast hl0
    · exact ⟨a, ha⟩
    by_cases hb : b ≠ l.head hl0 ∧ b ≠ l.getLast hl0
    · exact ⟨b, hb⟩
    exact ⟨c, by grind⟩
  have hred : IsReducedWord (s :: l ++ [s]) :=
    List.isChain_append.2 ⟨List.isChain_cons.2 ⟨fun y hy => by
        rw [List.head?_eq_some_head hl0] at hy
        cases hy
        exact hs1, hl⟩, List.isChain_singleton s, fun x hx y hy => by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast_cons hl0] at hx
      cases hx
      cases hy
      exact hs2.symm⟩
  have h1 := word_wordVal_mul_incl hred (1 : G)
  rw [wordVal_append, wordVal_cons, wordVal_cons, wordVal_nil, mul_one, map_one, mul_one, hv]
    at h1
  have hrev : word w⁻¹ = l.reverse := by
    have h2 := word_wordVal_mul_incl (l := l.reverse)
      (List.isChain_reverse.2 (hl.imp fun _ _ h => h.symm)) (1 : G)
    rwa [wordVal_reverse, hv, map_one, mul_one] at h2
  rcases hn s with e | e <;> rw [e] at h1
  · have := congrArg List.length (hldef.trans h1)
    simp at this
    omega
  · have := congrArg List.length (hrev.symm.trans h1)
    simp at this
    omega

/-- Two odd involutions with a product kept or inverted by all are equal. -/
theorem eq_of_normalized_pair (hG : ∀ g : G, IsOfFinOrder g → g = 1) {a b c : Letter H}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {r r' : MirrorGroup H} (hr : r * r = 1)
    (hr' : r' * r' = 1)
    (hn : ∀ x, x * (r * r') * x⁻¹ = r * r' ∨ x * (r * r') * x⁻¹ = (r * r')⁻¹) : r = r' := by
  have hb : ∀ {y : MirrorGroup H}, y * y = 1 → toBase H y = 1 := fun {y} hy =>
    hG _ (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [← map_pow, pow_two, hy, map_one]⟩)
  have h := eq_one_of_normalized_of_letters hab hac hbc (w := r * r')
    (by rw [map_mul, hb hr, hb hr', one_mul]) fun s => by
      simpa only [inv_eq_of_mul_eq_one_right (reflection_mul_self s)] using hn (reflection H s)
  calc r = r * (r' * r') := by rw [hr', mul_one]
    _ = r' := by rw [← mul_assoc, h, one_mul]

end LowDimensionalTopology.MirrorGroup

namespace LowDimensionalTopology.Fibred

open MirrorGroup (Letter reflection)

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {full : Fin n → Bool}
  {len : Fin n → ℕ}

/-- A vertical vertex with a reflection has three different letters. -/
theorem IsVerticalShape.exists_three_letters (h : IsVerticalShape ε g α β full len)
    (p : Σ j, Fin (len j)) :
    ∃ a b c : Letter (reflectionSubgroup ε g α β full len), a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rcases h.large_or_chained with hL | ⟨j, hj⟩
  · obtain ⟨y, hy⟩ : ∃ y : BorderedGroup ε g n α β,
        y * y ∉ reflectionSubgroup ε g α β full len p := by
      by_contra! hall
      obtain ⟨x, y, hxy⟩ := hL.exists_not_commute_sq (β := β)
      refine hxy ?_
      have hle : reflectionSubgroup ε g α β full len p ≤ peripheralSubgroup p.1 := by
        unfold reflectionSubgroup
        split
        · exact le_rfl
        · exact Subgroup.zpowers_le.2 (Subgroup.subset_closure (Or.inr rfl))
      obtain ⟨a₁, b₁, h₁⟩ := mem_peripheralSubgroup.1 (hle (hall x))
      obtain ⟨a₂, b₂, h₂⟩ := mem_peripheralSubgroup.1 (hle (hall y))
      have hc := commute_periph_fibre (ε := ε) (g := g) (α := α) (β := β) p.1
      rw [← h₁, ← h₂]
      exact Commute.mul_left
        (Commute.mul_right ((Commute.refl _).zpow_zpow _ _) (hc.zpow_zpow _ _))
        (Commute.mul_right (hc.symm.zpow_zpow _ _) ((Commute.refl _).zpow_zpow _ _))
    have key : ∀ u v : BorderedGroup ε g n α β,
        u⁻¹ * v ∉ reflectionSubgroup ε g α β full len p →
        (⟨p, (u : BorderedGroup ε g n α β ⧸ reflectionSubgroup ε g α β full len p)⟩ :
          Letter (reflectionSubgroup ε g α β full len)) ≠ ⟨p, (v : _ ⧸ _)⟩ := fun u v huv e =>
      huv (QuotientGroup.eq.1 (eq_of_heq (Sigma.mk.inj e).2))
    have hy1 : y ∉ reflectionSubgroup ε g α β full len p := fun hm => hy (mul_mem hm hm)
    exact ⟨_, _, _, key 1 y (by simpa using hy1), key 1 (y * y) (by simpa using hy),
      key y (y * y) (by simpa using hy1)⟩
  · have key : ∀ i l : ℤ, i ≠ l → |l - i| ≤ 2 →
        (chainRefl hj.2 i : VerticalGroup ε g α β full len) ≠ chainRefl hj.2 l := fun i l =>
      chainRefl_ne hj.2 hj.1 (h.periph_period hj)
    have k01 := key 0 1 (by omega) (by simp)
    have k02 := key 0 2 (by omega) (by simp)
    have k12 := key 1 2 (by omega) (by simp)
    rw [chainRefl_eq_reflection, chainRefl_eq_reflection] at k01 k02 k12
    exact ⟨_, _, _, fun e => k01 (congrArg _ e), fun e => k02 (congrArg _ e),
      fun e => k12 (congrArg _ e)⟩

/-- **Two odd involutions of a vertical vertex have a product kept up to inversion only if they
are equal.** -/
theorem IsVerticalShape.eq_of_normalized_pair (h : IsVerticalShape ε g α β full len)
    {s s' : VerticalGroup ε g α β full len} (hs : s * s = 1)
    (hodd : MirrorGroup.parity _ s ≠ 1) (hs' : s' * s' = 1)
    (hn : ∀ x, x * (s * s') * x⁻¹ = s * s' ∨ x * (s * s') * x⁻¹ = (s * s')⁻¹) : s = s' := by
  obtain ⟨p, -⟩ := MirrorGroup.exists_isConj_mirror_of_isOfFinOrder h.torsionFree
    (x := s) (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [pow_two, hs]⟩)
    (fun e => hodd (by rw [e, map_one]))
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h.exists_three_letters p
  exact MirrorGroup.eq_of_normalized_pair h.torsionFree hab hac hbc hs hs' hn

end LowDimensionalTopology.Fibred
