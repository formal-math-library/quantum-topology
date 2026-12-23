/-
A point of a contour whose two sides are identified with each other.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.ContourGerm

/-!
# A point whose sides are identified with each other

Such a point is a strict local maximum, or it is the only zero of its circle.

* `Surface.TreeLine.IsSucc.turn`: on the line.
* `Surface.Contour.IsNext.turn`: on the arcs.
-/

noncomputable section

open Set Filter Topology

namespace Surface

namespace TreeLine

variable {T : TreeLine}

/-- Sides identified with each other after a period: a maximum, or a lone zero. -/
theorem IsSucc.turn {a b : ℝ} (h : T.IsSucc a b) (hper : Function.Periodic T.f (b - a)) :
    (b = a ∧ IsLocalMax T.f a) ∨ (a < b ∧ T.f a = 0 ∧ ∀ u ∈ Ioo a b, T.f u ≠ 0) := by
  obtain ⟨ε, hε, s, hs, hr⟩ := T.slope_right a
  obtain ⟨ε', hε', s', hs', hl⟩ := T.slope_left a
  obtain ⟨z, hz⟩ := T.exists_zero
  have nozero : ∀ {u : ℝ}, T.f u = 0 →
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), u ∈ uIcc (a + δ) (b - δ)) → False := by
    intro u hu hmem
    obtain ⟨δ, ⟨hlr, hmem⟩, hδ⟩ := ((h.and hmem).and (Ioo_mem_nhdsGT hε)).exists
    obtain ⟨δ', ⟨hlr', hmem'⟩, hδ'⟩ :=
      ((h.and ‹∀ᶠ δ in 𝓝[>] (0 : ℝ), u ∈ uIcc (a + δ) (b - δ)›).and
        (Ioo_mem_nhdsGT hδ.1)).exists
    have e1 : T.f (a + δ) = 0 := le_antisymm (hu ▸ hlr.2 u hmem) (T.nonneg _)
    have e2 : T.f (a + δ') = 0 := le_antisymm (hu ▸ hlr'.2 u hmem') (T.nonneg _)
    rw [hr δ ⟨hδ.1.le, hδ.2.le⟩] at e1
    rw [hr δ' ⟨hδ'.1.le, by linarith [hδ.2, hδ'.2]⟩] at e2
    rcases hs with rfl | rfl <;> linarith [hδ'.2]
  rcases lt_trichotomy b a with hba | hba | hba
  · exfalso
    obtain ⟨z', hz', he⟩ := (Function.Periodic.neg hper).exists_mem_Ico (by linarith) z b
    refine nozero (u := z') (he ▸ hz) ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ : 0 < δ := hδ
    exact Icc_subset_uIcc' ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  · subst hba
    refine Or.inl ⟨rfl, ?_⟩
    obtain ⟨δ, hlr, hδ⟩ := (h.and (Ioo_mem_nhdsGT (lt_min hε hε'))).exists
    have hm := hlr.2 b (Icc_subset_uIcc' ⟨by linarith [hδ.1], by linarith [hδ.1]⟩)
    have e := hlr.1
    have d1 : δ ≤ ε := hδ.2.le.trans (min_le_left _ _)
    have d2 : δ ≤ ε' := hδ.2.le.trans (min_le_right _ _)
    rw [hr δ ⟨hδ.1.le, d1⟩] at hm e
    rw [hl δ ⟨hδ.1.le, d2⟩] at e
    obtain ⟨rfl, rfl⟩ : s = -1 ∧ s' = -1 := by
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | (exfalso; linarith [hδ.1])
    filter_upwards [Ioo_mem_nhds (show b - ε' < b by linarith) (show b < b + ε by linarith)]
      with y hy
    rcases le_total b y with hay | hay
    · have := hr (y - b) ⟨sub_nonneg.2 hay, by linarith [hy.2]⟩
      rw [add_sub_cancel] at this
      linarith
    · have := hl (b - y) ⟨sub_nonneg.2 hay, by linarith [hy.1]⟩
      rw [sub_sub_cancel] at this
      linarith
  · have hin : ∀ u ∈ Ioo a b, T.f u ≠ 0 := fun u hu hu0 => nozero hu0 (by
      filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 hu.1) (sub_pos.2 hu.2))] with δ hδ
      exact Icc_subset_uIcc
        ⟨by linarith [hδ.2.trans_le (min_le_left _ _)],
          by linarith [hδ.2.trans_le (min_le_right _ _)]⟩)
    refine Or.inr ⟨hba, ?_, hin⟩
    obtain ⟨y, hy, he⟩ := hper.exists_mem_Ico (sub_pos.2 hba) z a
    rcases hy.1.eq_or_lt with e | e
    · rw [e, ← he, hz]
    · exact absurd (he ▸ hz) (hin y ⟨e, by linarith [hy.2]⟩)

end TreeLine

namespace Contour

variable {D : Type} {π : Equiv.Perm D} {ℓ : D → ℝ} {c : Contour π ℓ}

theorem arcSum_mul_of_fixed {d : D} {m : ℕ} (hm : (π ^ m) d = d) (j : ℕ) :
    arcSum π ℓ d (j * m) = j * arcSum π ℓ d m := by
  induction j with
  | zero => simp [arcSum]
  | succ j ih =>
    rw [Nat.succ_mul, add_comm, arcSum_add, hm, ih]
    push_cast
    ring

theorem periodic_height_of_fixed {d : D} {m : ℕ} (hm : (π ^ m) d = d) :
    Function.Periodic (c.height d) (arcSum π ℓ d m) := fun x => by
  rw [add_comm, ← c.height_pow, hm]

variable [Finite D] (hℓ : ∀ d, 0 < ℓ d)

include hℓ in
/-- A point whose sides are identified with each other is a maximum or the lone zero of a period
that is a whole number of turns of its circle. -/
theorem IsNext.turn {a b : D × ℝ} (h : c.IsNext a b) (hab : b = a ∨ IsEnd π ℓ b a) :
    IsLocalMax (c.height a.1) a.2 ∨ ∃ (n : ℕ) (k : ℤ), (π ^ n) a.1 = a.1 ∧
      0 < arcSum π ℓ a.1 n + k * linePeriod π ℓ a.1 ∧ c.height a.1 a.2 = 0 ∧
      ∀ u ∈ Ioo a.2 (a.2 + (arcSum π ℓ a.1 n + k * linePeriod π ℓ a.1)),
        c.height a.1 u ≠ 0 := by
  obtain ⟨ha, -⟩ := h.mem
  obtain ⟨m, j, t, ht, hy⟩ := exists_lift' (π := π) hℓ a.1 ((c.line hℓ a.1).succ a.2)
  have hb : LiesAt π ℓ a.1 ((c.line hℓ a.1).succ a.2) ((π ^ m) a.1, t) :=
    ⟨m, j, rfl, Ioc_subset_Icc_self ht, hy.symm⟩
  obtain rfl := h.right_unique (isNext_of_isSucc hℓ (liesAt_self (π := π)
    (Ico_subset_Icc_self ha)) ha.2 hb ht.1 ((c.line hℓ a.1).isSucc_succ _))
  obtain ⟨n, hn, hsum⟩ : ∃ n, (π ^ n) a.1 = a.1 ∧
      arcSum π ℓ a.1 n = arcSum π ℓ a.1 m + t - a.2 := by
    rcases hab with e | ⟨e, e'⟩
    · refine ⟨m, congrArg Prod.fst e, ?_⟩
      rw [show t = a.2 from congrArg Prod.snd e]
      ring
    · refine ⟨m + 1, ?_, ?_⟩
      · rw [pow_succ', Equiv.Perm.mul_apply]
        exact (congrArg Prod.fst e').symm
      · rw [arcSum_succ, show a.2 = 0 from congrArg Prod.snd e', sub_zero]
        exact congrArg _ e.symm
  have hL : (c.line hℓ a.1).succ a.2 - a.2 =
      arcSum π ℓ a.1 n + j * linePeriod π ℓ a.1 := by
    rw [hy, hsum]
    ring
  rcases ((c.line hℓ a.1).isSucc_succ a.2).turn (hL ▸
    (periodic_height_of_fixed (c := c) hn).add_period
      ((c.periodic_height a.1).int_mul j)) with ⟨-, hmax⟩ | ⟨hlt, hz, hin⟩
  · exact Or.inl hmax
  · refine Or.inr ⟨n, j, hn, by linarith, hz, fun u hu => hin u ⟨hu.1, ?_⟩⟩
    linarith [hu.2]

end Contour

end Surface

end
