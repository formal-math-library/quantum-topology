import Canon.Lemmas.Links5.Proofs.SliceWord.Strands

/-!
# Paths on the strands of a chart

## Main statements

* `Links5.SliceWord.exists_strand`: a path that stays on the strands of a chart and does not branch
  stays on one strand.
-/

noncomputable section

open Set

namespace Links5.SliceWord

universe u v

open Canon.Skein.RibbonLevel

variable {κ : Type u}

/-- A path that stays on the strands of a chart and does not branch stays on one strand. -/
theorem exists_strand {C : Chart κ} (hG : C.IsGraphs) {f : ℝ → Point} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hcov : ∀ y ∈ Icc a b, ∃ i, y ∈ Icc (C.lo i) (C.hi i) ∧ C.place i y = f y)
    (hap : ∀ y ∈ Ioo a b, ∀ i j, y ∈ Icc (C.lo i) (C.hi i) → y ∈ Icc (C.lo j) (C.hi j) →
      C.place i y = f y → C.place j y = f y →
        i = j ∨ y = C.lo i ∧ y = C.lo j ∨ y = C.hi i ∧ y = C.hi j) :
    ∃ i, C.lo i ≤ a ∧ b ≤ C.hi i ∧ ∀ y ∈ Icc a b, C.place i y = f y := by
  set T : Fin C.size → Set ℝ := fun i =>
    (Icc a b ∩ Icc (C.lo i) (C.hi i)) ∩ (fun y => C.place i y - f y) ⁻¹' {0}
  have hT : ∀ i, IsClosed (T i) := fun i =>
    (((hG i).2.1.mono inter_subset_right).sub
      (hf.mono inter_subset_left)).preimage_isClosed_of_isClosed
      (isClosed_Icc.inter isClosed_Icc) isClosed_singleton
  have memT : ∀ {i y}, y ∈ T i ↔ (y ∈ Icc a b ∧ y ∈ Icc (C.lo i) (C.hi i)) ∧ C.place i y = f y :=
    fun {i y} => by simp [T, sub_eq_zero]
  have hcov' : ∀ y ∈ Icc a b, ∃ i, y ∈ T i := fun y hy => by
    obtain ⟨i, hi, he⟩ := hcov y hy
    exact ⟨i, memT.2 ⟨⟨hy, hi⟩, he⟩⟩
  have side : ∀ {y} {s : Set ℝ}, s ⊆ Icc a b → y ∈ closure s → ∃ i, y ∈ T i ∧ (T i ∩ s).Nonempty :=
    fun {y s} hs hy => by
      have : s ⊆ ⋃ i, T i ∩ s := fun z hz => by
        obtain ⟨i, hi⟩ := hcov' z (hs hz)
        exact mem_iUnion.2 ⟨i, hi, hz⟩
      have := closure_mono this hy
      rw [closure_iUnion_of_finite, mem_iUnion] at this
      obtain ⟨i, hi⟩ := this
      exact ⟨i, (hT i).closure_subset_iff.2 inter_subset_left hi,
        closure_nonempty_iff.1 ⟨y, hi⟩⟩
  have inner : ∀ y ∈ Ioo a b, ∃ i, y ∈ T i ∧ C.lo i < y ∧ y < C.hi i := fun y hy => by
    obtain ⟨i, hi, z, hz, hzy⟩ := side (y := y) (s := Ioo a y)
      (fun z hz => ⟨hz.1.le, hz.2.le.trans hy.2.le⟩) (by
        rw [closure_Ioo hy.1.ne]; exact ⟨hy.1.le, le_rfl⟩)
    obtain ⟨j, hj, w, hw, hwy⟩ := side (y := y) (s := Ioo y b)
      (fun z hz => ⟨hy.1.le.trans hz.1.le, hz.2.le⟩) (by
        rw [closure_Ioo hy.2.ne]; exact ⟨le_rfl, hy.2.le⟩)
    rw [memT] at hi hj hz hw
    have h₁ : C.lo i < y := hz.1.2.1.trans_lt hzy.2
    have h₂ : y < C.hi j := hwy.1.trans_le hw.1.2.2
    rcases hap y hy i j hi.1.2 hj.1.2 hi.2 hj.2 with rfl | ⟨h, -⟩ | ⟨-, h⟩
    exacts [⟨i, memT.2 hi, h₁, h₂⟩, absurd h h₁.ne', absurd h h₂.ne]
  have uniq : ∀ y ∈ Ioo a b, ∀ i j, y ∈ T i → y ∈ T j → i = j := fun y hy i j hi hj => by
    obtain ⟨k, hk, h₁, h₂⟩ := inner y hy
    rw [memT] at hi hj hk
    have key : ∀ i, (y ∈ Icc a b ∧ y ∈ Icc (C.lo i) (C.hi i)) ∧ C.place i y = f y → i = k :=
      fun i hi => by
        rcases hap y hy i k hi.1.2 hk.1.2 hi.2 hk.2 with h | ⟨-, h⟩ | ⟨-, h⟩
        exacts [h, absurd h h₁.ne', absurd h h₂.ne]
    exact (key i hi).trans (key j hj).symm
  obtain ⟨y₀, hy₀⟩ := nonempty_Ioo.2 hab
  obtain ⟨i, hi, -⟩ := inner y₀ hy₀
  have hsub : Ioo a b ⊆ T i := fun y hy => by
    by_contra hne
    obtain ⟨j, hj⟩ := hcov' y (Ioo_subset_Icc_self hy)
    obtain ⟨z, hz, hzi, hzj⟩ := isPreconnected_closed_iff.1 isPreconnected_Ioo (T i)
      (⋃ j : {j // j ≠ i}, T j.1) (hT i) (isClosed_iUnion_of_finite fun j => hT j.1)
      (fun z hz => by
        obtain ⟨j, hj⟩ := hcov' z (Ioo_subset_Icc_self hz)
        by_cases e : j = i
        · exact .inl (e ▸ hj)
        · exact .inr (mem_iUnion.2 ⟨⟨j, e⟩, hj⟩)) ⟨y₀, hy₀, hi⟩
      ⟨y, hy, mem_iUnion.2 ⟨⟨j, fun e => hne (e ▸ hj)⟩, hj⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hzj
    exact j.2 (uniq z hz _ _ hj hzi)
  have hsub' : Icc a b ⊆ T i := by
    rw [← closure_Ioo hab.ne]
    exact (hT i).closure_subset_iff.2 hsub
  exact ⟨i, (memT.1 (hsub' (left_mem_Icc.2 hab.le))).1.2.1,
    (memT.1 (hsub' (right_mem_Icc.2 hab.le))).1.2.2, fun y hy => (memT.1 (hsub' hy)).2⟩

end Links5.SliceWord
