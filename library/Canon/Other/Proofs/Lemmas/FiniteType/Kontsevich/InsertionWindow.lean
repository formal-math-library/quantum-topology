import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionBand

/-!
# A zigzag in a given window

If the strand of an insertion lies in a translate of a window, the new height may be put into
that window: the curves stay Morse and get exactly two more critical points there.
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.Kontsevich

variable {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n}

namespace InsertionData

variable (D : InsertionData γ i)

/-- A window around the strand takes the new height, which has two more critical points in it. -/
theorem newHeight_in_window {A B : ℝ} {J : Set ℝ} (hW : IsWindow γ i A B J) {k : ℤ}
    (hA : A + k < D.s₀ - D.ρ) (hB : D.s₀ + D.ρ < B + k) :
    IsWindowHeight γ i A B J D.newHeight ∧ IsMorseCurves (replaceHeight γ i D.newHeight) ∧
      {s ∈ Icc A B | deriv D.newHeight s = 0}.ncard =
        2 + {s ∈ Icc A B | deriv (height ∘ γ i) s = 0}.ncard := by
  obtain ⟨a, b, ha, ha', hb', hb, hch, hFa, hFb⟩ :=
    D.exists_interval (k := 1) ⟨one_pos, by norm_num⟩
  have hchar : ∀ s, |s - D.s₀| ≤ D.ρ → (|D.offset i s| ≤ D.δ ↔ s ∈ Icc a b) := fun s hs => by
    simpa using (hch s hs).1
  have hshift : ∀ s, height (γ i (s - k)) = height (γ i s) := fun s => by
    have := (D.morse.periodic i).sub_int_mul_eq (x := s) k
    rw [mul_one] at this
    rw [this]
  have hend : ∀ s ∈ Icc a b, height (γ i s) ∈ J := fun s hs => by
    rw [← hshift]
    exact hW.mem _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hJ : Icc (height (γ i D.s₀) - D.δ) (height (γ i D.s₀) + D.δ) ⊆ J := by
    have h1 := hend a (left_mem_Icc.2 (by linarith))
    have h2 := hend b (right_mem_Icc.2 (by linarith))
    simp only [offset, one_mul] at hFa hFb
    rcases D.sign with e | e <;> rw [e] at hFa hFb
    · rw [show height (γ i a) = height (γ i D.s₀) - D.δ by linarith] at h1
      rw [show height (γ i b) = height (γ i D.s₀) + D.δ by linarith] at h2
      exact hW.convex.ordConnected.out h1 h2
    · rw [show height (γ i a) = height (γ i D.s₀) + D.δ by linarith] at h1
      rw [show height (γ i b) = height (γ i D.s₀) - D.δ by linarith] at h2
      exact hW.convex.ordConnected.out h2 h1
  refine ⟨D.isWindowHeight_newHeight rfl hchar (by linarith) (by linarith) hJ hW.mem,
    (D.deformation_zigzagCurves ⟨one_pos, le_rfl⟩).left, ?_⟩
  have hsmall : IsWindowHeight γ i a b univ D.newHeight :=
    D.isWindowHeight_newHeight rfl hchar (k := 0) (by simp) (by simp) (subset_univ _)
      fun _ _ => mem_univ _
  have hab : b < a + 1 := by linarith [D.mem.1, D.mem.2]
  have hdper : ∀ {f : ℝ → ℝ}, Periodic f 1 → ∀ (l : ℤ) s, deriv f (s + l) = deriv f s :=
    fun {f} hf l s => by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · s) (funext fun x => by simpa using hf.int_mul l x)
  have hperh : Periodic (height ∘ γ i) 1 := fun s => congrArg height (D.morse.periodic i s)
  have hout : ∀ s ∈ Icc A B, s + k ∉ Icc a b →
      deriv D.newHeight s = deriv (height ∘ γ i) s := fun s hs hn => by
    rw [mem_Icc, not_and_or, not_le, not_le] at hn
    obtain ⟨l, hl⟩ : ∃ l : ℤ, s + l ∈ Icc b (a + 1) := by
      rcases hn with hn | hn
      · exact ⟨k + 1, by push_cast; constructor <;> linarith [hs.1, hs.2, hW.lt_add_one]⟩
      · exact ⟨k, by constructor <;> linarith [hs.1, hs.2, hW.lt_add_one]⟩
    rw [← hdper D.contDiff_newHeight.2 l s, ← hdper hperh l s]
    exact hsmall.deriv_eq D.morse.toIsLinkCurves hab hl
  have hin : ∀ s : ℝ, s + k ∈ Icc a b → deriv (height ∘ γ i) s ≠ 0 := fun s hs h0 => by
    rw [← hdper hperh k s] at h0
    have := D.slope (s + k) (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    simp [h0] at this
  obtain ⟨hcard, -⟩ := D.critical_newHeight ha hb hchar
  have hset : {s ∈ Icc A B | deriv D.newHeight s = 0} =
      (fun x => x - (k : ℝ)) '' {s ∈ Icc a b | deriv D.newHeight s = 0} ∪
        {s ∈ Icc A B | deriv (height ∘ γ i) s = 0} := by
    ext s
    constructor
    · rintro ⟨hs, h0⟩
      by_cases hk : s + k ∈ Icc a b
      · exact .inl ⟨s + k, ⟨hk, by rw [hdper D.contDiff_newHeight.2]; exact h0⟩, by simp⟩
      · exact .inr ⟨hs, by rw [← hout s hs hk]; exact h0⟩
    · rintro (⟨x, ⟨hx, h0⟩, rfl⟩ | ⟨hs, h0⟩)
      · refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
        rw [← hdper D.contDiff_newHeight.2 k, sub_add_cancel]
        exact h0
      · exact ⟨hs, by rw [hout s hs fun h => hin s h h0]; exact h0⟩
  have hfin : {s ∈ Icc A B | deriv (height ∘ γ i) s = 0}.Finite :=
    finite_zeros ((contDiff_infty_iff_deriv.1 (D.contDiff_height_comp i)).2.differentiable
        (by simp))
      fun s _ => D.morse.morse i s
  have hfin' : {s ∈ Icc a b | deriv D.newHeight s = 0}.Finite :=
    finite_of_ncard_pos (by rw [hcard]; norm_num)
  rw [hset, ncard_union_eq ?_ (hfin'.image _) hfin,
    ncard_image_of_injective _ sub_left_injective, hcard]
  refine disjoint_left.2 ?_
  rintro _ ⟨x, ⟨hx, -⟩, rfl⟩ ⟨-, h0⟩
  exact hin (x - k) (by rwa [sub_add_cancel]) h0

end InsertionData

end Canon.Kontsevich
