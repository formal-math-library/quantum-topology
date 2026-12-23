/-
Both waves are straight beside a part without returns.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ThinReturns
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ThinStraight

/-!
# Both waves are straight

Let no passage of a taut circle in the part `r` come back to its side between two gaps, and let a
passage back in the part `q` of multiplicity two make the pieces there wind. A return thin in `q`,
but not in `r` and level at neither unit level, is then a straight wave and crosses `r` at a level
that is no unit, so all pieces in `r` wind. By its word no return of the circle comes back in `q`.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.exists_hasLevel_of_not_thin`
* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.straight_of_thin`
-/

open Set Function List
open FreeGroup (of)

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}

/-- **A return that is not thin has a level that is no unit**, where it does not come back. -/
theorem IsReturn.exists_hasLevel_of_not_thin {a b : ℝ} {c : ℝ → ℂ}
    (h : F.IsReturn (fun t => (γ t : M)) a b c) {i : Fin 3} (hthin : ¬IsThinIn α β i c a b)
    (hback : ∀ j u w, stripPart j = i → a < u → u < w → w < b → F.IsPassage γ j u w c →
      (c u).re ≠ (c w).re) :
    ∃ k d, stripPart k = i ∧ HasLevel (F.crossingEnds γ k) d ∧ (α i + β i * d).natAbs ≠ 1 := by
  simp only [IsThinIn, not_forall] at hthin
  obtain ⟨k, hk, u, w, hau, huw, hwb, hin, x₁, x₂, hx₁, hx₂, e₁, e₂, hbig⟩ := hthin
  have hne : x₁ ≠ x₂ := by
    rintro rfl
    refine hback k u w hk hau huw hwb ⟨huw, h.continuousOn.mono (Icc_subset_Icc hau.le hwb.le),
      hin, fun t ht => (h.lift t ⟨hau.trans ht.1, ht.2.trans hwb⟩).2, ?_, ?_⟩ (e₁.trans e₂.symm)
    · rcases hx₁ with rfl | rfl
      exacts [.inl (by simpa using e₁), .inr (by simpa using e₁)]
    · rcases hx₁ with rfl | rfl
      exacts [.inl (by simpa using e₂), .inr (by simpa using e₂)]
  rw [not_le] at hbig
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
  · exact absurd rfl hne
  · refine ⟨k, _, hk, h.hasLevel_of_stretch hau huw hwb hin
      (.inl ⟨by simpa using e₁, by simpa using e₂, (add_sub_cancel _ _).symm⟩), fun g => ?_⟩
    rw [sub_zero, mul_one] at hbig
    rw [Int.abs_eq_natAbs, g] at hbig
    simp at hbig
  · refine ⟨k, _, hk, h.hasLevel_of_stretch hau huw hwb hin
      (.inr ⟨by simpa using e₁, by simpa using e₂, (add_sub_cancel _ _).symm⟩), fun g => ?_⟩
    rw [show α i * (0 - 1) + β i * (⌊(c w).im⌋ - ⌊(c u).im⌋) =
      -(α i + β i * (⌊(c u).im⌋ - ⌊(c w).im⌋)) by ring, abs_neg, Int.abs_eq_natAbs, g] at hbig
    simp at hbig
  · exact absurd rfl hne

variable [T2Space M] {q r : Fin 3} {W : Fin 3 → M → Circle} {G : Fin 3 → M → Circle × Circle}
  {R : Fin 3 → M → ℝ}

/-- **Both waves are straight.** -/
theorem IsTautCircle.straight_of_thin (hT : F.IsTautCircle γ)
    (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) (hq : q ≠ 0) (hr : r ≠ 0) (hqr : q ≠ r)
    (hM : ∀ i, i ≠ 0 → F.IsPartMap i (W i) (G i) (R i)) (hβq : β q = 2) (hβr : 2 ≤ β r)
    (hcr : IsCoprime (α r) (β r)) {e : ℤ} (he1 : α q + 2 * e = -1)
    (hA : ∀ j u w c, stripPart j = r → F.IsPassage γ j u w c → c u ∉ spots → c w ∉ spots →
      (c u).re ≠ (c w).re)
    (hZ : ∀ j u w c, stripPart j = q → F.IsPassage γ j u w c → c u ∉ spots → c w ∉ spots →
      (c u).re = (c w).re → ∀ a b n, F.IsPiece (fun t => (γ t : M)) q a b → b ≤ a + 1 →
        HasWinding (W q) (fun t => (γ t : M)) a b n → n ≠ 0)
    (horbit : ∀ (N : ℕ) (ν : ℕ → ℝ) (w : ℕ → ℤ), StrictMono ν → ν (2 * N) = ν 0 + 1 →
      (∀ p, (if Even p then q else r) ≠ 0 ∧
        F.IsPiece (fun t => (γ t : M)) (if Even p then q else r) (ν p) (ν (p + 1)) ∧
        HasWinding (W (if Even p then q else r)) (fun t => (γ t : M)) (ν p) (ν (p + 1)) (w p)) →
      ∃ φ : MulAut (FreeGroup (Fin 2)),
        (∃ n : ℤ, IsConj ((List.range (2 * N)).map fun p =>
            of (if (if Even p then q else r) = q then 0 else 1 : Fin 2) ^ w p).prod
          (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹))) ∨
        ∃ A B : ℤ, IsConj ((List.range (2 * N)).map fun p =>
            of (if (if Even p then q else r) = q then 0 else 1 : Fin 2) ^ w p).prod
          (φ (of 0 ^ A * of 1 ^ B)))
    {a b : ℝ} {c : ℝ → ℂ} (h : F.IsReturn (fun t => (γ t : M)) a b c) (hlen : b ≤ a + 1)
    (hthin : IsThinIn α β q c a b) (he : ¬IsLevelThrough e q c a b)
    (he' : ¬IsLevelThrough (e + 1) q c a b) (hbig : ¬IsThinIn α β r c a b) {k P α₀ : ℤ}
    (hP : 1 ≤ P) (hk : (c a).re = (k : ℝ) / 2) (hrise : c b = c a + (P + α₀ * Complex.I)) :
    (∃ a₁ b₁ s, F.IsStraightWave γ a a₁ b₁ b c k P α₀ s) ∧
      ∀ a' b' c', F.IsReturn (fun t => (γ t : M)) a' b' c' → ∀ u w, a' < u → u < w → w < b' →
        ∀ m : ℤ, (c' u).re = (m : ℝ) / 2 → (∀ t ∈ Ioo u w, ∀ i : ℤ, (c' t).re ≠ (i : ℝ) / 2) →
          (c' w).re ≠ (m : ℝ) / 2 := by
  have hback : ∀ {a' b' : ℝ} {c' : ℝ → ℂ}, F.IsReturn (fun t => (γ t : M)) a' b' c' →
      ∀ j u w, stripPart j = r → a' < u → u < w → w < b' → F.IsPassage γ j u w c' →
        (c' u).re ≠ (c' w).re := fun h' j u w hj hau huw hwb hp =>
    hA j u w _ hj hp (h'.lift u ⟨hau, huw.trans hwb⟩).1 (h'.lift w ⟨hau.trans huw, hwb⟩).1
  obtain ⟨a₁, b₁, s, hw⟩ := h.exists_isStraightWave_of_thin hT hfin hq hr hqr (hM q hq) hβq hlen
    hthin hP hk hrise (hback h)
  refine ⟨⟨a₁, b₁, s, hw⟩, fun a' b' c' h' u w hau huw hwb m hm hoff hwm => ?_⟩
  obtain ⟨j, hp, -, -⟩ := h'.exists_isPassage hau.le huw hwb.le hm hwm hoff
  have hcases : stripPart j = q ∨ stripPart j = r := by
    unfold stripPart
    split_ifs <;> fin_cases q <;> fin_cases r <;> simp at hq hr hqr ⊢
  rcases hcases with hj | hj
  · have hzero := hZ j u w c' hj hp (h'.lift u ⟨hau, huw.trans hwb⟩).1
      (h'.lift w ⟨hau.trans huw, hwb⟩).1 (hm.trans hwm.symm)
    obtain ⟨k', d, hk', hd, hnu⟩ := h.exists_hasLevel_of_not_thin hbig (hback h)
    refine h'.re_ne_of_winding_sign (hM q hq).isPartTurn hβq (fun t₁ t₂ n hpiece hn => ?_) hj hau
      huw hwb hp.re_mem hp.left_mem (hwm.trans hm.symm)
    refine hT.winding_sign_of_thin hfin hq hr hqr (fun i hi => (hM i hi).isPartTurn) hβq he1
      (fun i x y z hi hpc hxy hz => ?_) horbit hw hthin he he' hbig hpiece hn
    rcases eq_or_ne i q with rfl | hiq
    · exact hzero x y z hpc hxy hz
    · obtain rfl : i = r := by fin_cases i <;> fin_cases q <;> fin_cases r <;> simp at *
      exact hT.winding_ne_zero hi (hM _ hi) hk' hd hβr hcr (.inr hnu) hpc hxy hz
  · exact hback h' j u w hj hau huw hwb hp (hm.trans hwm.symm)

end Manifold3.SeifertIsotopy.LevelFrame

end
