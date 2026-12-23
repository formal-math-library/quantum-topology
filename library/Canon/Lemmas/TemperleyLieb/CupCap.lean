/-
A pairing with an arc joining two adjacent points of one side absorbs the cup–cap pairing placed
against that side: stacking closes one loop and gives the pairing back.
-/
import Canon.Lemmas.TemperleyLieb.StackLaws

namespace TemperleyLiebB

open Sum

/-- The hypotheses that `u` is the pairing of the cup–cap generator at positions `i`, `i + 1` of a
strip with `n` points on each side: bottom `i` and `i + 1` are joined, top `i` and `i + 1` are
joined, and every other bottom point is joined to the top point above it. -/
def IsCupCapAt {n : ℕ} (u : Fin n ⊕ Fin n → Fin n ⊕ Fin n) (i : ℕ) : Prop :=
  ∃ hi : i + 1 < n, u (inl ⟨i, by omega⟩) = inl ⟨i + 1, hi⟩ ∧
    u (inr ⟨i, by omega⟩) = inr ⟨i + 1, hi⟩ ∧
    ∀ k : Fin n, (k : ℕ) ≠ i → (k : ℕ) ≠ i + 1 → u (inl k) = inr k

variable {l n : ℕ}

/-- If two colourings agree away from the two ends of one arc, the second gives one colour to
these two ends and the first is compatible with the pairing, then so is the second. -/
theorem compat_congr_of_arc {W C : Type*} {σ : W → W} (hinv : ∀ w, σ (σ w) = w) {y y' : W}
    (hy : σ y = y') {c c' : W → C} (hc' : c' y = c' y')
    (h : ∀ w, w ≠ y → w ≠ y' → c w = c' w) (H : Compat σ c) : Compat σ c' := by
  have hy' : σ y' = y := by rw [← hy, hinv]
  intro v
  by_cases h1 : v = y
  · rw [h1, hy, hc']
  · by_cases h2 : v = y'
    · rw [h2, hy', hc']
    · have h3 : σ v ≠ y := fun e => h2 (by rw [← hinv v, e, hy])
      have h4 : σ v ≠ y' := fun e => h1 (by rw [← hinv v, e, hy'])
      rw [← h _ h3 h4, ← h _ h1 h2]
      exact H v

/-- Compatibility of a colouring with a cup–cap pairing. -/
theorem compat_cupCap_iff {C : Type*} {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅)
    {i : ℕ} (h : IsCupCapAt u i) (a z : Fin n → C) :
    Compat u (Sum.elim a z) ↔
      ∃ hi : i + 1 < n, a ⟨i, by omega⟩ = a ⟨i + 1, hi⟩ ∧ z ⟨i, by omega⟩ = z ⟨i + 1, hi⟩ ∧
        ∀ k : Fin n, (k : ℕ) ≠ i → (k : ℕ) ≠ i + 1 → a k = z k := by
  obtain ⟨hi, h1, h2, h3⟩ := h
  have h1' : u (inl ⟨i + 1, hi⟩) = inl ⟨i, by omega⟩ := by rw [← h1, hu.1]
  have h2' : u (inr ⟨i + 1, hi⟩) = inr ⟨i, by omega⟩ := by rw [← h2, hu.1]
  have h3' : ∀ k : Fin n, (k : ℕ) ≠ i → (k : ℕ) ≠ i + 1 → u (inr k) = inl k := by
    intro k hk hk'
    rw [← h3 k hk hk', hu.1]
  constructor
  · intro hc
    refine ⟨hi, ?_, ?_, fun k hk hk' => ?_⟩
    · have := hc (inl ⟨i, by omega⟩)
      rw [h1] at this
      exact this.symm
    · have := hc (inr ⟨i, by omega⟩)
      rw [h2] at this
      exact this.symm
    · have := hc (inl k)
      rw [h3 k hk hk'] at this
      exact this.symm
  · rintro ⟨_, e1, e2, e3⟩ w
    rcases w with k | k
    · by_cases hk : (k : ℕ) = i
      · have : k = ⟨i, by omega⟩ := Fin.ext hk
        rw [this, h1]; exact e1.symm
      · by_cases hk' : (k : ℕ) = i + 1
        · have : k = ⟨i + 1, hi⟩ := Fin.ext hk'
          rw [this, h1']; exact e1
        · rw [h3 k hk hk']; exact (e3 k hk hk').symm
    · by_cases hk : (k : ℕ) = i
      · have : k = ⟨i, by omega⟩ := Fin.ext hk
        rw [this, h2]; exact e2.symm
      · by_cases hk' : (k : ℕ) = i + 1
        · have : k = ⟨i + 1, hi⟩ := Fin.ext hk'
          rw [this, h2']; exact e2
        · rw [h3' k hk hk']; exact e3 k hk hk'

/-- The colouring matrix of a pairing with a top arc at `i`, `i + 1` absorbs the cup–cap pairing
at `i` placed above it, at the price of the number of colours. -/
theorem colMatrix_mul_cupCap {C : Type*} [Fintype C] {w : Fin l ⊕ Fin n → Fin l ⊕ Fin n}
    (hw : IsPairing w ∅) {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅) {i : ℕ}
    (h : IsCupCapAt u i)
    (hwi : ∀ hi : i + 1 < n, w (inr ⟨i, by omega⟩) = inr ⟨i + 1, hi⟩) :
    colMatrix C w * colMatrix C u = Fintype.card C • colMatrix C w := by
  classical
  have hi : i + 1 < n := h.1
  ext x z
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [colMatrix]
  set I : Fin n := ⟨i, by omega⟩ with hI
  set J : Fin n := ⟨i + 1, hi⟩ with hJ
  have hIJ : I ≠ J := by
    intro e
    have := congrArg Fin.val e
    simp [hI, hJ] at this
  have hwI : w (inr I) = inr J := hwi hi
  by_cases hz : z I = z J
  · -- the middle colourings that contribute are `z` recoloured at `i`, `i + 1`
    let g : C → Fin n → C := fun c => Function.update (Function.update z I c) J c
    have hgI : ∀ c, g c I = c := fun c => by simp [g, hIJ]
    have hgJ : ∀ c, g c J = c := fun c => by simp [g]
    have hgk : ∀ c (k : Fin n), k ≠ I → k ≠ J → g c k = z k := fun c k h1 h2 => by
      simp [g, h1, h2]
    have hginj : Function.Injective g := fun c c' e => by
      have := congrFun e I
      rwa [hgI, hgI] at this
    have hu_g : ∀ c, wt u (Sum.elim (g c) z) = 1 := by
      intro c
      unfold wt
      rw [if_pos]
      rw [compat_cupCap_iff hu h]
      refine ⟨hi, ?_, hz, fun k hk hk' => ?_⟩
      · exact (hgI c).trans (hgJ c).symm
      · exact hgk c k (fun e => hk (by rw [e])) (fun e => hk' (by rw [e]))
    have hw_g : ∀ c, wt w (Sum.elim x (g c)) = wt w (Sum.elim x z) := by
      intro c
      unfold wt
      have hiff : Compat w (Sum.elim x (g c)) ↔ Compat w (Sum.elim x z) := by
        constructor
        · refine compat_congr_of_arc hw.1 hwI ?_ ?_
          · simpa using hz
          · rintro (k | k) h1 h2
            · rfl
            · simp only [Sum.elim_inr]
              exact hgk c k (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
        · refine compat_congr_of_arc hw.1 hwI ?_ ?_
          · simp [hgI, hgJ]
          · rintro (k | k) h1 h2
            · rfl
            · simp only [Sum.elim_inr]
              exact (hgk c k (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))).symm
      rw [show Compat w (Sum.elim x (g c)) = Compat w (Sum.elim x z) from propext hiff]
    have hzero : ∀ a : Fin n → C, a ∉ Finset.image g Finset.univ →
        wt w (Sum.elim x a) * wt u (Sum.elim a z) = 0 := by
      intro a ha
      have : ¬ Compat u (Sum.elim a z) := by
        intro hc
        obtain ⟨_, e1, e2, e3⟩ := (compat_cupCap_iff hu h a z).1 hc
        apply ha
        rw [Finset.mem_image]
        refine ⟨a I, Finset.mem_univ _, ?_⟩
        funext k
        by_cases h1 : k = I
        · rw [h1, hgI]
        · by_cases h2 : k = J
          · rw [h2, hgJ]; exact e1
          · rw [hgk _ k h1 h2]
            refine (e3 k (fun e => h1 (Fin.ext e)) (fun e => h2 (Fin.ext e))).symm
      unfold wt
      rw [if_neg this, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image g Finset.univ))
      (fun a _ ha => hzero a ha), Finset.sum_image (fun c _ c' _ e => hginj e)]
    simp only [hu_g, hw_g, mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · have h0 : wt w (Sum.elim x z) = 0 := by
      unfold wt
      rw [if_neg]
      intro hc
      have := hc (inr I)
      rw [hwI] at this
      exact hz this.symm
    rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : ¬ Compat u (Sum.elim a z) := by
      intro hc
      obtain ⟨_, e1, e2, e3⟩ := (compat_cupCap_iff hu h a z).1 hc
      exact hz e2
    unfold wt
    rw [if_neg this, mul_zero]

/-- A pairing with a top arc at `i`, `i + 1` absorbs the cup–cap pairing at `i` stacked above it:
one closed loop appears and the pairing is unchanged. -/
theorem stack_cupCap {w : Fin l ⊕ Fin n → Fin l ⊕ Fin n}
    (hw : IsPairing w ∅) {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅) {i : ℕ}
    (h : IsCupCapAt u i)
    (hwi : ∀ hi : i + 1 < n, w (inr ⟨i, by omega⟩) = inr ⟨i + 1, hi⟩) :
    (stack w u).2 = 1 ∧ (stack w u).1 = w := by
  have h1 := colMatrix_mul (C := Bool) hw hu
  rw [colMatrix_mul_cupCap hw hu h hwi] at h1
  have h2 : (2 : ℕ) ^ 1 • colMatrix Bool w = 2 ^ (stack w u).2 • colMatrix Bool (stack w u).1 := by
    rw [pow_one]
    simpa using h1
  have := eq_of_pow_smul_colMatrix_eq hw (isPairing_stack hw hu) h2
  exact ⟨this.1.symm, this.2.symm⟩

/-- Flipping a pairing twice gives it back. -/
theorem flipPartner_flipPartner {m : ℕ} (f : Fin l ⊕ Fin m → Fin l ⊕ Fin m) :
    flipPartner (flipPartner f) = f := by
  funext x
  simp [flipPartner]

/-- The flip of a cup–cap pairing is a cup–cap pairing. -/
theorem IsCupCapAt.flipPartner {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅) {i : ℕ}
    (h : IsCupCapAt u i) : IsCupCapAt (flipPartner u) i := by
  obtain ⟨hi, h1, h2, h3⟩ := h
  refine ⟨hi, ?_, ?_, fun k hk hk' => ?_⟩
  · simp [TemperleyLiebB.flipPartner, h2]
  · simp [TemperleyLiebB.flipPartner, h1]
  · have : u (inr k) = inl k := by rw [← h3 k hk hk', hu.1]
    simp [TemperleyLiebB.flipPartner, this]

/-- A pairing with a bottom arc at `i`, `i + 1` absorbs the cup–cap pairing at `i` stacked below
it: one closed loop appears and the pairing is unchanged. -/
theorem cupCap_stack {w : Fin n ⊕ Fin l → Fin n ⊕ Fin l}
    (hw : IsPairing w ∅) {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅) {i : ℕ}
    (h : IsCupCapAt u i)
    (hwi : ∀ hi : i + 1 < n, w (inl ⟨i, by omega⟩) = inl ⟨i + 1, hi⟩) :
    (stack u w).2 = 1 ∧ (stack u w).1 = w := by
  have hw' := isPairing_flipPartner hw
  have hu' := isPairing_flipPartner hu
  have key := stack_cupCap hw' hu' (h.flipPartner hu)
    (fun hi => by simp [TemperleyLiebB.flipPartner, hwi hi])
  have hf := stack_flipPartner hu hw
  rw [hf.1, hf.2] at key
  refine ⟨key.1, ?_⟩
  rw [← flipPartner_flipPartner (stack u w).1, key.2, flipPartner_flipPartner]

end TemperleyLiebB
