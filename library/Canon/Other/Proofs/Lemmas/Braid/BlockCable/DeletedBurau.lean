import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Visits
import Canon.Other.Proofs.Lemmas.Braid.UnitColoursBurau

/-!
# Coloured Burau matrices and deleted strands

When the strands deleted from a word have the colour one, the coloured Burau matrix of the word
is block triangular, and on the strands that stay it is the matrix of the word without the
others. The crossing sum differs by the crossings that meet a deleted strand.

## Main results

* `Canon.BraidWord.burauMatrix_deleted`
* `Canon.BraidWord.crossingSum_deleted`
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup CableFormula Finset

variable {n N : ℕ} {R : Type*} [CommRing R] {s : Fin n → ℕ}

/-- The place of a kept position among the kept ones. -/
def keptPlace (hN : ∑ p, s p = N) {p : Fin n} (hp : s p = 1) : Fin N :=
  ⟨blockStart s p, by have := add_le_sum s p; omega⟩

theorem keptPlace_injective (hN : ∑ p, s p = N) {p q : Fin n} (hp : s p = 1) (hq : s q = 1)
    (h : keptPlace hN hp = keptPlace hN hq) : p = q := by
  have h' := congrArg Fin.val h
  simp only [keptPlace] at h'
  rcases lt_trichotomy p q with h | h | h
  · have := blockStart_add_le s h; omega
  · exact h
  · have := blockStart_add_le s h; omega

/-- Every place among the kept positions is that of a kept position. -/
theorem exists_keptPlace_eq (hs : ∀ p, s p ≤ 1) (hN : ∑ p, s p = N) (a : Fin N) :
    ∃ (p : Fin n) (hp : s p = 1), keptPlace hN hp = a := by
  subst hN
  have h := eq_blockStart_add s a
  generalize finSigmaFinEquiv.symm a = x at h
  obtain ⟨p, k⟩ := x
  have := hs p
  have := k.isLt
  refine ⟨p, by omega, Fin.ext ?_⟩
  simp only [keptPlace]
  dsimp only at h
  omega

/-- A sum over the places of the kept positions is the sum over these. -/
theorem sum_keptPlace {M : Type*} [AddCommMonoid M] (hs : ∀ p, s p ≤ 1) (hN : ∑ p, s p = N)
    (g : Fin N → M) :
    ∑ a, g a = ∑ p, if hp : s p = 1 then g (keptPlace hN hp) else 0 := by
  rw [← Finset.sum_filter_of_ne (p := fun p => s p = 1) fun p _ h => by_contra fun hp =>
    h (dif_neg hp)]
  refine (Finset.sum_bij (fun p hp => keptPlace hN (Finset.mem_filter.1 hp).2)
    (fun _ _ => Finset.mem_univ _) (fun p hp q hq h => keptPlace_injective hN _ _ h)
    (fun a _ => ?_) fun p hp => ?_).symm
  · obtain ⟨p, hp, rfl⟩ := exists_keptPlace_eq hs hN a
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, rfl⟩
  · exact dif_pos (Finset.mem_filter.1 hp).2

private theorem blockGrid_both {i : Fin (n - 1)} {b : Bool} (hl : s (left i) = 1)
    (hr : s (right i) = 1) : blockGrid s (i, b) = [(blockStart s (left i), b)] := by
  simp [blockGrid, hl, hr, gridLetters, rowLetters, List.range_succ]

private theorem blockGrid_none {i : Fin (n - 1)} {b : Bool}
    (h : s (left i) = 0 ∨ s (right i) = 0) :
    blockGrid s (i, b) = [] := by
  rw [← List.length_eq_zero_iff, length_blockGrid]
  rcases h with h | h <;> simp [h]

/-- On kept rows and columns a crossing with a deleted strand only moves the other strand. -/
private theorem burauLetter_kept (T : Fin n → Rˣ) (hT : ∀ p, s p ≠ 1 → T p = 1)
    {i : Fin (n - 1)} {b : Bool} (h : ¬(s (left i) = 1 ∧ s (right i) = 1)) {r q : Fin n}
    (hr : s (Equiv.swap (left i) (right i) r) = 1) (hq : s q = 1) :
    burauLetter T (i, b) r q = if Equiv.swap (left i) (right i) r = q then 1 else 0 := by
  have hne := left_ne_right i
  rcases em (r = left i) with rfl | h₁
  · rw [Equiv.swap_apply_left] at hr ⊢
    have hl : ¬s (left i) = 1 := fun e => h ⟨e, hr⟩
    have hq' : q ≠ left i := fun e => hl (e ▸ hq)
    cases b <;> simp [burauLetter, Pi.single_apply, hT _ hl, hq', eq_comm]
  rcases em (r = right i) with rfl | h₂
  · rw [Equiv.swap_apply_right] at hr ⊢
    have hr' : ¬s (right i) = 1 := fun e => h ⟨hr, e⟩
    have hq' : q ≠ right i := fun e => hr' (e ▸ hq)
    cases b <;> simp [burauLetter, hne.symm, Pi.single_apply, hT _ hr', hq', eq_comm]
  · simp [burauLetter, h₁, h₂, Equiv.swap_apply_of_ne_of_ne, Pi.single_apply, eq_comm]

/-- If the deleted strands have colour one, the kept block of the coloured Burau matrix is the
matrix of the word without them. -/
theorem burauMatrix_deleted : ∀ (w : BraidWord n) (s : Fin n → ℕ), (∀ p, s p ≤ 1) →
    ∀ (v : BraidWord N) (hN : ∑ p, s p = N) (T : Fin n → Rˣ) (T' : Fin N → Rˣ),
    natLetters v = blockLetters w s → (∀ p, s p ≠ 1 → T p = 1) →
    (∀ p (hp : s p = 1), T' (keptPlace hN hp) = T p) →
    ∀ (s' : Fin n → ℕ), s' = s ∘ toPerm (ofWord w) →
      ∀ (hN' : ∑ p, s' p = N) (p q : Fin n)
      (hp : s' p = 1) (hq : s q = 1),
      burauMatrix v T' (keptPlace hN' hp) (keptPlace hN hq) = burauMatrix w T p q
  | [], s, _, v, hN, T, T', hv, _, _, s', hs', hN', p, q, hp, hq => by
    obtain rfl : v = [] := List.map_eq_nil_iff.1 hv
    obtain rfl : s' = s := by rw [hs', ofWord_nil, map_one]; rfl
    simp only [burauMatrix, Matrix.one_apply]
    exact if_congr ⟨keptPlace_injective hN hp hq, fun e => by subst e; rfl⟩ rfl rfl
  | (i, b) :: w, s, hs, v, hN, T, T', hv, hT, hT', s', hs', hN', p, q, hp, hq => by
    set σ := Equiv.swap (left i) (right i) with hσ
    have hs₁ : ∀ r, (s ∘ σ) r ≤ 1 := fun r => hs _
    have hN₁ : ∑ r, (s ∘ σ) r = N := (sum_comp_swap s i).trans hN
    have hs'' : s' = (s ∘ σ) ∘ toPerm (ofWord w) := by
      rw [hs', toPerm_ofWord_cons]
      rfl
    have hT₁ : ∀ r, (s ∘ σ) r ≠ 1 → labelBelow (i, b) T r = 1 := fun r hr => hT _ hr
    have hval : ∀ r (hr : (s ∘ σ) r = 1), r ≠ right i →
        (keptPlace hN₁ hr : ℕ) = blockStart s r := fun r hr h => blockStart_comp_swap s i h
    -- the sum over the middle places
    rw [burauMatrix, Matrix.mul_apply]
    have hmid : ∀ r, burauMatrix w (labelBelow (i, b) T) p r * burauLetter T (i, b) r q =
        if hr : (s ∘ σ) r = 1 then
          burauMatrix w (labelBelow (i, b) T) p r * burauLetter T (i, b) r q else 0 := fun r => by
      split_ifs with hr
      · rfl
      · rw [burauLetter_apply_of_eq_one T i b (hT₁ r hr), Pi.single_eq_of_ne, mul_zero]
        exact fun e => hr ((congrArg s e).symm.trans hq)
    rw [Finset.sum_congr rfl fun r _ => hmid r]
    by_cases hboth : s (left i) = 1 ∧ s (right i) = 1
    · obtain ⟨hl, hr⟩ := hboth
      rw [blockLetters_cons, blockGrid_both hl hr, List.singleton_append] at hv
      obtain ⟨⟨i', b'⟩, v', rfl, hi, hv'⟩ := List.map_eq_cons_iff.1 hv
      simp only [Prod.map_apply, id, Prod.mk.injEq] at hi
      obtain ⟨hi, rfl⟩ := hi
      have hleft : left i' = keptPlace hN hl := Fin.ext (by simp [left, keptPlace, hi])
      have hright : right i' = keptPlace hN hr := Fin.ext (show (i' : ℕ) + 1 = _ from by
        simp only [keptPlace]; rw [blockStart_right, hl, hi])
      have hplace : ∀ r (h₁ : (s ∘ σ) r = 1) (h₂ : s r = 1),
          keptPlace hN₁ h₁ = keptPlace hN h₂ := fun r h₁ h₂ => by
        refine Fin.ext ?_
        by_cases h : r = right i
        · subst h
          simp only [keptPlace, hσ]
          rw [blockStart_comp_swap_right, blockStart_right, hl, hr]
        · exact hval r h₁ h
      have hkeep : ∀ r, (s ∘ σ) r = s r := fun r => by
        simp only [Function.comp_apply, hσ, Equiv.swap_apply_def]
        split_ifs with h₁ h₂ <;> simp_all
      have hT₁' : ∀ r (h : (s ∘ σ) r = 1),
          labelBelow (i', b') T' (keptPlace hN₁ h) = labelBelow (i, b') T r := fun r h => by
        have h₂ : s r = 1 := (hkeep r).symm.trans h
        rw [hplace r h h₂]
        simp only [labelBelow, Function.comp_apply, hleft, hright]
        rcases em (r = left i) with rfl | h₁
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_left, hT' _ hr]
        rcases em (r = right i) with rfl | h₁'
        · rw [Equiv.swap_apply_right, Equiv.swap_apply_right, hT' _ hl]
        · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₁', Equiv.swap_apply_of_ne_of_ne
            (fun e => h₁ (keptPlace_injective hN h₂ hl e))
            (fun e => h₁' (keptPlace_injective hN h₂ hr e)), hT' _ h₂]
      rw [burauMatrix, Matrix.mul_apply, sum_keptPlace hs₁ hN₁]
      refine Finset.sum_congr rfl fun r _ => dite_congr rfl (fun h => ?_) fun _ => rfl
      have h₂ : s r = 1 := (hkeep r).symm.trans h
      rw [burauMatrix_deleted w _ hs₁ v' hN₁ _ _ hv' hT₁ hT₁' s' hs'' hN' p r hp h,
        hplace r h h₂]
      congr 1
      have hinj : ∀ {x y : Fin n} (hx : s x = 1) (hy : s y = 1),
          keptPlace hN hx = keptPlace hN hy ↔ x = y := fun hx hy =>
        ⟨keptPlace_injective hN hx hy, fun e => by subst e; rfl⟩
      simp only [burauLetter, Matrix.of_apply, hleft, hright, hinj, hT' _ hl, hT' _ hr]
      split_ifs <;> simp [Pi.single_apply, hinj]
    · rw [blockLetters_cons, blockGrid_none (by have := hs (left i); have := hs (right i); omega),
        List.nil_append] at hv
      have hplace : ∀ r (h₁ : (s ∘ σ) r = 1),
          keptPlace hN₁ h₁ = keptPlace hN (show s (σ r) = 1 from h₁) := fun r h₁ => by
        refine Fin.ext ?_
        simp only [keptPlace, hσ]
        simp only [Function.comp_apply, hσ] at h₁
        rcases em (r = left i) with rfl | hl
        · rw [Equiv.swap_apply_left] at h₁ ⊢
          rw [blockStart_comp_swap_left, blockStart_right]
          have := hs (left i)
          omega
        rcases em (r = right i) with rfl | hr
        · rw [Equiv.swap_apply_right] at h₁ ⊢
          rw [blockStart_comp_swap_right]
          have := hs (right i)
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hl hr, blockStart_comp_swap s i hr]
      have hT₁' : ∀ r (h : (s ∘ σ) r = 1), T' (keptPlace hN₁ h) = labelBelow (i, b) T r :=
        fun r h => by rw [hplace r h]; exact hT' _ _
      rw [Finset.sum_eq_single (σ q) (fun r _ hr => ?_) (by simp)]
      · have hq₁ : (s ∘ σ) (σ q) = 1 := by simp [hσ, hq]
        have hq₂ : σ (σ q) = q := by simp [hσ]
        rw [dif_pos hq₁, burauLetter_kept T hT hboth hq₁ hq, if_pos hq₂, mul_one,
          ← burauMatrix_deleted w _ hs₁ v hN₁ _ _ hv hT₁ hT₁' s' hs'' hN' p _ hp hq₁,
          hplace]
        congr 1
        exact Fin.ext (congrArg (blockStart s) hq₂).symm
      · split_ifs with h
        · rw [burauLetter_kept T hT hboth h hq, if_neg, mul_zero]
          exact fun e => hr (by rw [← e]; simp [hσ])
        · rfl

/-- The crossings that meet a deleted strand make the difference of the crossing sums. -/
theorem crossingSum_deleted : ∀ (w : BraidWord n) (s : Fin n → ℕ), (∀ p, s p ≤ 1) →
    ∀ (v : BraidWord N) (hN : ∑ p, s p = N) (u : Fin n → ℂ) (u' : Fin N → ℂ),
    natLetters v = blockLetters w s → (∀ p (hp : s p = 1), u' (keptPlace hN hp) = u p) →
    crossingSum w u = crossingSum v u' + crossingLabelSum (fun x y : ℕ × ℂ =>
      if x.1 = 1 ∧ y.1 = 1 then 0 else (x.2 + y.2) / 2) w fun p => (s p, u p)
  | [], s, _, v, _, u, u', hv, _ => by
    obtain rfl : v = [] := List.map_eq_nil_iff.1 hv
    simp [crossingSum, crossingLabelSum]
  | (i, b) :: w, s, hs, v, hN, u, u', hv, hu => by
    have hs₁ : ∀ r, (s ∘ Equiv.swap (left i) (right i)) r ≤ 1 := fun r => hs _
    have hN₁ : ∑ r, (s ∘ Equiv.swap (left i) (right i)) r = N := (sum_comp_swap s i).trans hN
    rw [crossingSum, crossingLabelSum,
      show labelBelow (i, b) (fun p => (s p, u p)) = fun p =>
        ((s ∘ Equiv.swap (left i) (right i)) p, labelBelow (i, b) u p) from rfl]
    dsimp only
    by_cases hboth : s (left i) = 1 ∧ s (right i) = 1
    · obtain ⟨hl, hr⟩ := hboth
      rw [blockLetters_cons, blockGrid_both hl hr, List.singleton_append] at hv
      obtain ⟨⟨i', b'⟩, v', rfl, hi, hv'⟩ := List.map_eq_cons_iff.1 hv
      simp only [Prod.map_apply, id, Prod.mk.injEq] at hi
      obtain ⟨hi, rfl⟩ := hi
      have hleft : left i' = keptPlace hN hl := Fin.ext (by simp [left, keptPlace, hi])
      have hright : right i' = keptPlace hN hr := Fin.ext (show (i' : ℕ) + 1 = _ from by
        simp only [keptPlace]; rw [blockStart_right, hl, hi])
      rw [crossingSum, crossingSum_deleted w _ hs₁ v' hN₁ _ (labelBelow (i', b') u') hv'
          fun r h => ?_, hleft, hright, hu _ hl, hu _ hr,
        if_pos (show s (left i) = 1 ∧ s (right i) = 1 from ⟨hl, hr⟩), smul_zero]
      · ring
      have h₂ : s r = 1 := by
        simp only [Function.comp_apply, Equiv.swap_apply_def] at h
        split_ifs at h with h₁ h₂ <;> simp_all
      have hplace : keptPlace hN₁ h = keptPlace hN h₂ := by
        refine Fin.ext ?_
        by_cases h' : r = right i
        · subst h'
          simp only [keptPlace]
          rw [blockStart_comp_swap_right, blockStart_right, hl, hr]
        · exact blockStart_comp_swap s i h'
      simp only [labelBelow, Function.comp_apply, hleft, hright, hplace]
      rcases em (r = left i) with rfl | h₁
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_left, hu _ hr]
      rcases em (r = right i) with rfl | h₁'
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_right, hu _ hl]
      · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₁', Equiv.swap_apply_of_ne_of_ne
          (fun e => h₁ (keptPlace_injective hN h₂ hl e))
          (fun e => h₁' (keptPlace_injective hN h₂ hr e)), hu _ h₂]
    · rw [blockLetters_cons, blockGrid_none (by have := hs (left i); have := hs (right i); omega),
        List.nil_append] at hv
      rw [crossingSum_deleted w _ hs₁ v hN₁ _ u' hv fun r h => ?_, if_neg hboth]
      · cases b <;> simp <;> ring
      have hp : s (Equiv.swap (left i) (right i) r) = 1 := h
      simp only [labelBelow, Function.comp_apply]
      rw [← hu _ hp]
      refine congrArg u' (Fin.ext ?_)
      simp only [keptPlace]
      rcases em (r = left i) with rfl | hl
      · rw [Equiv.swap_apply_left] at hp ⊢
        rw [blockStart_comp_swap_left, blockStart_right]
        have := hs (left i)
        omega
      rcases em (r = right i) with rfl | hr
      · rw [Equiv.swap_apply_right] at hp ⊢
        rw [blockStart_comp_swap_right]
        have := hs (right i)
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hl hr, blockStart_comp_swap s i hr]

end Canon.BraidWord

end
