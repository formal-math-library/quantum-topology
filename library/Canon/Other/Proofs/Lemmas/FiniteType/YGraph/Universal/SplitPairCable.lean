import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Group
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitPairLoop

/-!
# Cables of loops and the braid of a slide

Doubling the last strand turns its loops into pair loops, moved past the position beside them.
After one letter of the crossing of the pair with that position is deleted, conjugation and one
destabilisation leave the pair loop on one strand fewer.

## Main results

* `Canon.BraidGroup.exists_word_cableValue_outerLoop`
* `Canon.BraidGroup.closureClass_pairBraid`, `Canon.BraidGroup.closureClass_pairBraid'`
-/

noncomputable section

namespace Canon.BraidGroup

open BraidWord CableFormula

variable {n : ℕ}

/-- A loop is the next one, conjugated. -/
theorem lastLoop_eq_conj_succ {k : Fin n} (h : (k : ℕ) + 1 < n) :
    lastLoop n k = (natGen (n + 1) k)⁻¹ * lastLoop n ⟨k + 1, h⟩ * natGen (n + 1) k := by
  have e := lastLoop_conj n ⟨(k : ℕ), by omega⟩ k
  have hl : (k : Fin n) = left (⟨(k : ℕ), by omega⟩ : Fin (n - 1)) := Fin.ext rfl
  rw [show artinImageInv ⟨(k : ℕ), by omega⟩ k = FreeGroup.of (right ⟨(k : ℕ), by omega⟩) from
    (congrArg _ hl).trans (artinImageInv_left _), FreeGroup.lift_apply_of] at e
  rw [mul_assoc]
  exact eq_inv_mul_iff_mul_eq.2 (mul_inv_eq_iff_eq_mul.1 e)

theorem lastLoop_of_succ_eq {k : Fin n} (h : (k : ℕ) + 1 = n) :
    lastLoop n k = natGen (n + 1) k ^ 2 := by
  rw [lastLoop, toLast_of_le n h.ge]
  simp

theorem inclusion_commute_natGen {m N i : ℕ} (h : m ≤ N) (hi : m ≤ i) (X : BraidGroup m) :
    Commute (inclusion h X) (natGen N i) := by
  induction X using induction_on with
  | one => simp
  | σ_mul j g ih =>
    rw [map_mul, inclusion_σ, ← natGen_val]
    exact (commute_natGen (Or.inl (by have := j.2; dsimp only; omega))).mul_left ih
  | inv_σ_mul j g ih =>
    rw [map_mul, map_inv, inclusion_σ, ← natGen_val]
    exact (commute_natGen (Or.inl (by have := j.2; dsimp only; omega))).inv_left.mul_left ih

/-- The pair twist commutes with the pair loops. -/
theorem pairLoop_commute_natGen (u : FreeGroup (Fin n)) :
    Commute (pairLoop n u) (natGen (n + 2) n) := by
  suffices key : ∀ d (i : Fin n), (i : ℕ) + d + 1 = n →
      Commute (pairLoop n (FreeGroup.of i)) (natGen (n + 2) n) by
    induction u using FreeGroup.induction_on with
    | C1 => simp
    | of i => exact key (n - i - 1) i (by omega)
    | inv_of i ih => rw [map_inv]; exact (key (n - i - 1) i (by omega)).inv_left
    | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy
  intro d
  induction d with
  | zero =>
    intro i hi
    set a := natGen (n + 2) i
    set b := natGen (n + 2) n
    have hb : a * b * a = b * a * b := by
      have := natGen_braid (n := n + 2) (i := i) (by omega)
      rwa [show (i : ℕ) + 1 = n by omega] at this
    have e₂ : lastLoop (n + 1) i.castSucc = b * a ^ 2 * b⁻¹ := by
      rw [lastLoop, toLast_succ _ (show (i.castSucc : ℕ) + 1 < n + 1 by simp),
        toLast_of_le _ (show n + 1 ≤ (i.castSucc : ℕ) + 1 + 1 by simp; omega)]
      simp only [Fin.val_castSucc, one_mul, show (i : ℕ) + 1 = n by omega]
      rfl
    rw [pairLoop_of, lastLoop_of_succ_eq (by omega), map_pow,
      inclusion_natGen _ (by omega), e₂]
    show a ^ 2 * (b * a ^ 2 * b⁻¹) * b = b * (a ^ 2 * (b * a ^ 2 * b⁻¹))
    have e : a * a * b * (a * a) * b = b * (a * a) * b * (a * a) :=
      calc a * a * b * (a * a) * b = a * (a * b * a) * a * b := by simp [mul_assoc]
        _ = a * (b * a * b) * a * b := by rw [hb]
        _ = (a * b * a) * (b * a * b) := by simp [mul_assoc]
        _ = (b * a * b) * (a * b * a) := by rw [hb]
        _ = b * a * (b * a * b) * a := by simp [mul_assoc]
        _ = b * a * (a * b * a) * a := by rw [hb]
        _ = _ := by simp [mul_assoc]
    calc a ^ 2 * (b * a ^ 2 * b⁻¹) * b = a * a * b * (a * a) := by simp [pow_two, mul_assoc]
      _ = a * a * b * (a * a) * b * b⁻¹ := by simp
      _ = _ := by rw [e]; simp [pow_two, mul_assoc]
  | succ d ih =>
    intro i hi
    have hc : Commute (natGen (n + 2) i) (natGen (n + 2) n) := commute_natGen (Or.inl (by omega))
    rw [pairLoop_of, lastLoop_eq_conj_succ (show (i : ℕ) + 1 < n by omega),
      lastLoop_eq_conj_succ (show (i.castSucc : ℕ) + 1 < n + 1 by simp)]
    have h' := ih ⟨i + 1, by omega⟩ (by dsimp only; omega)
    rw [pairLoop_of] at h'
    simp only [map_mul, map_inv, Fin.val_castSucc,
      inclusion_natGen (show n + 1 ≤ n + 2 by omega) (show (i : ℕ) < n + 1 - 1 by omega)]
    have e : ∀ a x y : BraidGroup (n + 2), a⁻¹ * x * a * (a⁻¹ * y * a) = a⁻¹ * (x * y) * a := by
      intros; simp [mul_assoc]
    exact (congrArg (Commute · (natGen (n + 2) n)) (e _ _ _)).mpr
      ((hc.inv_left.mul_left h').mul_left hc)

private theorem ofWord_inverse {m : ℕ} : ∀ w : BraidWord m,
    ofWord ((w.map fun a => (a.1, !a.2)).reverse : BraidWord m) = (ofWord w)⁻¹
  | [] => by simp [ofWord]
  | (i, b) :: w => by
    rw [List.map_cons, List.reverse_cons, ofWord_append, ofWord_inverse w, ofWord_cons,
      ofWord_cons, mul_inv_rev]
    cases b <;> simp

theorem toPerm_outerLoop (u : FreeGroup (Fin n)) : toPerm (outerLoop n u) = 1 := by
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of i =>
    simp [outerLoop_of, lastLoop, pow_two, natGen]
  | inv_of i ih => simp [ih]
  | mul x y hx hy => simp [hx, hy]

/-- Doubling the last strand in a suitable word of a loop gives the pair loop, moved past the
position beside the pair. -/
theorem exists_word_cableValue_outerLoop (u : FreeGroup (Fin n)) :
    ∃ w : BraidWord (n + 2), ofWord w = outerLoop n u ∧
      cableValue (n + 3) w (Function.update (fun _ => 1) (Fin.last (n + 1)) 2) =
        natGen (n + 3) n * natGen (n + 3) (n + 1) *
          inclusion (n + 2).le_succ (pairLoop n u) *
          (natGen (n + 3) n * natGen (n + 3) (n + 1))⁻¹ := by
  set s : Fin (n + 2) → ℕ := Function.update (fun _ => 1) (Fin.last (n + 1)) 2 with hsdef
  set δ := natGen (n + 3) n * natGen (n + 3) (n + 1)
  have hs₁ : ∀ p : Fin (n + 2), (p : ℕ) ≤ n → s p = 1 := fun p hp =>
    Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)) _ _
  have hs₂ : s (Fin.last (n + 1)) = 2 := Function.update_self ..
  have hs : ∀ p, s p = 1 ∨ s p = 2 := fun p => by
    rcases eq_or_ne p (Fin.last (n + 1)) with rfl | h
    · exact .inr hs₂
    · exact .inl (Function.update_of_ne h _ _)
  have hst : ∀ (t : Fin (n + 2) → ℕ) (i : Fin (n + 1)), (∀ p : Fin (n + 2), (p : ℕ) < i → t p = 1) →
      blockStart t (left (n := n + 2) i) = i := fun t i ht => by
    rw [blockStart, Finset.sum_congr rfl fun p hp => ht p (Fin.lt_def.1 (Finset.mem_Iio.1 hp))]
    simp [left]
  suffices key : ∀ d (i : Fin n), (i : ℕ) + d + 1 = n → ∃ w : BraidWord (n + 2),
      ofWord w = outerLoop n (FreeGroup.of i) ∧ cableValue (n + 3) w s =
        δ * inclusion (n + 2).le_succ (pairLoop n (FreeGroup.of i)) * δ⁻¹ by
    induction u using FreeGroup.induction_on with
    | C1 => exact ⟨[], by simp [ofWord], by simp [cableValue, blockLetters, lettersValue]⟩
    | of i => exact key (n - i - 1) i (by omega)
    | inv_of i ih =>
      obtain ⟨w, hw, hc⟩ := ih
      refine ⟨(w.map fun a => (a.1, !a.2)).reverse, ?_, ?_⟩
      · rw [map_inv, ← hw, ofWord_inverse]
      · have := cableValue_inverse (N := n + 3) w s hs
        rw [hw, toPerm_outerLoop, Equiv.Perm.coe_one, Function.comp_id] at this
        rw [this, hc]
        simp [mul_assoc]
    | mul x y hx hy =>
      obtain ⟨v, hv, hcv⟩ := hx
      obtain ⟨w, hw, hcw⟩ := hy
      refine ⟨v ++ w, by rw [ofWord_append, hv, hw, map_mul], ?_⟩
      rw [cableValue_append, hv, toPerm_outerLoop, Equiv.Perm.coe_one, Function.comp_id, hcv, hcw]
      simp [mul_assoc]
  intro d
  induction d with
  | zero =>
    intro i hi
    let p : Fin (n + 1) := Fin.last n
    let q : Fin (n + 1) := ⟨i, by omega⟩
    refine ⟨([(p, true), (q, true), (q, true), (p, false)] : BraidWord (n + 2)), ?_, ?_⟩
    · rw [outerLoop_of, lastLoop, toLast_succ _ (show (i.castSucc : ℕ) + 1 < n + 1 by simp),
        toLast_of_le _ (show n + 1 ≤ (i.castSucc : ℕ) + 1 + 1 by simp; omega)]
      rw [show (i.castSucc : ℕ) + 1 = n from (show (i : ℕ) + 1 = n by omega),
        natGen_of_lt (show n < n + 1 + 1 - 1 by omega),
        natGen_of_lt (show (i.castSucc : ℕ) < n + 1 + 1 - 1 by simp)]
      simp [ofWord, List.prod_cons, pow_two, mul_assoc]
      rfl
    · set t := s ∘ Equiv.swap (left (n := n + 2) p) (right p)
      set t' := t ∘ Equiv.swap (left (n := n + 2) q) (right q)
      have hpl : (left (n := n + 2) p : ℕ) = n := rfl
      have hpr : right (n := n + 2) p = Fin.last (n + 1) := Fin.ext rfl
      have hql : (left (n := n + 2) q : ℕ) = i := rfl
      have hqr : right (n := n + 2) q = left p := Fin.ext (show (i : ℕ) + 1 = n by omega)
      have ht : ∀ x : Fin (n + 2), (x : ℕ) < n → t x = 1 := fun x hx => by
        rw [show t x = s x from congrArg s (Equiv.swap_apply_of_ne_of_ne
          (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by simp [right, p]; omega)))]
        exact hs₁ x hx.le
      have ht₁ : t (left p) = 2 ∧ t (right p) = 1 := by
        simp [t, hpr, hs₂, hs₁ (left (n := n + 2) p) hpl.le]
      have ht' : t' (left q) = 2 ∧ t' (right q) = 1 ∧ ∀ x : Fin (n + 2), (x : ℕ) < i → t' x = 1 :=
        ⟨by simp [t', hqr, ht₁.1], by simp [t', hqr, ht (left q) (by omega)], fun x hx => by
          rw [show t' x = t x from congrArg t (Equiv.swap_apply_of_ne_of_ne
            (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by rw [hqr]; omega)))]
          exact ht x (by omega)⟩
      have htt : t' ∘ Equiv.swap (left (n := n + 2) q) (right q) = t := by
        funext x; simp [t']
      simp only [cableValue_cons, cableValue_nil, mul_one]
      rw [show (s ∘ Equiv.swap (left (n := n + 2) p) (right p)) = t from rfl,
        show (t ∘ Equiv.swap (left (n := n + 2) q) (right q)) = t' from rfl, htt]
      simp only [blockGrid, hs₁ _ hpl.le, (congrArg s hpr).trans hs₂, ht (left q) (by omega),
        (congrArg t hqr).trans ht₁.1, ht₁.1, ht'.1,
        ht'.2.1, ht₁.2, hst s p (fun x hx => hs₁ x (le_of_lt hx)),
        hst t q (fun x hx => ht x (lt_trans hx (by simp [q]))), hst t' q ht'.2.2,
        hst t p ht]
      rw [pairLoop_of, lastLoop_of_succ_eq (by omega), lastLoop,
        toLast_succ _ (show (i.castSucc : ℕ) + 1 < n + 1 by simp),
        toLast_of_le _ (show n + 1 ≤ (i.castSucc : ℕ) + 1 + 1 by simp; omega)]
      simp only [Fin.val_castSucc, one_mul, map_mul, map_inv, map_pow,
        inclusion_natGen (show n + 1 ≤ n + 2 by omega) (show (i : ℕ) < n + 1 - 1 by omega),
        inclusion_natGen (show n + 2 ≤ n + 3 by omega) (show (i : ℕ) < n + 2 - 1 by omega),
        inclusion_natGen (show n + 2 ≤ n + 3 by omega) (show n < n + 2 - 1 by omega),
        show (i : ℕ) + 1 = n by omega]
      have hb := natGen_braid (n := n + 3) (i := i) (by omega)
      rw [show (i : ℕ) + 1 = n by omega] at hb
      simp [gridLetters, rowLetters, List.range_succ, lettersValue, letterElement, p, q, δ,
        show (i : ℕ) + 1 = n by omega, pow_two, mul_assoc]
      have key : natGen (n + 3) i * natGen (n + 3) n * natGen (n + 3) i * natGen (n + 3) i *
          (natGen (n + 3) n)⁻¹ = natGen (n + 3) n * natGen (n + 3) n * natGen (n + 3) i := by
        rw [hb, mul_assoc (natGen (n + 3) n * natGen (n + 3) i), mul_inv_eq_iff_eq_mul,
          mul_assoc (natGen (n + 3) n) (natGen (n + 3) i)]
        simp only [mul_assoc] at hb ⊢
        rw [← hb]
      simp only [← mul_assoc]
      rw [key]
  | succ d ih =>
    intro i hi
    obtain ⟨w, hw, hc⟩ := ih ⟨i + 1, by omega⟩ (by dsimp only; omega)
    let q : Fin (n + 1) := ⟨i, by omega⟩
    have hswap : s ∘ Equiv.swap (left (n := n + 2) q) (right q) = s := funext fun x => by
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h₁ h₂
      · rw [h₁, hs₁ (left (n := n + 2) q) (show (i : ℕ) ≤ n by omega),
          hs₁ (right (n := n + 2) q) (show (i : ℕ) + 1 ≤ n by omega)]
      · rw [h₂, hs₁ (left (n := n + 2) q) (show (i : ℕ) ≤ n by omega),
          hs₁ (right (n := n + 2) q) (show (i : ℕ) + 1 ≤ n by omega)]
      · rfl
    have hgrid : ∀ b, lettersValue (n + 3) (blockGrid s (q, b)) =
        letterElement (n + 3) (i, b) := fun b => by
      simp [blockGrid, hs₁ (left (n := n + 2) q) (show (i : ℕ) ≤ n by omega),
        hs₁ (right (n := n + 2) q) (show (i : ℕ) + 1 ≤ n by omega),
        hst s q (fun x hx => hs₁ x (by simp [q] at hx; omega)), gridLetters, rowLetters,
        lettersValue, q]
    refine ⟨((q, false) :: (w ++ ([(q, true)] : BraidWord (n + 2)) : BraidWord (n + 2)) :
      BraidWord (n + 2)), ?_, ?_⟩
    · rw [ofWord_cons, ofWord_append, hw, outerLoop_of, outerLoop_of,
        lastLoop_eq_conj_succ (k := i.castSucc) (show (i : ℕ) + 1 < n + 1 by omega)]
      rw [natGen_of_lt (show (i.castSucc : ℕ) < n + 1 + 1 - 1 by simp)]
      simp [ofWord, mul_assoc, q]
    · rw [cableValue_cons, hswap, cableValue_append, hw, toPerm_outerLoop, Equiv.Perm.coe_one,
        Function.comp_id, hc, cableValue_cons, hgrid, hgrid, cableValue_nil, pairLoop_of,
        pairLoop_of, lastLoop_eq_conj_succ (show (i : ℕ) + 1 < n by omega),
        lastLoop_eq_conj_succ (k := i.castSucc) (show (i : ℕ) + 1 < n + 1 by omega)]
      have hδ : Commute (natGen (n + 3) i) δ :=
        (commute_natGen (Or.inl (by omega))).mul_right (commute_natGen (Or.inl (by omega)))
      simp only [map_mul, map_inv, Fin.val_castSucc, letterElement, cond_true, cond_false,
        inclusion_natGen (show n + 1 ≤ n + 2 by omega) (show (i : ℕ) < n + 1 - 1 by omega),
        inclusion_natGen (show n + 2 ≤ n + 3 by omega) (show (i : ℕ) < n + 2 - 1 by omega)]
      simp only [mul_assoc, mul_one, mul_inv_cancel_left]
      rw [← mul_assoc (natGen (n + 3) i)⁻¹ δ, hδ.inv_left.eq, mul_assoc, hδ.inv_right.eq]
      rfl

/-- A slide at a crossing of the position beside the pair is the braid with the pair loop on one
strand fewer: one destabilisation. -/
theorem closureClass_pairBraid (X : BraidGroup (n + 1)) (P : BraidGroup (n + 2))
    (hP : toPerm P = 1) (hPb : Commute P (natGen (n + 2) n)) (ψ : Fin (n + 1) → ℤ)
    (hψ : ψ ∘ toPerm X = ψ) (r : ℤ) :
    closureClass (inclusion (show n + 1 ≤ n + 3 by omega) X * (natGen (n + 3) n)⁻¹ *
        (natGen (n + 3) n * natGen (n + 3) (n + 1) * inclusion (n + 2).le_succ P *
          (natGen (n + 3) n * natGen (n + 3) (n + 1))⁻¹))
      (Fin.snoc (Fin.snoc ψ (ψ (Fin.last n))) r) =
    closureClass (inclusion (n + 1).le_succ X * P) (Fin.snoc ψ r) := by
  set b := natGen (n + 3) n with hb
  set c := natGen (n + 3) (n + 1) with hc
  set X₃ := inclusion (show n + 1 ≤ n + 3 by omega) X
  set P₃ := inclusion (n + 2).le_succ P
  set g := X₃ * c * P₃ * b * c⁻¹
  have hXc : Commute X₃ c := inclusion_commute_natGen _ le_rfl X
  have hbr : b * c * b = c * b * c := natGen_braid (by omega)
  have hPb' : Commute P₃ b := by
    rw [hb, ← inclusion_natGen (n + 2).le_succ (show n < n + 2 - 1 by omega)]
    exact hPb.map _
  set Z := (natGen (n + 2) n)⁻¹ * (inclusion (n + 1).le_succ X * P) * natGen (n + 2) n
  have hZ : g⁻¹ * (X₃ * b⁻¹ * (b * c * P₃ * (b * c)⁻¹)) * g =
      stabilization (n + 1).succ_pos Z false := by
    rw [stabilization, cond_false, ← natGen_val]
    simp only [Z, map_mul, map_inv, inclusion_natGen (n + 2).le_succ (show n < n + 2 - 1 by omega)]
    rw [show inclusion (n + 2).le_succ (inclusion (n + 1).le_succ X) = X₃ from
      inclusion_inclusion _ _ X]
    show _ = b⁻¹ * (X₃ * P₃) * b * c⁻¹
    have hcbc : c⁻¹ * b⁻¹ * c = b * c⁻¹ * b⁻¹ :=
      calc c⁻¹ * b⁻¹ * c = c⁻¹ * b⁻¹ * (c * b * c) * c⁻¹ * b⁻¹ := by simp [mul_assoc]
        _ = c⁻¹ * b⁻¹ * (b * c * b) * c⁻¹ * b⁻¹ := by rw [hbr]
        _ = _ := by simp [mul_assoc]
    calc g⁻¹ * (X₃ * b⁻¹ * (b * c * P₃ * (b * c)⁻¹)) * g
        = (P₃ * b * c⁻¹)⁻¹ * P₃ * c⁻¹ * b⁻¹ * (X₃ * c) * P₃ * b * c⁻¹ := by
          simp [g, mul_assoc]
      _ = (P₃ * b * c⁻¹)⁻¹ * P₃ * (c⁻¹ * b⁻¹ * c) * X₃ * P₃ * b * c⁻¹ := by
          rw [hXc.eq]; simp [mul_assoc]
      _ = b⁻¹ * (X₃ * P₃) * b * c⁻¹ := by rw [hcbc]; simp [mul_assoc]
  have hperm : ((Fin.snoc (Fin.snoc ψ (ψ (Fin.last n))) r : Fin (n + 3) → ℤ)) ∘ toPerm g =
      Fin.snoc ((Fin.snoc ψ r : Fin (n + 2) → ℤ) ∘
          Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))
        (((Fin.snoc ψ r : Fin (n + 2) → ℤ) ∘
          Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) (Fin.last (n + 1))) := by
    have hP₃ : toPerm P₃ = 1 := toPerm_inclusion _ P hP
    have hbp : toPerm b = Equiv.swap (Fin.last n).castSucc.castSucc
        (Fin.last (n + 1)).castSucc := by
      rw [hb, natGen_of_lt (by omega), toPerm_σ]; rfl
    have hcp : toPerm c = Equiv.swap (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) := by
      rw [hc, natGen_of_lt (by omega), toPerm_σ]; rfl
    have hX₁ : ∀ p : Fin (n + 1), toPerm X₃ p.castSucc.castSucc =
        (toPerm X p).castSucc.castSucc := fun p => (toPerm_inclusion_apply _ X).1 p
    have hX₂ : ∀ q : Fin (n + 3), n + 1 ≤ (q : ℕ) → toPerm X₃ q = q :=
      (toPerm_inclusion_apply _ X).2
    have hcbc' : ∀ q : Fin (n + 3), toPerm c (toPerm b (toPerm c q)) =
        Equiv.swap (Fin.last n).castSucc.castSucc (Fin.last (n + 2)) q := fun q => by
      rw [hbp, hcp]
      simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> simp_all
    funext q
    rw [Function.comp_apply]
    simp only [g, map_mul, map_inv, hP₃, mul_one, Equiv.Perm.mul_apply]
    rw [show (toPerm c)⁻¹ = toPerm c from by rw [hcp, Equiv.swap_inv], hcbc']
    induction q using Fin.lastCases with
    | last =>
      rw [Equiv.swap_apply_right, hX₁]
      simp [show ψ (toPerm X (Fin.last n)) = ψ (Fin.last n) from congrFun hψ _]
    | cast q =>
      induction q using Fin.lastCases with
      | last =>
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp)),
          hX₂ _ (by simp)]
        simp
      | cast q =>
        by_cases hq : q = Fin.last n
        · subst hq
          rw [Equiv.swap_apply_left, hX₂ _ (by simp)]
          simp
        · have hq' : (q : ℕ) ≠ n := fun h => hq (Fin.ext h)
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simpa using hq'))
            (Fin.ne_of_val_ne (by simp; omega)), hX₁]
          simp [show ψ (toPerm X q) = ψ q from congrFun hψ q, Equiv.swap_apply_of_ne_of_ne,
            Fin.ext_iff, hq', (Nat.ne_of_lt q.isLt)]
  rw [← closureClass_conj _ g, hperm, hZ, closureClass_stabilization]
  conv_rhs => rw [← closureClass_conj _ (natGen (n + 2) n)]
  congr 2
  rw [natGen_of_lt (by omega), toPerm_σ]
  rfl

/-- The slide with the other letter deleted: the copy is on the other side of the last strand. -/
theorem closureClass_pairBraid' (X : BraidGroup (n + 1)) (P : BraidGroup (n + 2))
    (hP : toPerm P = 1) (hPb : Commute P (natGen (n + 2) n)) (ψ : Fin (n + 1) → ℤ)
    (hψ : ψ ∘ toPerm X = ψ) (r : ℤ) :
    closureClass (inclusion (show n + 1 ≤ n + 3 by omega) X *
        ((natGen (n + 3) n)⁻¹ * (natGen (n + 3) (n + 1))⁻¹ * natGen (n + 3) n) *
        (natGen (n + 3) n * natGen (n + 3) (n + 1) * inclusion (n + 2).le_succ P *
          (natGen (n + 3) n * natGen (n + 3) (n + 1))⁻¹))
      (Fin.snoc (Fin.snoc ψ r) (ψ (Fin.last n))) =
    closureClass (inclusion (n + 1).le_succ X * P) (Fin.snoc ψ r) := by
  rw [← closureClass_pairBraid X P hP hPb ψ hψ r,
    ← closureClass_conj _ (natGen (n + 3) (n + 1))]
  set b := natGen (n + 3) n
  set c := natGen (n + 3) (n + 1)
  set P₃ := inclusion (n + 2).le_succ P
  have hbr : b * c * b = c * b * c := natGen_braid (by omega)
  have hXc : Commute (inclusion (show n + 1 ≤ n + 3 by omega) X) c :=
    inclusion_commute_natGen _ le_rfl X
  have hPb' : Commute P₃ b := by
    have := hPb.map (inclusion (n + 2).le_succ)
    rwa [inclusion_natGen _ (by omega)] at this
  have hQ : Commute (b * c * P₃ * (b * c)⁻¹) c := by
    have h : c * (b * c) = b * c * b := by rw [← mul_assoc, hbr]
    rw [Commute, SemiconjBy]
    calc b * c * P₃ * (b * c)⁻¹ * c = b * c * P₃ * b * (b * c)⁻¹ := by
          rw [mul_assoc _ b, mul_assoc _ _ c]
          congr 1
          rw [eq_mul_inv_iff_mul_eq, mul_assoc, h]; simp [mul_assoc]
      _ = c * (b * c * P₃ * (b * c)⁻¹) := by
          rw [mul_assoc (b * c), hPb'.eq, ← mul_assoc, ← h]; simp [mul_assoc]
  congr 1
  · have e : b⁻¹ * c⁻¹ * b = c * b⁻¹ * c⁻¹ :=
      calc b⁻¹ * c⁻¹ * b = b⁻¹ * c⁻¹ * (b * c * b) * b⁻¹ * c⁻¹ := by simp [mul_assoc]
        _ = b⁻¹ * c⁻¹ * (c * b * c) * b⁻¹ * c⁻¹ := by rw [hbr]
        _ = _ := by simp [mul_assoc]
    rw [e]
    calc c⁻¹ * (inclusion _ X * (c * b⁻¹ * c⁻¹) * (b * c * P₃ * (b * c)⁻¹)) * c
        = c⁻¹ * (inclusion _ X * c) * b⁻¹ * c⁻¹ * ((b * c * P₃ * (b * c)⁻¹) * c) := by
          simp [mul_assoc]
      _ = _ := by rw [hXc.eq, hQ.eq]; simp [mul_assoc]
  · funext q
    rw [show c = σ (⟨n + 1, by omega⟩ : Fin (n + 3 - 1)) from natGen_of_lt (by omega), toPerm_σ,
      Function.comp_apply]
    change (Fin.snoc (Fin.snoc ψ r) (ψ (Fin.last n)) : Fin (n + 3) → ℤ)
      (Equiv.swap (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) q) = _
    induction q using Fin.lastCases with
    | last => simp
    | cast q =>
      induction q using Fin.lastCases with
      | last => simp
      | cast q =>
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
          (Fin.ne_of_val_ne (by simp; omega))]
        simp

end Canon.BraidGroup

end
