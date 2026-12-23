import Canon.Other.Proofs.Lemmas.FiniteType.LMO.Forest

/-!
# Forests with bracketed neighbours

A word with brackets is a word some of whose pairs of neighbours are named brackets; a choice of
brackets gives the word with the chosen pairs exchanged. By the STU property of the forests the
alternating sum, over all choices, of the forest `T^n_m` with its legs so exchanged vanishes if
`m` is less than `2n` plus the number of brackets.

## Main definitions

* `Canon.FiniteType.BracketWord.expand`: the word of a choice of brackets.

## Main results

* `Canon.FiniteType.BracketWord.sum_sign_forest_eq_zero`.
-/

noncomputable section

namespace Canon.FiniteType.BracketWord

variable {α β : Type*}

/-- The word that a choice `s` of brackets makes of a word with brackets: a letter stays, the two
letters of a bracket are exchanged if it is chosen. -/
def expand (s : β → Bool) : List (α ⊕ β × α × α) → List α
  | [] => []
  | .inl a :: L => a :: expand s L
  | .inr (b, x, y) :: L => if s b then y :: x :: expand s L else x :: y :: expand s L

/-- The names of the brackets of a word. -/
def names : List (α ⊕ β × α × α) → List β
  | [] => []
  | .inl _ :: L => names L
  | .inr (b, _) :: L => b :: names L

/-- The exchanges of a choice of brackets, the word starting at the place `r`. -/
def flipNat (s : β → Bool) : ℕ → List (α ⊕ β × α × α) → Equiv.Perm ℕ
  | _, [] => 1
  | r, .inl _ :: L => flipNat s (r + 1) L
  | r, .inr (b, _) :: L => flipNat s (r + 2) L * if s b then Equiv.swap r (r + 1) else
      (1 : Equiv.Perm ℕ)

/-- The exchanges of a choice of brackets on `m` places. -/
def flipPerm (s : β → Bool) (m : ℕ) : ℕ → List (α ⊕ β × α × α) → Equiv.Perm (Fin m)
  | _, [] => 1
  | r, .inl _ :: L => flipPerm s m (r + 1) L
  | r, .inr (b, _) :: L => flipPerm s m (r + 2) L *
      if h : s b ∧ r + 1 < m then Equiv.swap ⟨r, by omega⟩ ⟨r + 1, h.2⟩ else
          (1 : Equiv.Perm (Fin m))

variable {s : β → Bool} {L : List (α ⊕ β × α × α)}

/-- All choices give words of one length. -/
theorem length_expand (s t : β → Bool) : ∀ L : List (α ⊕ β × α × α),
    (expand s L).length = (expand t L).length
  | [] => rfl
  | .inl _ :: L => by simp [expand, length_expand s t L]
  | .inr (b, x, y) :: L => by
    simp only [expand]
    split_ifs <;> simp [length_expand s t L]

/-- The places before the word stay. -/
theorem flipNat_of_lt : ∀ (L : List (α ⊕ β × α × α)) (r x : ℕ), x < r → flipNat s r L x = x
  | [], _, _, _ => rfl
  | .inl _ :: L, r, x, h => flipNat_of_lt L (r + 1) x (by omega)
  | .inr (b, _) :: L, r, x, h => by
    rw [flipNat, Equiv.Perm.mul_apply]
    split_ifs
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      exact flipNat_of_lt L _ _ (by omega)
    · rw [Equiv.Perm.one_apply]
      exact flipNat_of_lt L _ _ (by omega)

/-- Starting one place later moves the exchanges by one place. -/
theorem flipNat_succ : ∀ (L : List (α ⊕ β × α × α)) (r x : ℕ),
    flipNat s (r + 1) L (x + 1) = flipNat s r L x + 1
  | [], _, _ => rfl
  | .inl _ :: L, r, x => flipNat_succ L (r + 1) x
  | .inr (b, _) :: L, r, x => by
    rw [flipNat, flipNat, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    split_ifs
    · rw [show r + 1 + 2 = r + 2 + 1 by rfl, show Equiv.swap (r + 1) (r + 1 + 1) (x + 1) =
        Equiv.swap r (r + 1) x + 1 from ((add_left_injective 1).swap_apply r (r + 1) x)]
      exact flipNat_succ L _ _
    · exact flipNat_succ L _ _

/-- On enough places the two exchanges agree. -/
theorem val_flipPerm {m : ℕ} : ∀ (L : List (α ⊕ β × α × α)) (r : ℕ),
    r + (expand s L).length ≤ m → ∀ i : Fin m, (flipPerm s m r L i : ℕ) = flipNat s r L i
  | [], _, _, _ => rfl
  | .inl _ :: L, r, h, i => val_flipPerm L (r + 1) (by simp [expand] at h; omega) i
  | .inr (b, x, y) :: L, r, h, i => by
    have hl : r + 2 + (expand s L).length ≤ m := by
      simp only [expand] at h; split_ifs at h <;> simp at h <;> omega
    rw [flipPerm, flipNat, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, val_flipPerm L _ hl]
    refine congrArg _ ?_
    by_cases hb : s b = true
    · rw [dif_pos ⟨hb, by omega⟩, if_pos hb]
      exact (Fin.val_injective.swap_apply _ _ i).symm
    · rw [dif_neg fun h => hb h.1, if_neg hb]
      rfl

/-- The word of a choice is the word without choices read at the exchanged places. -/
theorem getElem?_append_expand : ∀ (L : List (α ⊕ β × α × α)) (u : List α) (p : ℕ),
    (u ++ expand s L)[p]? = (u ++ expand (fun _ => false) L)[flipNat s u.length L p]?
  | [], _, _ => rfl
  | .inl a :: L, u, p => by
    simpa [expand, flipNat] using getElem?_append_expand L (u ++ [a]) p
  | .inr (b, x, y) :: L, u, p => by
    have ih := getElem?_append_expand L (u ++ [x, y])
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.cons_append, List.nil_append] at ih
    rw [flipNat, Equiv.Perm.mul_apply]
    by_cases hb : s b = true
    · simp only [expand, if_pos hb, Bool.false_eq_true, if_false]
      refine Eq.trans ?_ (ih _)
      rcases lt_trichotomy p u.length with h | h | h
      · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), List.getElem?_append_left h,
          List.getElem?_append_left h]
      · subst h
        simp
      · obtain rfl | h' := eq_or_ne p (u.length + 1)
        · simp
        · rw [Equiv.swap_apply_of_ne_of_ne (by omega) h', List.getElem?_append_right h.le,
            List.getElem?_append_right h.le]
          obtain ⟨q, hq⟩ : ∃ q, p - u.length = q + 2 := ⟨p - u.length - 2, by omega⟩
          simp [hq]
    · simp only [expand, if_neg hb, Bool.false_eq_true, if_false]
      exact ih p

/-- The word of a choice on the places of the word without choices. -/
theorem getElem?_expand (L : List (α ⊕ β × α × α)) {m : ℕ} (hm : (expand s L).length ≤ m)
    (i : Fin m) :
    (expand s L)[(i : ℕ)]? = (expand (fun _ => false) L)[(flipPerm s m 0 L i : ℕ)]? := by
  rw [val_flipPerm L 0 (by omega)]
  simpa using getElem?_append_expand (s := s) L [] i

/-! ### Signed sums over choices -/

variable {M : Type*} [AddCommGroup M] [Fintype β] [DecidableEq β]

/-- The sign of a choice. -/
def sign (s : β → Bool) : ℤ := ∏ b, if s b then -1 else 1

/-- A value less its value with the bracket `b` chosen the other way. -/
def flipDiff (b : β) (g : (β → Bool) → M) (s : β → Bool) : M :=
  g s - g (Function.update s b (!s b))

/-- The iterated differences along a list of brackets. -/
def flipDiffs : List β → ((β → Bool) → M) → (β → Bool) → M
  | [], g => g
  | b :: l, g => flipDiffs l (flipDiff b g)

omit [AddCommGroup M] in
theorem sign_update_not (s : β → Bool) (b : β) :
    sign (Function.update s b (!s b)) = -sign s := by
  simp only [sign, Fintype.prod_eq_mul_prod_compl b, Function.update_self]
  rw [Finset.prod_congr rfl fun a ha => by
    rw [Function.update_of_ne (by simpa using ha : a ≠ b)]]
  cases s b <;> simp

/-- A difference doubles a signed sum. -/
theorem sum_sign_flipDiff (b : β) (g : (β → Bool) → M) :
    ∑ s, sign s • flipDiff b g s = 2 • ∑ s, sign s • g s := by
  have h : ∑ s, sign s • g (Function.update s b (!s b)) = -∑ s, sign s • g s := by
    have hi : Function.Involutive fun s : β → Bool => Function.update s b (!s b) := fun s => by
      simp
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (hi.toPerm _) fun s => sign s • g
        (Function.update s b (!s b))]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Function.Involutive.coe_toPerm, Function.update_idem, Function.update_self,
      Bool.not_not, Function.update_eq_self, sign_update_not, neg_smul]
  simp only [flipDiff, smul_sub, Finset.sum_sub_distrib, h, sub_neg_eq_add, two_nsmul]

/-- If iterated differences vanish, and `2` kills nothing, the signed sum vanishes. -/
theorem sum_sign_eq_zero (h2 : ∀ x : M, 2 • x = 0 → x = 0) : ∀ (l : List β)
    (g : (β → Bool) → M), (∀ s, flipDiffs l g s = 0) → ∑ s, sign s • g s = 0
  | [], g, hg => Finset.sum_eq_zero fun s _ => by
    rw [show g s = 0 from hg s, smul_zero]
  | b :: l, g, hg => h2 _ <| (sum_sign_flipDiff b g).symm.trans (sum_sign_eq_zero h2 l _ hg)

omit [Fintype β] [DecidableEq β] in
/-- Changing one bracket changes the exchanges of no word without it. -/
theorem flipPerm_congr {t : β → Bool} {m : ℕ} : ∀ (L : List (α ⊕ β × α × α)) (r : ℕ),
    (∀ b ∈ names L, s b = t b) → flipPerm s m r L = flipPerm t m r L
  | [], _, _ => rfl
  | .inl _ :: L, r, h => flipPerm_congr L (r + 1) h
  | .inr (b, _) :: L, r, h => by
    simp only [names, List.forall_mem_cons] at h
    simp only [flipPerm, flipPerm_congr L (r + 2) h.2, h.1]

open LeggedGraph LMO

variable {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}

omit [Fintype β] in
/-- The iterated differences of exchanged forests vanish when there are too few points. -/
theorem flipDiffs_forest_eq_zero : ∀ (L : List (α ⊕ β × α × α)) (r m : ℕ),
    r + (expand (fun _ => false) L).length = m → (names L).Nodup →
    m < 2 * n + (names L).length →
    ∀ Λ : (β → Bool) → LeggedSpace R (Fin m) →+ M,
    (∀ b ∈ names L, ∀ t, Λ (Function.update t b (!t b)) = Λ t) → ∀ s,
    flipDiffs (names L) (fun t => Λ t (mapLegsCls R (flipPerm t m r L) (forest R n m))) s = 0
  | [], r, m, _, _, hlt, Λ, _, s => by
    simp [names, flipDiffs, forest_eq_zero (R := R) (show m < 2 * n by simpa [names] using hlt)]
  | .inl _ :: L, r, m, hm, hnd, hlt, Λ, hΛ, s =>
    flipDiffs_forest_eq_zero L (r + 1) m (by simp [expand] at hm; omega) hnd hlt Λ hΛ s
  | .inr (b, x, y) :: L, r, m, hm, hnd, hlt, Λ, hΛ, s => by
    simp only [expand, Bool.false_eq_true, if_false, List.length_cons] at hm
    simp only [names, List.nodup_cons] at hnd
    simp only [names, List.length_cons] at hlt
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    let p : Fin (m + 1) := ⟨r, by omega⟩
    let Λ' : (β → Bool) → LeggedSpace R (Fin (m + 1)) →+ M := fun t =>
      (if t b then -Λ t else Λ t).comp (graftCls R p).toAddMonoidHom
    have key : ∀ t, flipDiff b (fun t => Λ t (mapLegsCls R (flipPerm t (m + 2) r
        (.inr (b, x, y) :: L)) (forest R n (m + 2)))) t =
        Λ' t (mapLegsCls R (flipPerm t (m + 1) (r + 1) L) (forest R n (m + 1))) := fun t => by
      have hupd : flipPerm (Function.update t b (!t b)) (m + 2) (r + 2) L =
          flipPerm t (m + 2) (r + 2) L := flipPerm_congr _ _ fun c hc =>
        Function.update_of_ne (fun h : c = b => hnd.1 (h ▸ hc)) _ _
      have hgraft : ∀ u, mapLegsCls R (flipPerm t (m + 2) (r + 2) L) (graftCls R p u) =
          graftCls R p (mapLegsCls R (flipPerm t (m + 1) (r + 1) L) u) := fun u => by
        have hlen := length_expand t (fun _ => false) L
        have hp : flipPerm t (m + 1) (r + 1) L p = p := Fin.ext <| by
          rw [val_flipPerm L _ (by omega)]
          exact flipNat_of_lt L _ _ (Nat.lt_succ_self r)
        refine (mapLegsCls_graftCls (π := flipPerm t (m + 1) (r + 1) L) (fun j => ?_) ?_ u).trans
          (by rw [hp])
        · rw [hp]
          refine Fin.ext ?_
          rw [val_flipPerm L _ (by omega)]
          have hrec := val_flipPerm (s := t) L (r + 1) (show _ ≤ m + 1 by omega) j
          rcases lt_or_ge r (j : ℕ) with h | h
          · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, p]; omega), Fin.val_succ,
              flipNat_succ, ← hrec, Fin.succAbove_of_le_castSucc, Fin.val_succ]
            have hge : r ≤ (flipPerm t (m + 1) (r + 1) L j : ℕ) := by
              rw [hrec]
              by_contra hc
              have h' := flipNat_of_lt (s := t) L (r + 1) _
                (show flipNat t (r + 1) L j < r + 1 by omega)
              have := (flipNat t (r + 1) L).injective h'
              omega
            simpa [Fin.le_def, p] using hge
          · have hfix : flipPerm t (m + 1) (r + 1) L j = j := Fin.ext <| by
              rw [hrec]
              exact flipNat_of_lt L _ _ (by omega)
            rw [hfix]
            refine flipNat_of_lt L _ _ ?_
            simp only [Fin.succAbove, p]
            split_ifs <;> simp <;> omega
        · rw [hp]
          refine Fin.ext ?_
          rw [val_flipPerm L _ (by omega)]
          exact flipNat_of_lt L _ _ (by simp [p])
      have hstu : forest R n (m + 2) - mapLegsCls R (Equiv.swap
          (⟨r, by omega⟩ : Fin (m + 2)) ⟨r + 1, by omega⟩) (forest R n (m + 2)) =
          graftCls R p (forest R n (m + 1)) := forest_stu n m p
      simp only [flipDiff, flipPerm, Function.update_self, hupd, hΛ b (by simp [names]),
        Equiv.Perm.mul_def, ← mapLegsCls_trans, Λ']
      have hlt' : r + 1 < m + 2 := by omega
      have hone : mapLegsCls R (1 : Equiv.Perm (Fin (m + 2))) (forest R n (m + 2)) =
          forest R n (m + 2) := mapLegsCls_refl _
      by_cases hb : t b = true
      · simp only [hb, hlt', hone, Bool.not_true, Bool.false_eq_true, and_self, false_and, dif_pos,
          dif_neg, not_false_iff, if_true, AddMonoidHom.coe_comp, Function.comp_apply,
          LinearMap.toAddMonoidHom_coe, AddMonoidHom.neg_apply]
        rw [← map_sub, ← map_sub, ← neg_sub (forest R n (m + 2)), hstu, map_neg, map_neg, hgraft]
      · simp only [hlt', hone, Bool.eq_false_iff.2 hb, Bool.not_false, Bool.false_eq_true,
          and_self, false_and, dif_pos, dif_neg, not_false_iff, if_false, AddMonoidHom.coe_comp,
          Function.comp_apply, LinearMap.toAddMonoidHom_coe]
        rw [← map_sub, ← map_sub, hstu, hgraft]
    rw [names, flipDiffs, funext key]
    refine flipDiffs_forest_eq_zero L (r + 1) (m + 1) (by omega) hnd.2 (by omega) Λ'
      (fun c hc t => ?_) s
    simp only [Λ', hΛ c (List.mem_cons_of_mem _ hc), Function.update_of_ne
      (fun h : b = c => hnd.1 (h ▸ hc))]

/-- The signed sum over the choices of brackets of exchanged forests vanishes when there are fewer
points than `2n` and the number of brackets. -/
theorem sum_sign_forest_eq_zero (h2 : ∀ x : M, 2 • x = 0 → x = 0) (L : List (α ⊕ β × α × α))
    {m : ℕ} (hm : (expand (fun _ => false) L).length = m) (hnd : (names L).Nodup)
    (hlt : m < 2 * n + (names L).length) (Λ : (β → Bool) → LeggedSpace R (Fin m) →+ M)
    (hΛ : ∀ b ∈ names L, ∀ t, Λ (Function.update t b (!t b)) = Λ t) :
    ∑ s, sign s • Λ s (mapLegsCls R (flipPerm s m 0 L) (forest R n m)) = 0 :=
  sum_sign_eq_zero h2 (names L) _
    (flipDiffs_forest_eq_zero L 0 m (by omega) hnd hlt Λ hΛ)

end Canon.FiniteType.BracketWord
