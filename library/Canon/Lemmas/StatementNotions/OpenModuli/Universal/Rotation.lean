/-
The cyclic law of the A∞ relation.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Closing
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Obstruction

/-!
# The A∞ relation of a closed polygon

A disc that feeds a pairing is a closed polygon, and it can be read from each of its corners. If
this holds for all shorter paths, then it holds for the sum of the A∞ relation.

## Main definitions

* `StatementNotions.OpenModuli.Universal.rotated`: a closed path read from its second corner.
* `StatementNotions.OpenModuli.Universal.Rotates`: the cyclic law of a disc.

## Main results

* `StatementNotions.OpenModuli.Universal.closing_relationSum`: the cyclic law of the A∞ relation.
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization OrientedCategory
  ChainFactorization.DerivedExtension

section Lists

variable {Λ : Type*}

/-- The path of a closed polygon read from its second corner. -/
def rotated (P : List Λ) : List Λ := P.drop 1 ++ P.take 1

theorem length_rotated {P : List Λ} (hP : P ≠ []) : (rotated P).length = P.length := by
  have := List.length_pos_iff.2 hP
  rw [rotated, List.length_append, List.length_drop, List.length_take]
  omega

theorem getElem_rotated {P : List Λ} (hP : P ≠ []) {i : ℕ} (hi : i < (rotated P).length) :
    (rotated P)[i] = P[if i + 1 < P.length then i + 1 else 0]'(by
      have := List.length_pos_iff.2 hP
      split_ifs <;> omega) := by
  have := List.length_pos_iff.2 hP
  rw [length_rotated hP] at hi
  simp only [rotated, List.getElem_append, List.length_drop, List.getElem_drop, List.getElem_take]
  split_ifs <;> first | omega | (congr 1; omega)

theorem rotated_outer {P : List Λ} {r s : ℕ} (h : r + 1 + s < P.length) (hs : 2 ≤ s) :
    rotated (outer P (r + 1) s) = outer (rotated P) r s := by
  have hP : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have e := length_outer_eq P h (by omega)
  have hO : outer P (r + 1) s ≠ [] := List.ne_nil_of_length_pos (by omega)
  have e₁ := length_outer_eq (rotated P) (r := r) (s := s)
    (by rw [length_rotated hP]; omega) (by omega)
  refine List.ext_getElem (by rw [length_rotated hO, e, e₁, length_rotated hP]) fun i hi hi' => ?_
  rw [getElem_rotated hO, getElem_outer P h (by omega),
    getElem_outer (rotated P) (by rw [length_rotated hP]; omega) (by omega), getElem_rotated hP]
  congr 1
  rw [length_rotated hO, e] at hi
  split_ifs <;> omega

theorem take_rotated (P : List Λ) {k : ℕ} (hk : k + 1 ≤ P.length) :
    (rotated P).take k = (P.take (k + 1)).drop 1 := by
  rw [rotated, List.take_append_of_le_length (by rw [List.length_drop]; omega), List.drop_take,
    Nat.add_sub_cancel]

theorem drop_rotated (P : List Λ) {k : ℕ} (hk : k + 1 ≤ P.length) :
    (rotated P).drop k = P.drop (k + 1) ++ P.take 1 := by
  rw [rotated, List.drop_append_of_le_length (by rw [List.length_drop]; omega), List.drop_drop,
    add_comm]

theorem block_rotated (P : List Λ) {r s : ℕ} (h : r + 1 + s < P.length) :
    block (rotated P) r s = block P (r + 1) s := by
  rw [← block_take (rotated P) (k := r + s + 1) (by omega), take_rotated P (by omega), block_drop,
    block_take P (by omega), add_comm]

theorem arcs_take_two {P : List Λ} (hP : 2 ≤ P.length) (hQ : rotated P ≠ []) :
    arcs (P.take 2) = [((rotated P).getLast hQ, (rotated P).head hQ)] := by
  obtain _ | ⟨a, _ | ⟨c, P⟩⟩ := P
  · simp at hP
  · simp at hP
  · have h : (rotated (a :: c :: P)).getLast hQ = a := List.getLast_concat (l := c :: P)
    rw [h]
    rfl

theorem arcs_close {P A : List Λ} {k : ℕ} (hP : P ≠ []) (hk : k < P.length)
    (hA : P.drop k ++ P.take 1 = A) : arcs (P.drop k) ++ [(P.getLast hP, P.head hP)] = arcs A := by
  subst hA
  have h : P.take 1 ≠ [] := by simpa using hP
  have h' : P.drop k ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
  have e : arcs (P.take 1) = [] := arcs_eq_nil (List.length_take_le _ _)
  rw [arcs_append _ _ h' h, e, List.getLast_drop, List.head_take]

theorem arcs_take_two_append {P : List Λ} (hP : P ≠ []) (hP' : 2 ≤ P.length) :
    arcs (P.take 2) ++ arcs (rotated P) = arcs P ++ [(P.getLast hP, P.head hP)] := by
  have h := arcs_close (k := 1) hP (by omega) rfl
  rw [rotated, ← h, ← List.append_assoc, arcs_append_drop P 1 (by omega)]

end Lists

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [CommRing K] {d : ℤ}
  {a a' b b' c e e' : List (L × L)}

variable {disc : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶ sequence g.target}

variable (disc) in
theorem agree_closedDisc {P Q : List L} (h : P = Q) (hP : 3 ≤ P.length) (hP' : P ≠ [])
    (hQ : 3 ≤ Q.length) (hQ' : Q ≠ []) :
    Agree (closedDisc disc P hP hP') (closedDisc disc Q hQ hQ') := by
  subst h
  exact Agree.refl _

theorem head_outer (P : List L) {r s : ℕ} (h : r + s < P.length) (h₁ : outer P r s ≠ [])
    (h₂ : P ≠ []) : (outer P r s).head h₁ = P.head h₂ :=
  congrArg (fun l : List (L × L) => (l.head?.getD (P.head h₂, P.head h₂)).1)
    (span_outer P r s h h₁ h₂)

theorem getLast_outer (P : List L) {r s : ℕ} (h : r + s < P.length) (h₁ : outer P r s ≠ [])
    (h₂ : P ≠ []) : (outer P r s).getLast h₁ = P.getLast h₂ :=
  congrArg (fun l : List (L × L) => (l.head?.getD (P.head h₂, P.head h₂)).2)
    (span_outer P r s h h₁ h₂)

theorem arcs_outer_close (P : List L) {r s : ℕ} (h : r + s < P.length) (h₁ : outer P r s ≠ [])
    (hP : P ≠ []) : (arcs (P.take (r + 1)) ++ [span (block P r s) (block_ne_nil P r s h)]) ++
      (arcs (P.drop (r + s)) ++ [(P.getLast hP, P.head hP)]) = arcs (outer P r s) ++
        [((outer P r s).getLast h₁, (outer P r s).head h₁)] := by
  rw [← List.append_assoc, arcs_outer P r s h, head_outer P h h₁ hP, getLast_outer P h h₁ hP]

variable (disc) in
theorem closing_relationTerm (P : List L) (hP : 3 ≤ P.length) (hP' : P ≠ []) {r s : ℕ}
    (h : r + s < P.length) (hs : 2 ≤ s) (hs' : s + 2 ≤ P.length) (h₁ : outer P r s ≠ []) :
    Agree (closing disc (p := P.head hP') (q := P.getLast hP')
        (relationTerm disc P hP r s h hs hs'))
      (between (arcs (P.take (r + 1))) (disc (.mult (block P r s) (length_block P r s h hs)))
        (arcs (P.drop (r + s)) ++ [(P.getLast hP', P.head hP')]) ≫
          same (arcs_outer_close P h h₁ hP') ≫
            closedDisc disc (outer P r s) (length_outer P r s h hs') h₁) := by
  refine (Agree.of_eq ((congrArg (closing disc (p := P.head hP') (q := P.getLast hP'))
    (relationTerm_eq disc P hP r s h hs hs')).trans (closing_comp _ _))).trans (Agree.comp ?_ ?_)
  · exact ((agree_blockMap disc P r s h hs).right rfl).trans (right_between _)
  · refine Agree.trans ?_ (agree_same_comp _ _).symm
    exact Agree.closing (head_outer P h h₁ hP').symm (getLast_outer P h h₁ hP').symm
      (agree_comp_same _ _)

variable (disc) in
/-- The rule for a closed disc read from its second corner. -/
def Rotates (P : List L) (h : 3 ≤ P.length) (hP : P ≠ []) (h' : 3 ≤ (rotated P).length)
    (hP' : rotated P ≠ []) : Prop :=
  ∀ e, Agree (closedDisc disc P h hP) (((P.length : ℤ) - 1).negOnePow •
    (perm (IntervalPerm.swap (arcs (P.take 2)) (arcs (rotated P))) ≫ same e ≫
      closedDisc disc (rotated P) h' hP'))

variable (disc) in
theorem closing_relationTerm_rotated (P : List L) (hP : 3 ≤ P.length) (hP' : P ≠ []) {r s : ℕ}
    (h : (r + 1) + s < P.length) (hs : 2 ≤ s) (hs' : s + 2 ≤ P.length)
    (hQ : 3 ≤ (rotated P).length) (hQ' : rotated P ≠ []) (h₁ : r + s < (rotated P).length)
    (h₂ : s + 2 ≤ (rotated P).length) {h₃ h₄ h₅ h₆}
    (hO : Rotates disc (outer P (r + 1) s) h₃ h₄ h₅ h₆)
    (e : arcs (rotated P) ++ arcs (P.take 2) =
      arcs (rotated P) ++ [((rotated P).getLast hQ', (rotated P).head hQ')]) :
    Agree (closing disc (p := P.head hP') (q := P.getLast hP')
        (relationTerm disc P hP (r + 1) s h hs hs'))
      (((P.length : ℤ) - s).negOnePow • (perm (IntervalPerm.swap (arcs (P.take 2))
        (arcs (rotated P))) ≫ same e ≫ closing disc (p := (rotated P).head hQ')
          (q := (rotated P).getLast hQ') (relationTerm disc (rotated P) hQ r s h₁ hs h₂))) := by
  have E₁ : arcs (P.take (r + 1 + 1)) = arcs (P.take 2) ++ arcs ((rotated P).take (r + 1)) :=
    (arcs_append_of (r := 1) (by rw [List.length_take]; omega)
      (by rw [List.take_take, min_eq_left (by omega)]) (take_rotated P (by omega)).symm).symm
  have E₂ : arcs (P.drop (r + 1 + s)) ++ [(P.getLast hP', P.head hP')] =
      arcs ((rotated P).drop (r + s)) :=
    arcs_close hP' h (by rw [drop_rotated P (by omega)]; congr 2; omega)
  have E₃ : block P (r + 1) s = block (rotated P) r s := (block_rotated P h).symm
  have E₄ : rotated (outer P (r + 1) s) = outer (rotated P) r s := rotated_outer h hs
  have E₅ : arcs (P.take 2) = [((rotated P).getLast hQ', (rotated P).head hQ')] :=
    arcs_take_two (by omega) hQ'
  have E₆ : outer (rotated P) r s ≠ [] := E₄ ▸ h₆
  have E₇ : (outer P (r + 1) s).take 2 = P.take 2 := take_outer P (by omega) h (by omega)
  have H₂ : Agree (between (arcs (P.take (r + 1 + 1))) (disc (.mult (block P (r + 1) s)
      (length_block P (r + 1) s h hs))) (arcs (P.drop (r + 1 + s)) ++
        [(P.getLast hP', P.head hP')])) (beside (arcs (P.take 2))
          (between (arcs ((rotated P).take (r + 1))) (disc (.mult (block (rotated P) r s)
            (length_block (rotated P) r s h₁ hs))) (arcs ((rotated P).drop (r + s))))) :=
    (Agree.between E₁ (agree_mult disc E₃ _ _) E₂).trans (agree_beside_between _).symm
  have H₃ := closing_relationTerm disc (rotated P) hQ hQ' h₁ hs h₂ E₆
  have H₄ := hO (congrArg (_ ++ ·) (arcs_take_two (by omega) h₆))
  rw [show ((outer P (r + 1) s).length : ℤ) - 1 = P.length - s by
    rw [length_outer_eq P h (by omega)]; omega] at H₄
  refine (closing_relationTerm disc P hP hP' h hs hs' h₄).trans (H₂.rotate H₄
    (congrArg arcs E₇) ?_ ?_ (arcs_eq_block _ _ _ h₁) _ e)
  · exact arcs_outer_of h₁ rfl rfl rfl E₄.symm _
  · refine H₃.trans (Agree.comp_same ?_ (agree_closedDisc disc E₄.symm _ _ _ _) _ _)
    exact (Agree.between rfl (Agree.refl _) (congrArg _ E₅.symm)).trans (right_between _).symm

theorem closing_relationTerm_first (hswap : ∀ p q, pairing disc p q =
      perm (IntervalPerm.swap [(p, q)] [(q, p)]) ≫ pairing disc q p)
    (hdisc : ∀ g, disc g ∈ homDeg _ _ (g.deg d)) (P : List L) (hP : 3 ≤ P.length) (hP' : P ≠ [])
    {s r' s' : ℕ} (h : 0 + s < P.length) (hs : 2 ≤ s) (hs' : s + 2 ≤ P.length)
    (hQ : 3 ≤ (rotated P).length) (hQ' : rotated P ≠ []) (hr : r' + 1 = s) (ht : s' + s = P.length)
    (h₁ : r' + s' < (rotated P).length) (h₂ : 2 ≤ s') (h₂' : s' + 2 ≤ (rotated P).length)
    {h₃ h₄ h₅ h₆} (hO : Rotates disc (outer P 0 s) h₃ h₄ h₅ h₆) {h₇ h₈ h₉ h₁₀}
    (hB : Rotates disc (block P 0 s) h₇ h₈ h₉ h₁₀)
    (e : arcs (rotated P) ++ arcs (P.take 2) =
      arcs (rotated P) ++ [((rotated P).getLast hQ', (rotated P).head hQ')]) :
    Agree (closing disc (p := P.head hP') (q := P.getLast hP')
        (relationTerm disc P hP 0 s h hs hs'))
      ((((P.length : ℤ) - s).negOnePow * (((P.length : ℤ) - s - 2) * (s - 2)).negOnePow) •
        (s : ℤ).negOnePow • (perm (IntervalPerm.swap (arcs (P.take 2)) (arcs (rotated P))) ≫
          same e ≫ closing disc (p := (rotated P).head hQ') (q := (rotated P).getLast hQ')
            (relationTerm disc (rotated P) hQ r' s' h₁ h₂ h₂'))) := by
  have e₁ := length_outer_eq P h (by omega)
  have e₂ := length_block_eq P h
  have e₃ := length_rotated h₄
  have E₀ : rotated (outer P 0 s) = P.drop s ++ P.take 1 := by
    rw [rotated, drop_outer P (q := s) one_pos (by omega) h (by omega),
      take_outer P (by omega) h (by omega)]
  have E₁ : block (rotated P) r' s' = rotated (outer P 0 s) := by
    rw [E₀, block, drop_rotated P (by omega), hr, List.take_of_length_le (by
      rw [List.length_append, List.length_drop, List.length_take]; omega)]
  have E₂ : outer (rotated P) r' s' = rotated (block P 0 s) := by
    rw [outer, take_rotated P (by omega), drop_rotated P (by omega),
      List.drop_eq_nil_of_le (as := P) (by omega), rotated, block, List.drop_zero, List.take_take,
      min_eq_left (by omega), hr, List.nil_append]
  have E₃ : arcs (P.take 2) = [((rotated P).getLast hQ', (rotated P).head hQ')] :=
    arcs_take_two (by omega) hQ'
  have E₄ : arcs (P.drop (0 + s)) ++ [(P.getLast hP', P.head hP')] =
      arcs (rotated (outer P 0 s)) := arcs_close hP' h (by rw [E₀, zero_add])
  have E₅ : arcs (P.take (0 + 1)) = [] := arcs_eq_nil (List.length_take_le _ _)
  have E₆ : arcs (block P 0 s) = arcs (P.take 2) ++ arcs ((rotated P).take (r' + 1)) :=
    (arcs_append_of (r := 1) (by omega) (by rw [block, List.take_take, min_eq_left (by omega)]; rfl)
      (by rw [take_rotated P (by omega), hr]; rfl)).symm
  have E₇ : arcs ((rotated P).drop (r' + s')) = [] :=
    arcs_eq_nil (by rw [List.length_drop, length_rotated hP']; omega)
  have F₁ : (rotated (outer P 0 s)).head h₆ = (block P 0 s).getLast h₈ := by
    rw [List.head_eq_getElem, List.getLast_eq_getElem, getElem_rotated h₄, getElem_block]
    simp only [e₁, e₂]
    rw [getElem_outer P h (by omega)]
    congr 1
    split_ifs <;> omega
  have F₂ : (rotated (outer P 0 s)).getLast h₆ = (block P 0 s).head h₈ := by
    rw [List.head_eq_getElem, List.getLast_eq_getElem, getElem_rotated h₄, getElem_block]
    simp only [e₁, e₃]
    rw [getElem_outer P h (by omega)]
    congr 1
    split_ifs <;> omega
  let f := disc (.mult (rotated (outer P 0 s)) h₅)
  let g := disc (.mult (block P 0 s) h₇)
  have hf : f ∈ homDeg _ _ ((P.length : ℤ) - s - 2) := by
    have := hdisc (.mult (rotated (outer P 0 s)) h₅)
    rwa [Disc.deg, e₃, e₁, show ((P.length + 1 - s : ℕ) : ℤ) - 3 = P.length - s - 2 by omega]
      at this
  have hg : g ∈ homDeg _ _ ((s : ℤ) - 2) := by
    have := hdisc (.mult (block P 0 s) h₇)
    rwa [Disc.deg, e₂, show ((s + 1 : ℕ) : ℤ) - 3 = s - 2 by push_cast; ring] at this
  have H₂ := hO (congrArg (_ ++ ·) (arcs_take_two (by omega) h₆))
  rw [show ((outer P 0 s).length : ℤ) - 1 = P.length - s by rw [e₁]; omega] at H₂
  have hx : arcs ((outer P 0 s).take 2) = [((block P 0 s).head h₈, (block P 0 s).getLast h₈)] := by
    rw [arcs_take_two (by omega) h₆, F₁, F₂]
  have H₃ := exchange_closing hswap hf hg F₁ F₂ hx rfl _
    (by rw [← arcs_take_two_append h₄ (by omega), hx]; rfl) (by rw [F₁, F₂]) H₂
  have H₄ := hB (congrArg (_ ++ ·) (arcs_take_two (by omega) h₁₀))
  rw [show ((block P 0 s).length : ℤ) - 1 = s by rw [e₂]; push_cast; ring] at H₄
  have H₅ : Agree (beside (arcs (block P 0 s)) f)
      (beside (arcs (P.take 2)) (between (arcs ((rotated P).take (r' + 1))) f [])) :=
    (agree_beside f).trans
      ((Agree.between E₆ (Agree.refl f) rfl).trans (agree_beside_between f).symm)
  have H₆ := closing_relationTerm disc (rotated P) hQ hQ' h₁ h₂ h₂' (E₂ ▸ h₁₀)
  refine (closing_relationTerm disc P hP hP' h hs hs' h₄).trans (Agree.trans ?_
    (H₃.trans (Agree.smul (H₅.rotate H₄ ?_ ?_ ?_ ?_ _ e) _)))
  · exact Agree.comp_same (Agree.between E₅ (Agree.refl _) E₄) (Agree.refl _) _ _
  · rw [block, List.take_take, min_eq_left (by omega)]
    rfl
  · exact (arcs_outer_of h₁ rfl E₁ rfl E₂ h₆).trans (congrArg (_ ++ ·) E₇)
  · refine H₆.trans (Agree.comp_same ?_ (agree_closedDisc disc E₂ _ _ _ _) _ _)
    exact (Agree.between rfl (agree_mult disc E₁ _ _) (by rw [E₇, E₃])).trans (right_between _).symm
  · exact (arcs_eq_block_of h₁ rfl E₁ rfl).trans (congrArg (_ ++ ·) E₇)

/-- The blocks of a closed path and those of the same path read from its second corner. -/
theorem sum_rotate {M : Type*} [AddCommMonoid M] (N : ℕ) (F G : ℕ → ℕ → M)
    (hF : ∀ r s, ¬(r + s < N ∧ 2 ≤ s ∧ s + 2 ≤ N) → F r s = 0)
    (hG : ∀ r s, ¬(r + s < N ∧ 2 ≤ s ∧ s + 2 ≤ N) → G r s = 0)
    (h₁ : ∀ r s, r + 1 + s < N → 2 ≤ s → s + 2 ≤ N → F (r + 1) s = G r s)
    (h₂ : ∀ s, 2 ≤ s → s + 2 ≤ N → F 0 s = G (s - 1) (N - s)) :
    ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, F r s =
      ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, G r s := by
  let i : ℕ × ℕ → ℕ × ℕ := fun (r, s) => if r + s < N ∧ 2 ≤ s ∧ s + 2 ≤ N then
    if r = 0 then (s - 1, N - s) else (r - 1, s) else (r, s)
  let j : ℕ × ℕ → ℕ × ℕ := fun (r, s) => if r + s < N ∧ 2 ≤ s ∧ s + 2 ≤ N then
    if r + s + 1 = N then (0, N - s) else (r + 1, s) else (r, s)
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' i j ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨r, s⟩ h <;>
    simp only [Finset.mem_product, Finset.mem_range] at h
  · simp only [i, Finset.mem_product, Finset.mem_range]
    split_ifs <;> simp only [] <;> omega
  · simp only [j, Finset.mem_product, Finset.mem_range]
    split_ifs <;> simp only [] <;> omega
  · by_cases h' : r + s < N ∧ 2 ≤ s ∧ s + 2 ≤ N
    · rcases r with _ | r
      · simp only [i, j, if_pos h', if_true]
        rw [if_pos (by omega), if_pos (by omega)]
        simp only [Prod.mk.injEq, true_and]
        omega
      · simp only [i, j, if_pos h', if_neg (Nat.succ_ne_zero r), Nat.add_sub_cancel]
        rw [if_pos (by omega), if_neg (by omega)]
    · simp only [i, j, if_neg h']
  · by_cases h' : r + s < N ∧ 2 ≤ s ∧ s + 2 ≤ N
    · by_cases h'' : r + s + 1 = N
      · simp only [i, j, if_pos h', if_pos h'', if_true]
        rw [if_pos (by omega)]
        simp only [Prod.mk.injEq]
        omega
      · simp only [i, j, if_pos h', if_neg h'']
        rw [if_pos (by omega), if_neg (by omega)]
        simp only [Prod.mk.injEq, and_true]
        omega
    · simp only [i, j, if_neg h']
  · by_cases h' : r + s < N ∧ 2 ≤ s ∧ s + 2 ≤ N
    · rcases r with _ | r
      · simp only [i, if_pos h', if_true]
        exact h₂ s h'.2.1 h'.2.2
      · simp only [i, if_pos h', if_neg (Nat.succ_ne_zero r), Nat.add_sub_cancel]
        exact h₁ r s h'.1 h'.2.1 h'.2.2
    · simp only [i, if_neg h', hF r s h', hG r s h']

theorem smul_comp_assoc {X Y Z W V : ChainCategory S K d} (σ : ℤˣ) (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ W) (k : W ⟶ V) : (σ • (f ≫ g ≫ h)) ≫ k = σ • (f ≫ g ≫ h ≫ k) := by
  rw [Linear.units_smul_comp, Category.assoc, Category.assoc]

theorem smul_comp_smul {X Y Z W V : ChainCategory S K d} {ε τ ε' σ : ℤˣ} (H : ε * τ = ε' * σ)
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (k : W ⟶ V) :
    ε • (f ≫ (τ • (g ≫ h ≫ k))) = ε' • ((σ • (f ≫ g ≫ h)) ≫ k) := by
  rw [Linear.comp_units_smul, smul_comp_assoc, smul_smul, smul_smul, H]

variable (disc) in
theorem closing_relationSum (hswap : ∀ p q, pairing disc p q =
      perm (IntervalPerm.swap [(p, q)] [(q, p)]) ≫ pairing disc q p)
    (hdisc : ∀ g, disc g ∈ homDeg _ _ (g.deg d)) (P : List L) (hP : 3 ≤ P.length) (hP' : P ≠ [])
    (hQ : 3 ≤ (rotated P).length) (hQ' : rotated P ≠ []) (hR : ∀ (Q : List L) h₃ h₄ h₅ h₆,
      Q.length < P.length → Rotates disc Q h₃ h₄ h₅ h₆) :
    closing disc (p := P.head hP') (q := P.getLast hP') (relationSum disc P hP) =
      ((P.length : ℤ) - 1).negOnePow • (same (arcs_take_two_append hP' (by omega)).symm ≫
        perm (IntervalPerm.swap (arcs (P.take 2)) (arcs (rotated P))) ≫
          same (congrArg (_ ++ ·) (arcs_take_two (by omega) hQ')) ≫
            closing disc (p := (rotated P).head hQ') (q := (rotated P).getLast hQ')
              (relationSum disc (rotated P) hQ)) := by
  have e := length_rotated hP'
  let φ := closingHom disc (arcs P) (P.head hP') (P.getLast hP')
  let σ := ((P.length : ℤ) - 1).negOnePow
  let ψ := (Preadditive.leftComp (sequence []) (σ •
      (same (arcs_take_two_append hP' (by omega)).symm ≫
        perm (IntervalPerm.swap (arcs (P.take 2)) (arcs (rotated P))) ≫
          same (congrArg (_ ++ ·) (arcs_take_two (by omega) hQ'))))).comp
            (closingHom disc (arcs (rotated P)) ((rotated P).head hQ') ((rotated P).getLast hQ'))
  refine (map_relationSum disc P hP φ le_rfl).trans (Eq.trans ?_
    ((map_relationSum disc (rotated P) hQ ψ e.le).symm.trans ?_))
  · refine sum_rotate P.length _ _ (fun r s h => dif_neg h) (fun r s h => dif_neg (by rwa [e]))
      (fun r s h hs hs' => ?_) fun s hs hs' => ?_
    · rw [dif_pos ⟨h, hs, hs'⟩, dif_pos (by omega)]
      have e₁ := length_outer_eq P h (by omega)
      have h₁ : outer P (r + 1) s ≠ [] := List.ne_nil_of_length_pos (by omega)
      have e₂ := length_rotated h₁
      have H := (closing_relationTerm_rotated disc P hP hP' h hs hs' hQ hQ' (by omega) (by omega)
        (hR (outer P (r + 1) s) (by omega) h₁ (by omega) (List.ne_nil_of_length_pos (by omega))
          (by omega)) (congrArg (_ ++ ·) (arcs_take_two (by omega) hQ'))).eq_same
            (arcs_take_two_append hP' (by omega)).symm
      refine (congrArg (_ • ·) H).trans (smul_comp_smul ?_ _ _ _ _)
      rw [← Int.negOnePow_add, ← Int.negOnePow_add, e, Int.negOnePow_eq_iff]
      refine ⟨1 - s, ?_⟩
      push_cast
      ring
    · have h : 0 + s < P.length := by omega
      rw [dif_pos ⟨h, hs, hs'⟩, dif_pos (by omega)]
      have e₁ := length_outer_eq P h (by omega)
      have e₂ := length_block_eq P h
      have h₁ : outer P 0 s ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h₂ : block P 0 s ≠ [] := List.ne_nil_of_length_pos (by omega)
      have e₃ := length_rotated h₁
      have e₄ := length_rotated h₂
      have H := (closing_relationTerm_first hswap hdisc P hP hP' h hs hs' hQ hQ' (r' := s - 1)
        (s' := P.length - s) (by omega) (by omega) (by omega) (by omega) (by omega)
          (hR (outer P 0 s) (by omega) h₁ (by omega) (List.ne_nil_of_length_pos (by omega))
            (by omega)) (hR (block P 0 s) (by omega) h₂ (by omega)
              (List.ne_nil_of_length_pos (by omega)) (by omega))
                (congrArg (_ ++ ·) (arcs_take_two (by omega) hQ')))
      rw [smul_smul] at H
      refine (congrArg (_ • ·) (H.eq_same (arcs_take_two_append hP' (by omega)).symm)).trans
        (smul_comp_smul ?_ _ _ _ _)
      rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, e,
        Int.negOnePow_eq_iff]
      refine ⟨s * P.length - s - s * s - P.length + 3, ?_⟩
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
  · exact smul_comp_assoc _ _ _ _ _

end StatementNotions.OpenModuli.Universal

end
