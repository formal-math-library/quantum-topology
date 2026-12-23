/-
Units in the A∞ relation.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Obstruction

/-!
# Units in the A∞ relation

A unit that is inserted into a summand of the A∞ relation of a path gives zero or the disc of the
path without the repeated object, if units do so on the shorter paths.

## Main definitions

* `StatementNotions.OpenModuli.Universal.unitMap`: the unit inserted into a path.
* `StatementNotions.OpenModuli.Universal.IsUnital`: the unit laws on short paths.

## Main results

* `StatementNotions.OpenModuli.Universal.unitMap_relationTerm`: units in a summand of the relation.
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization OrientedCategory
  ChainFactorization.DerivedExtension

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [CommRing K] {d : ℤ}
  {a b c e : List (L × L)}
  (disc : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶ sequence g.target)

/-- The unit at the object of index `i`, inserted into a path. -/
def unitMap (P : List L) (i : ℕ) (hi : i + 1 < P.length) (e : P[i] = P[i + 1]) :
    (sequence (arcs (P.take (i + 1)) ++ arcs (P.drop (i + 1))) : ChainCategory S K d) ⟶
      sequence (arcs P) :=
  same (congrArg (· ++ _) (List.append_nil _).symm) ≫
    between (arcs (P.take (i + 1))) (disc (.unit P[i])) (arcs (P.drop (i + 1))) ≫
      same (nil_append_arcs_unit P i hi e)

theorem agree_unitMap (P : List L) (i : ℕ) (hi : i + 1 < P.length) (e : P[i] = P[i + 1]) :
    Agree (unitMap disc P i hi e)
      (between (arcs (P.take (i + 1))) (disc (.unit P[i])) (arcs (P.drop (i + 1)))) :=
  (agree_same_comp _ _).trans (agree_comp_same _ _)

theorem unitDisc_eq (P : List L) (h : 3 ≤ P.length) (i : ℕ) (hi : i + 1 < P.length)
    (e : P[i] = P[i + 1]) :
    unitDisc disc P h i hi e = unitMap disc P i hi e ≫ disc (.mult P h) :=
  ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

variable {disc}

theorem agree_unit {x y : L} (h : x = y) : Agree (disc (.unit x)) (disc (.unit y)) := by
  subst h
  exact Agree.refl _

theorem arcs_unit_of {P A B : List L} {i : ℕ} {x : L} (hi : i + 1 < P.length)
    (e : P[i] = P[i + 1]) (hA : P.take (i + 1) = A) (hB : P.drop (i + 1) = B) (hx : P[i] = x) :
    arcs P = (arcs A ++ [(x, x)]) ++ arcs B := by
  subst hA hB hx
  exact (nil_append_arcs_unit P i hi e).symm

/-- A unit before the block on which a disc operates. -/
theorem unitMap_blockMap_left (hdisc : ∀ g, disc g ∈ homDeg _ _ (g.deg d)) (P : List L)
    {i r s : ℕ} (hi : i + 1 < P.length) (e : P[i] = P[i + 1]) (h : r + s < P.length) (hs : 2 ≤ s)
    (hr : i < r) (hi' : i + 1 < (outer P r s).length)
    (e' : (outer P r s)[i] = (outer P r s)[i + 1]) :
    ∃ k, Agree (unitMap disc P i hi e ≫ blockMap disc P r s h hs)
      (between (arcs (P.take (i + 1)) ++ arcs ((P.take (r + 1)).drop (i + 1)))
        (disc (.mult (block P r s) (length_block P r s h hs))) (arcs (P.drop (r + s))) ≫ same k ≫
          unitMap disc (outer P r s) i hi' e') := by
  let c := arcs (P.take (i + 1))
  let m := arcs ((P.take (r + 1)).drop (i + 1))
  let t := arcs (P.drop (r + s))
  have E₁ : arcs (P.drop (i + 1)) = (m ++ arcs (block P r s)) ++ t :=
    arcs_eq_block_of (r := r - i - 1) (s := s) (by rw [List.length_drop]; omega)
      (by rw [List.drop_take]; congr 1; omega) (by rw [block_drop]; congr 1; omega)
      (by rw [List.drop_drop]; congr 1; omega)
  have E₂ : arcs (P.take (r + 1)) = (c ++ [(P[i], P[i])]) ++ m :=
    arcs_unit_of (i := i) (by rw [List.length_take]; omega)
      (by rwa [List.getElem_take, List.getElem_take])
      (by rw [List.take_take, min_eq_left (by omega)]) rfl (List.getElem_take ..)
  have E₃ : arcs ((outer P r s).drop (i + 1)) =
      (m ++ [span (block P r s) (block_ne_nil P r s h)]) ++ t :=
    arcs_outer_of (P := P.drop (i + 1)) (r := r - i - 1) (s := s)
      (by rw [List.length_drop]; omega) (by rw [List.drop_take]; congr 1; omega)
      (by rw [block_drop]; congr 1; omega) (by rw [List.drop_drop]; congr 1; omega)
      (by rw [outer_drop P (by omega)]; congr 2; omega) _
  have E₄ : (outer P r s).take (i + 1) = P.take (i + 1) := take_outer P (by omega) h (by omega)
  have E₅ : (outer P r s)[i] = P[i] := by
    rw [getElem_outer P h (by omega)]
    congr 1
    split_ifs <;> omega
  have key := between_exchange (c := c) (e := m) (e' := t) (hdisc (.unit P[i]))
    (hdisc (.mult (block P r s) (length_block P r s h hs)))
    (by simp only [List.append_assoc]) (by simp only [List.append_assoc])
  rw [show Disc.deg d (.unit P[i]) = 0 from rfl, zero_mul, Int.negOnePow_zero, one_smul] at key
  have k : ((c ++ m) ++ [span (block P r s) (block_ne_nil P r s h)]) ++ t =
      arcs ((outer P r s).take (i + 1)) ++ arcs ((outer P r s).drop (i + 1)) := by
    rw [E₄, E₃]
    simp only [List.append_assoc, c]
  refine ⟨k, ?_⟩
  refine (Agree.comp ((agree_unitMap disc P i hi e).trans (.between rfl (.refl _) E₁))
    ((agree_blockMap disc P r s h hs).trans ((Agree.between E₂ (.refl _) rfl).trans
      (agree_same_comp _ _).symm))).trans (key.trans (Agree.comp_same ?_ ?_ _ _))
  · exact Agree.between (congrArg (· ++ m) (List.append_nil c)) (.refl _) rfl
  · exact ((agree_unitMap disc (outer P r s) i hi' e').trans
      (.between (congrArg arcs E₄) (agree_unit E₅) E₃)).symm

/-- A unit after the block on which a disc operates. -/
theorem unitMap_blockMap_right (hdisc : ∀ g, disc g ∈ homDeg _ _ (g.deg d)) (P : List L)
    {i j r s : ℕ} (hi : i + 1 < P.length) (e : P[i] = P[i + 1]) (h : r + s < P.length) (hs : 2 ≤ s)
    (hr : r + s ≤ i) (hj : j + s = i + 1) (hi' : j + 1 < (outer P r s).length)
    (e' : (outer P r s)[j] = (outer P r s)[j + 1]) :
    ∃ k, Agree (unitMap disc P i hi e ≫ blockMap disc P r s h hs)
      (between (arcs (P.take (r + 1))) (disc (.mult (block P r s) (length_block P r s h hs)))
        (arcs ((P.take (i + 1)).drop (r + s)) ++ arcs (P.drop (i + 1))) ≫ same k ≫
          unitMap disc (outer P r s) j hi' e') := by
  let c := arcs (P.take (r + 1))
  let m := arcs ((P.take (i + 1)).drop (r + s))
  let t := arcs (P.drop (i + 1))
  have E₁ : arcs (P.take (i + 1)) = (c ++ arcs (block P r s)) ++ m :=
    arcs_eq_block_of (r := r) (s := s) (by rw [List.length_take]; omega)
      (by rw [List.take_take, min_eq_left (by omega)]) (block_take P (by omega)) rfl
  have E₂ : arcs (P.drop (r + s)) = (m ++ [(P[i], P[i])]) ++ t := by
    refine arcs_unit_of (i := i - (r + s)) (by rw [List.length_drop]; omega) ?_
      (by rw [List.drop_take]; congr 1; omega) (by rw [List.drop_drop]; congr 1; omega) ?_
    · simp only [List.getElem_drop]
      convert e using 2 <;> omega
    · simp only [List.getElem_drop]
      congr 1
      omega
  have E₃ : arcs ((outer P r s).take (j + 1)) =
      (c ++ [span (block P r s) (block_ne_nil P r s h)]) ++ m :=
    arcs_outer_of (P := P.take (i + 1)) (r := r) (s := s) (by rw [List.length_take]; omega)
      (by rw [List.take_take, min_eq_left (by omega)]) (block_take P (by omega)) rfl
      (outer_take P (by omega) (by omega) (by omega) (by omega)) _
  have E₄ : (outer P r s).drop (j + 1) = P.drop (i + 1) :=
    drop_outer P (by omega) (by omega) h (by omega)
  have E₅ : (outer P r s)[j] = P[i] := by
    rw [getElem_outer P h (by omega)]
    congr 1
    split_ifs <;> omega
  have key := between_exchange (c := c) (e := m) (e' := t)
    (hdisc (.mult (block P r s) (length_block P r s h hs))) (hdisc (.unit P[i]))
    (by simp only [List.append_assoc]) (by simp only [List.append_assoc])
  rw [show Disc.deg d (.unit P[i]) = 0 from rfl, mul_zero, Int.negOnePow_zero, one_smul] at key
  have k : (c ++ [span (block P r s) (block_ne_nil P r s h)]) ++ (m ++ t) =
      arcs ((outer P r s).take (j + 1)) ++ arcs ((outer P r s).drop (j + 1)) := by
    rw [E₄, E₃]
    simp only [List.append_assoc, t]
  refine ⟨k, ?_⟩
  refine (Agree.comp ((agree_unitMap disc P i hi e).trans (.between E₁ (.refl _) rfl))
    ((agree_blockMap disc P r s h hs).trans ((Agree.between rfl (.refl _) E₂).trans
      (agree_same_comp _ _).symm))).trans (key.symm.trans (Agree.comp_same ?_ ?_ _ _))
  · exact Agree.between rfl (.refl _) (congrArg (· ++ t) (List.append_nil m))
  · exact ((agree_unitMap disc (outer P r s) j hi' e').trans
      (.between E₃ (agree_unit E₅) (congrArg arcs E₄))).symm

/-- A unit in the block on which a disc operates. -/
theorem unitMap_blockMap_mid (P : List L) {i j r s : ℕ} (hi : i + 1 < P.length)
    (e : P[i] = P[i + 1]) (h : r + s < P.length) (hs : 2 ≤ s) (hr : i < r + s) (hj : r + j = i)
    (hi' : j + 1 < (block P r s).length) (e' : (block P r s)[j] = (block P r s)[j + 1]) :
    Agree (unitMap disc P i hi e ≫ blockMap disc P r s h hs)
      (between (arcs (P.take (r + 1))) (unitDisc disc (block P r s) (length_block P r s h hs) j hi'
        e') (arcs (P.drop (r + s)))) := by
  rw [unitDisc_eq]
  refine Agree.trans (Agree.comp ?_ (agree_blockMap disc P r s h hs))
    (Agree.of_eq (between_comp _ _).symm)
  refine (agree_unitMap disc P i hi e).trans (Agree.trans ?_ ((Agree.between rfl
    (agree_unitMap disc (block P r s) j hi' e') rfl).trans (between_between _)).symm)
  refine Agree.between ?_ (agree_unit ?_) ?_
  · exact (arcs_append_of (r := r) (by rw [List.length_take]; omega)
      (by rw [List.take_take, min_eq_left (by omega)])
      (by rw [block, List.take_take, List.drop_take]; congr 1; omega)).symm
  · rw [getElem_block]
    congr 1
    omega
  · exact (arcs_append_of (r := r + s - (i + 1)) (by rw [List.length_drop]; omega)
      (by rw [block, List.drop_take, List.drop_drop]; congr 2 <;> omega)
      (by rw [List.drop_drop]; congr 1; omega)).symm

/-- Units of the short paths are identities. -/
def IsUnital (disc : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶ sequence g.target)
    (n : ℕ) : Prop :=
  (∀ (Q : List L) (hQ : 3 ≤ Q.length) (hQ' : Q ≠ []) (j : ℕ) (hj : j + 1 < Q.length)
    (e : Q[j] = Q[j + 1]), Q.length = 3 →
      Agree (unitDisc disc Q hQ j hj e) (𝟙 (sequence [span Q hQ']))) ∧
  ∀ (Q : List L) (hQ : 3 ≤ Q.length) (j : ℕ) (hj : j + 1 < Q.length) (e : Q[j] = Q[j + 1]),
    4 ≤ Q.length → Q.length < n → unitDisc disc Q hQ j hj e = 0

theorem unitMap_relationTerm (hdisc : ∀ g, disc g ∈ homDeg _ _ (g.deg d)) (P : List L)
    (hP : 3 ≤ P.length) (hU : IsUnital disc P.length) {i r s : ℕ} (hi : i + 1 < P.length)
    (e : P[i] = P[i + 1]) (h : r + s < P.length) (hs : 2 ≤ s) (hs' : s + 2 ≤ P.length)
    (h' : 3 ≤ (P.eraseIdx (i + 1)).length) :
    unitMap disc P i hi e ≫ relationTerm disc P hP r s h hs hs' = 0 ∨
      Agree (unitMap disc P i hi e ≫ relationTerm disc P hP r s h hs hs')
        (disc (.mult (P.eraseIdx (i + 1)) h')) := by
  have e₁ := length_outer_eq P h (by omega)
  have e₂ := length_block_eq P h
  have e₃ : (P.eraseIdx (i + 1)).length = P.length - 1 := List.length_eraseIdx_of_lt hi
  have H : Agree (unitMap disc P i hi e ≫ relationTerm disc P hP r s h hs hs')
      ((unitMap disc P i hi e ≫ blockMap disc P r s h hs) ≫
        disc (.mult (outer P r s) (length_outer P r s h hs'))) := by
    refine (Agree.of_eq ((congrArg (_ ≫ ·) (relationTerm_eq disc P hP r s h hs hs')).trans
      (Category.assoc _ _ _).symm)).trans ?_
    exact (Agree.refl _).comp (agree_comp_same _ _)
  have aux : ∀ {r' s' : ℕ} (h₁ : r' + s' < P.length) (_ : 1 ≤ s') (j : ℕ)
      (hj : j + 1 < (outer P r' s').length), (j < r' ∧ j = i) ∨ (r' < j ∧ j + s' = i + 1) →
        (outer P r' s')[j] = (outer P r' s')[j + 1] := fun {r' s'} h₁ hs₁ j hj hij => by
    rw [getElem_outer P h₁ hs₁, getElem_outer P h₁ hs₁]
    convert e using 2 <;> split_ifs <;> omega
  rcases lt_or_ge i r with hr | hr
  · have hi' : i + 1 < (outer P r s).length := by omega
    have e' := aux h (by omega) i hi' (.inl ⟨hr, rfl⟩)
    obtain ⟨k, H'⟩ := unitMap_blockMap_left hdisc P hi e h hs hr hi' e'
    have H'' := H.trans ((H'.comp (Agree.refl _)).trans (Agree.of_eq ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (unitDisc_eq disc _ _ _ _ _).symm))))))
    rcases lt_or_ge 3 (outer P r s).length with h₁ | h₁
    · refine .inl (H''.eq_zero ?_)
      rw [hU.2 _ _ _ _ _ h₁ (by omega), Limits.comp_zero, Limits.comp_zero]
    · obtain rfl : i = 0 := by omega
      obtain rfl : r = 1 := by omega
      refine .inr (H''.trans ((((agree_same_comp k _).trans (hU.1 _ _
        (List.ne_nil_of_length_pos (by omega)) 0 hi' e' (by omega))).comp_one _).trans
          ((Agree.between ?_ (agree_mult disc ?_ _ h') ?_).trans (between_nil _))))
      · rw [arcs_eq_nil (List.length_take_le _ _), arcs_eq_nil (by
          rw [List.length_drop, List.length_take]; omega), List.append_nil]
      · refine List.ext_getElem (by omega) fun q hq hq' => ?_
        rw [getElem_block, List.getElem_eraseIdx]
        rcases q with _ | q
        · exact e.symm
        · rw [dif_neg (by omega)]
          congr 1
          omega
      · exact arcs_eq_nil (by rw [List.length_drop]; omega)
  · rcases lt_or_ge i (r + s) with hr' | hr'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
      have hi' : j + 1 < (block P r s).length := by omega
      have e' : (block P r s)[j] = (block P r s)[j + 1] := by
        rw [getElem_block, getElem_block]
        exact e
      have H' := unitMap_blockMap_mid (disc := disc) P hi e h hs hr' rfl hi' e'
      have H'' := H.trans (H'.comp (agree_same_comp (arcs_outer P r s h) _).symm)
      rcases lt_or_ge 3 (block P r s).length with h₁ | h₁
      · refine .inl (H''.eq_zero ?_)
        rw [hU.2 _ _ _ _ _ h₁ (by omega), between_zero]
        exact Limits.zero_comp
      · obtain rfl : s = 2 := by omega
        refine .inr (H''.trans ((Agree.one_comp ((Agree.between rfl (hU.1 _ _
          (List.ne_nil_of_length_pos (by omega)) j hi' e' (by omega)) rfl).trans
            (Agree.of_eq between_id)) _).trans ((agree_same_comp _ _).trans
              (agree_mult disc ?_ _ h'))))
        refine List.ext_getElem (by omega) fun q hq hq' => ?_
        rw [getElem_outer P h (by omega)]
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · rcases le_or_gt q r with hq₁ | hq₁
          · simp only [if_pos hq₁]
            exact (List.getElem_eraseIdx_of_lt _ (by omega)).symm
          · simp only [if_neg hq₁.not_ge]
            exact (List.getElem_eraseIdx_of_ge _ (by omega)).symm
        · rcases le_or_gt q r with hq₁ | hq₁
          · simp only [if_pos hq₁]
            exact (List.getElem_eraseIdx_of_lt _ (by omega)).symm
          · simp only [if_neg hq₁.not_ge]
            rcases eq_or_ne q (r + 1) with rfl | hq₂
            · exact e.symm.trans (List.getElem_eraseIdx_of_lt _ (by omega)).symm
            · exact (List.getElem_eraseIdx_of_ge _ (by omega)).symm
    · obtain ⟨j, hj⟩ : ∃ j, j + s = i + 1 := ⟨i + 1 - s, by omega⟩
      have hi' : j + 1 < (outer P r s).length := by omega
      have e' := aux h (by omega) j hi' (.inr ⟨by omega, hj⟩)
      obtain ⟨k, H'⟩ := unitMap_blockMap_right hdisc P hi e h hs hr' hj hi' e'
      have H'' := H.trans ((H'.comp (Agree.refl _)).trans (Agree.of_eq ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (unitDisc_eq disc _ _ _ _ _).symm))))))
      rcases lt_or_ge 3 (outer P r s).length with h₁ | h₁
      · refine .inl (H''.eq_zero ?_)
        rw [hU.2 _ _ _ _ _ h₁ (by omega), Limits.comp_zero, Limits.comp_zero]
      · obtain rfl : r = 0 := by omega
        refine .inr (H''.trans ((((agree_same_comp k _).trans (hU.1 _ _
          (List.ne_nil_of_length_pos (by omega)) j hi' e' (by omega))).comp_one _).trans
            ((Agree.between ?_ (agree_mult disc ?_ _ h') ?_).trans (between_nil _))))
        · exact arcs_eq_nil (List.length_take_le _ _)
        · refine List.ext_getElem (by omega) fun q hq hq' => ?_
          rw [getElem_block, List.getElem_eraseIdx, dif_pos (by omega)]
          congr 1
          omega
        · rw [arcs_eq_nil (P := P.drop (i + 1)) (by rw [List.length_drop]; omega), arcs_eq_nil (by
            rw [List.length_drop, List.length_take]; omega), List.append_nil]

end StatementNotions.OpenModuli.Universal

end
