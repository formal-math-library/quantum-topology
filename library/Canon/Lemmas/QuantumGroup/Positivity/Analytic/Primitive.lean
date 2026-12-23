/-
Products, multiplication by `i` and primitive forms at a point.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Analytic.PrimitiveSign
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.CoordMul
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FormBasic

/-!
# Products and multiplication by `i` at a point

On `ℂ^d`, `d = 2 k`, a real form `h` of degree `d` that the standard form `∑ dx_j ∧ dy_j` kills
has for Hodge dual `(-1)^k` times its image under multiplication by `i`, coefficient by
coefficient.

* `HodgeRiemann.Form.standardForm`: the standard form.
* `HodgeRiemann.Form.J_monomial`: multiplication by `i` on monomials.
* `HodgeRiemann.Form.top_mul`: the volume coefficient of a product.
* `HodgeRiemann.Form.placeSign_mul_compl_of_primitive`: the primitive forms of middle degree.
-/

open Finset Module

noncomputable section

namespace HodgeRiemann

namespace Form

variable {d : ℕ}

/-- The standard form `∑ dx_j ∧ dy_j`. -/
def standardForm (d : ℕ) : Form d :=
  ∑ j : Fin d, coordForm (toLex (j, (0 : Fin 2))) * coordForm (toLex (j, (1 : Fin 2)))

theorem coordForm_mul_apply (a : Coord d) (f : Form d) (T : Finset (Coord d)) :
    (coordForm a * f) T = if a ∈ T then Coord.placeSign a T • f (T.erase a) else 0 := by
  rw [coordForm_mul_eq_wedgeOne]
  rfl

theorem monomial_insert_of_lt {a : Coord d} {s : Finset (Coord d)} (h : ∀ b ∈ s, a < b) :
    monomial (insert a s) = coordForm a * monomial s := by
  have hns : a ∉ s := fun hs => (h a hs).false
  rw [coordForm_mul_eq_wedgeOne]
  refine ((wedgeOne_single a s).trans ?_).symm
  rw [if_neg hns, Coord.placeSign, filter_false_of_mem fun b hb => (h b hb).not_gt, card_empty,
    pow_zero, one_smul]
  rfl

/-- The coefficients of the product of a monomial with a form. -/
theorem monomial_mul_apply (S : Finset (Coord d)) :
    ∀ (f : Form d) (T : Finset (Coord d)), (monomial S * f) T =
      if S ⊆ T then ((∏ a ∈ S, Coord.placeSign a (T \ S) : ℤ) : ℝ) * f (T \ S) else 0 := by
  induction S using Finset.induction_on_min with
  | empty =>
    intro f T
    have h1 : monomial (∅ : Finset (Coord d)) = 1 := by
      rw [← exteriorEquiv_basis, basis_eq_prod, sort_empty, List.map_nil, List.prod_nil, one_def]
    simp [h1]
  | insert m s hm ih =>
    intro f T
    have hms : m ∉ s := fun h => (hm m h).false
    rw [monomial_insert_of_lt hm, mul_assoc, coordForm_mul_apply]
    by_cases hmT : m ∈ T
    · rw [if_pos hmT, ih, prod_insert hms]
      have he : T.erase m \ s = T \ insert m s := by
        ext a; simp; tauto
      by_cases hs : s ⊆ T
      · have hs' : s ⊆ T.erase m := fun a ha => mem_erase.mpr ⟨fun e => hms (e ▸ ha), hs ha⟩
        have hp : Coord.placeSign m T = Coord.placeSign m (T \ insert m s) := by
          unfold Coord.placeSign
          congr 2
          ext a
          simp only [mem_filter, mem_sdiff, mem_insert]
          refine ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
          rintro (rfl | ha)
          · exact h.2.false
          · exact (hm a ha).asymm h.2
        rw [if_pos hs', if_pos (insert_subset hmT hs), he, hp, zsmul_eq_mul]
        push_cast
        ring
      · rw [if_neg fun h => hs (h.trans (erase_subset m T)),
          if_neg fun h => hs ((subset_insert m s).trans h), smul_zero]
    · rw [if_neg hmT, if_neg fun h => hmT (h (mem_insert_self m s))]

/-- The volume coefficient of a product. -/
theorem top_mul (f g : Form d) :
    top d (f * g) = ∑ S, f S * (((∏ a ∈ S, Coord.placeSign a Sᶜ : ℤ) : ℝ) * g Sᶜ) := by
  conv_lhs => rw [← sum_smul_monomial f, sum_mul]
  rw [map_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul]
  change f S * (monomial S * g) univ = _
  rw [monomial_mul_apply, if_pos (subset_univ S), ← compl_eq_univ_sdiff]

/-- The standard form adds an index to both slices. -/
theorem standardForm_mul_apply (f : Form d) (P Q : Finset (Fin d)) :
    (standardForm d * f) (ofSlices P Q) = ∑ j ∈ P ∩ Q, f (ofSlices (P.erase j) (Q.erase j)) := by
  rw [standardForm, sum_mul, sum_apply]
  conv_rhs => rw [← Fintype.sum_ite_mem]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, coordForm_mul_apply, coordForm_mul_apply]
  by_cases hP : j ∈ P <;> by_cases hQ : j ∈ Q <;>
    simp only [toLex_zero_mem_ofSlices, toLex_one_mem_ofSlices, mem_erase, mem_inter, hP, hQ,
      if_true, if_false, smul_zero, and_true, and_false]
  have hlt : (toLex (j, (0 : Fin 2)) : Coord d) < toLex (j, 1) :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by simp⟩)
  have hsign : Coord.placeSign (toLex (j, (1 : Fin 2)))
      ((ofSlices P Q).erase (toLex (j, (0 : Fin 2)))) =
        Coord.placeSign (toLex (j, (0 : Fin 2))) (ofSlices P Q) := by
    unfold Coord.placeSign
    congr 2
    ext a
    rcases eq_toLex_zero_or_one a with h | h <;> rw [h] <;>
      simp [Prod.Lex.toLex_lt_toLex, mem_filter] <;>
      rcases eq_or_ne (ofLex a).1 j with e | e <;> simp [e]
  have hT : ((ofSlices P Q).erase (toLex (j, (0 : Fin 2)))).erase (toLex (j, 1)) =
      ofSlices (P.erase j) (Q.erase j) := by
    ext a
    rcases eq_toLex_zero_or_one a with h | h <;> rw [h] <;> simp
  rw [hsign, hT, if_pos hlt.ne', smul_smul, Coord.placeSign_mul_self, one_smul]

theorem J_coordForm_zero (j : Fin d) :
    J d (coordForm (toLex (j, (0 : Fin 2)))) = -coordForm (toLex (j, (1 : Fin 2))) := by
  rw [J, pullback_coordForm, sum_eq_single (toLex (j, (1 : Fin 2)))]
  · simp [coordFun, coordVec]
  · intro b _ hb
    obtain ⟨⟨i, q⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective b
    rcases eq_or_ne i j with rfl | e
    · fin_cases q <;> simp_all [coordFun, coordVec]
    · fin_cases q <;> simp [coordFun, coordVec, Pi.single_eq_of_ne e.symm]
  · simp

theorem J_coordForm_one (j : Fin d) :
    J d (coordForm (toLex (j, (1 : Fin 2)))) = coordForm (toLex (j, (0 : Fin 2))) := by
  rw [J, pullback_coordForm, sum_eq_single (toLex (j, (0 : Fin 2)))]
  · simp [coordFun, coordVec]
  · intro b _ hb
    obtain ⟨⟨i, q⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective b
    rcases eq_or_ne i j with rfl | e
    · fin_cases q <;> simp_all [coordFun, coordVec]
    · fin_cases q <;> simp [coordFun, coordVec, Pi.single_eq_of_ne e.symm]
  · simp

/-- Multiplication by `i` exchanges the slices. -/
theorem J_monomial (S : Finset (Coord d)) :
    J d (monomial S) =
      (-1 : ℝ) ^ #(slice 0 S \ slice 1 S) • monomial (ofSlices (slice 1 S) (slice 0 S)) := by
  induction S using Finset.induction_on_min with
  | empty =>
    have h0 : ∀ i : Fin 2, slice i (∅ : Finset (Coord d)) = ∅ := fun i => by ext; simp
    have h1 : ofSlices (∅ : Finset (Fin d)) ∅ = ∅ := by
      ext a; rcases eq_toLex_zero_or_one a with h | h <;> rw [h] <;> simp
    have h2 : monomial (∅ : Finset (Coord d)) = 1 := by
      rw [← exteriorEquiv_basis, basis_eq_prod, sort_empty, List.map_nil, List.prod_nil, one_def]
    simp [h0, h1, h2]
  | insert m s hm ih =>
    have hms : m ∉ s := fun h => (hm m h).false
    rw [monomial_insert_of_lt hm, map_mul, ih, mul_smul_comm]
    rcases eq_toLex_zero_or_one m with h | h <;> rw [h] at hm hms ⊢
    · set j := (ofLex m).1
      rw [J_coordForm_zero, neg_mul, coordForm_mul_eq_wedgeOne]
      rw [monomial, wedgeOne_single, if_neg (by simpa using hms)]
      have hf : #((ofSlices (slice 1 s) (slice 0 s)).filter (· < toLex (j, (1 : Fin 2)))) =
          if j ∈ slice 1 s then 1 else 0 := by
        split_ifs with hj
        · refine card_eq_one.mpr ⟨toLex (j, (0 : Fin 2)), ?_⟩
          ext a
          obtain ⟨⟨i, q⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective a
          fin_cases q <;> simp [Prod.Lex.toLex_lt_toLex, ← le_iff_lt_or_eq]
          · refine ⟨fun h => le_antisymm h.2 ?_, fun h => ⟨h ▸ (by simpa using hj), h.le⟩⟩
            have := hm _ h.1
            simp [Prod.Lex.toLex_lt_toLex, ← le_iff_lt_or_eq] at this
            exact this
          · intro hs
            have := hm _ hs
            simp [Prod.Lex.toLex_lt_toLex] at this
            exact this.le
        · rw [card_eq_zero, filter_eq_empty_iff]
          intro a
          obtain ⟨⟨i, q⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective a
          fin_cases q <;> simp [Prod.Lex.toLex_lt_toLex, ← le_iff_lt_or_eq] <;> intro hs <;>
            have h' := hm _ hs <;> simp [Prod.Lex.toLex_lt_toLex, ← le_iff_lt_or_eq] at h'
          · exact lt_of_le_of_ne h' fun e => hj (e.symm ▸ by simpa using hs)
          · exact h'.le
      have hflip : ofSlices (slice 1 (insert (toLex (j, (0 : Fin 2))) s))
          (slice 0 (insert (toLex (j, (0 : Fin 2))) s)) =
          insert (toLex (j, (1 : Fin 2))) (ofSlices (slice 1 s) (slice 0 s)) := by
        ext a; rcases eq_toLex_zero_or_one a with e | e <;> rw [e] <;> simp
      have hc : #(slice 0 (insert (toLex (j, (0 : Fin 2))) s) \
          slice 1 (insert (toLex (j, (0 : Fin 2))) s)) =
          #(slice 0 s \ slice 1 s) + if j ∈ slice 1 s then 0 else 1 := by
        split_ifs with hj
        · rw [add_zero]; congr 1; ext a; rcases eq_or_ne a j with rfl | e <;> simp_all
        · rw [← card_insert_of_notMem (a := j) (by simpa using fun h => absurd h hms)]
          congr 1; ext a; rcases eq_or_ne a j with rfl | e <;> simp_all
      rw [hflip, hc, Coord.placeSign, hf, pow_add]
      split_ifs <;> simp [monomial]
      · exact congrArg _ (neg_neg _)
      · exact (smul_neg _ _).trans (neg_smul _ _).symm
    · set j := (ofLex m).1
      rw [J_coordForm_one, coordForm_mul_eq_wedgeOne, monomial, wedgeOne_single,
        if_neg (by simpa using hms)]
      have hf : #((ofSlices (slice 1 s) (slice 0 s)).filter (· < toLex (j, (0 : Fin 2)))) = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro a
        obtain ⟨⟨i, q⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective a
        fin_cases q <;> simp [Prod.Lex.toLex_lt_toLex] <;> intro hs <;>
          have h' := hm _ hs <;> simp [Prod.Lex.toLex_lt_toLex] at h' <;>
          exact h'.le
      have hflip : ofSlices (slice 1 (insert (toLex (j, (1 : Fin 2))) s))
          (slice 0 (insert (toLex (j, (1 : Fin 2))) s)) =
          insert (toLex (j, (0 : Fin 2))) (ofSlices (slice 1 s) (slice 0 s)) := by
        ext a; rcases eq_toLex_zero_or_one a with e | e <;> rw [e] <;> simp
      have hj0 : toLex (j, (0 : Fin 2)) ∉ s := fun hs => by
        simpa [Prod.Lex.toLex_lt_toLex] using hm _ hs
      have hc : slice 0 (insert (toLex (j, (1 : Fin 2))) s) \
          slice 1 (insert (toLex (j, (1 : Fin 2))) s) = slice 0 s \ slice 1 s := by
        ext a; rcases eq_or_ne a j with rfl | e <;> simp_all
      rw [hflip, hc, Coord.placeSign, hf, pow_zero, one_smul]
      rfl

theorem J_apply_ofSlices (f : Form d) (P Q : Finset (Fin d)) :
    J d f (ofSlices Q P) = (-1) ^ #(P \ Q) * f (ofSlices P Q) := by
  have hP : slice 0 (ofSlices P Q) = P := by ext; simp
  have hQ : slice 1 (ofSlices P Q) = Q := by ext; simp
  conv_lhs => rw [← sum_smul_monomial f, map_sum]
  rw [sum_apply, sum_eq_single (ofSlices P Q)]
  · rw [map_smul, smul_apply, J_monomial, smul_apply, monomial_apply, hP, hQ, if_pos rfl, mul_one,
      mul_comm]
  · intro S _ hS
    rw [map_smul, smul_apply, J_monomial, smul_apply, monomial_apply, if_neg, mul_zero, mul_zero]
    refine fun e => hS (ext_slice ?_ ?_)
    · rw [hP, ← show slice 1 (ofSlices Q P) = P by ext; simp, e]; ext; simp
    · rw [hQ, ← show slice 0 (ofSlices Q P) = Q by ext; simp, e]; ext; simp
  · simp

/-- The star of a primitive form of middle degree is multiplication by `i`, up to `(-1)^k`. -/
theorem placeSign_mul_compl_of_primitive {k : ℕ} (hd : d = 2 * k) {h : Form d}
    (hdeg : h ∈ gr d d) (hL : standardForm d * h = 0) (S : Finset (Coord d)) :
    ((∏ a ∈ S, Coord.placeSign a Sᶜ : ℤ) : ℝ) * h Sᶜ = (-1) ^ k * J d h S := by
  have hS' : S = ofSlices (slice 0 S) (slice 1 S) := ext_slice (by ext; simp) (by ext; simp)
  conv_rhs => rw [hS', J_apply_ofSlices h (slice 1 S) (slice 0 S)]
  by_cases hS : S.card = d
  · exact placeSign_mul_apply_compl hd
      (fun P Q _ => (standardForm_mul_apply h P Q).symm.trans (congrFun hL _)) hS
  · have hflip : #(ofSlices (slice 1 S) (slice 0 S)) = #(S) := by
      have e : ∀ P Q : Finset (Fin d), #(ofSlices P Q) = #(P) + #(Q) := fun P Q => by
        rw [card_eq_card_slice]; congr 2 <;> ext <;> simp
      rw [e, card_eq_card_slice S, add_comm]
    have hc : #(Sᶜ) = 2 * d - #(S) := by
      rw [card_compl]; simp [Fintype.card_prod, mul_comm]
    have hle : #(S) ≤ 2 * d := by
      refine (card_le_univ S).trans_eq ?_
      simp [Fintype.card_prod, mul_comm]
    rw [hdeg Sᶜ (by omega), hdeg (ofSlices (slice 1 S) (slice 0 S)) (by omega), mul_zero, mul_zero,
      mul_zero]

end Form

end HodgeRiemann
