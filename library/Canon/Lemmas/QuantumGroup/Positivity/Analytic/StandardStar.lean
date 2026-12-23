/-
The star operator of the standard form at a point.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Analytic.Primitive
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Kahler
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.StandardStar

/-!
# The star of the standard form

For the standard form the wedge and the double contraction are sums of commuting operators, one
for each index, and `exp L * exp (-Λ) * exp L` exchanges in each index the two coordinates with
none, with a sign at the latter.  After multiplication by `i` it is the star of the standard form,
which takes the monomial of a set to the complementary one up to sign.

* `HodgeRiemann.reflection_standard_apply`: the reflection on coefficients.
* `HodgeRiemann.Form.reflection_J_eq_stdStar`: the reflection after `J` is the star.
-/

open Finset Module

noncomputable section

namespace HodgeRiemann

variable {d : ℕ}

/-- The matrix of the standard form, halved. -/
def standardMatrix (a b : Coord d) : ℝ :=
  if (ofLex a).1 = (ofLex b).1 then
    (if (ofLex a).2 = 0 then 1 / 2 else -(1 / 2)) * (if (ofLex a).2 = (ofLex b).2 then 0 else 1)
  else 0

/-- The wedge with the standard form of one index. -/
def pairWedge (j : Fin d) : End ℝ (Finset (Coord d) → ℝ) :=
  Coord.wedgeOne ℝ (toLex (j, (0 : Fin 2))) * Coord.wedgeOne ℝ (toLex (j, (1 : Fin 2)))

/-- The double contraction of one index. -/
def pairContract (j : Fin d) : End ℝ (Finset (Coord d) → ℝ) :=
  Coord.contract ℝ (toLex (j, (1 : Fin 2))) * Coord.contract ℝ (toLex (j, (0 : Fin 2)))

theorem standard_sum {M : Type*} [AddCommGroup M] [Module ℝ M] (F : Coord d → Coord d → M) :
    ∑ a, ∑ b, standardMatrix a b • F a b = (1 / 2 : ℝ) •
      ∑ j : Fin d, (F (toLex (j, (0 : Fin 2))) (toLex (j, (1 : Fin 2))) -
        F (toLex (j, (1 : Fin 2))) (toLex (j, (0 : Fin 2)))) := by
  rw [smul_sum, ← (toLex : Fin d × Fin 2 ≃ Coord d).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two, ← (toLex : Fin d × Fin 2 ≃ Coord d).sum_comp,
    ← (toLex : Fin d × Fin 2 ≃ Coord d).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type,
    sum_eq_single j, sum_eq_single j]
  · simp [standardMatrix, Fin.sum_univ_two, sub_eq_add_neg]
  all_goals first
    | (simp; done)
    | (intro i _ hi; simp [standardMatrix, hi.symm])

theorem coeffMul_real (c : ℝ) :
    Coord.coeffMul (Coord d) c = c • (1 : End ℝ (Finset (Coord d) → ℝ)) := by
  refine LinearMap.ext fun f => funext fun S => ?_
  simp [Coord.coeffMul]

theorem quadWedge_standard :
    Coord.quadWedge (R := ℝ) (standardMatrix (d := d)) = ∑ j, pairWedge j := by
  simp only [Coord.quadWedge, coeffMul_real, smul_mul_assoc, one_mul]
  refine (standard_sum fun a b => Coord.wedgeOne ℝ a * Coord.wedgeOne ℝ b).trans ?_
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := Coord.wedgeOne_mul_wedgeOne (R := ℝ) (toLex (j, (0 : Fin 2)) : Coord d) (toLex (j, 1))
  rw [eq_neg_of_add_eq_zero_right h, sub_neg_eq_add, pairWedge, ← two_smul ℝ, smul_smul]
  norm_num

theorem quadContract_standard :
    Coord.quadContract (R := ℝ) (fun a b : Coord d => -standardMatrix a b) =
      ∑ j, pairContract j := by
  simp only [Coord.quadContract, coeffMul_real, smul_mul_assoc, one_mul]
  have hn : ∀ (a b : Coord d) (X : End ℝ (Finset (Coord d) → ℝ)),
      (-standardMatrix a b) • X = standardMatrix a b • -X := fun a b X => by
    rw [smul_neg]; exact LinearMap.ext fun f => funext fun S => by simp
  simp only [hn]
  refine (standard_sum fun a b => -(Coord.contract ℝ a * Coord.contract ℝ b)).trans ?_
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := Coord.contract_mul_contract (R := ℝ) (toLex (j, (1 : Fin 2)) : Coord d) (toLex (j, 0))
  rw [eq_neg_of_add_eq_zero_right h, neg_neg, sub_neg_eq_add, pairContract,
    ← two_smul ℝ, smul_smul]
  norm_num

theorem placeSign_twin (S : Finset (Coord d)) (j : Fin d) :
    Coord.placeSign (toLex (j, (1 : Fin 2))) (S.erase (toLex (j, (0 : Fin 2)))) =
      Coord.placeSign (toLex (j, (0 : Fin 2))) S := by
  unfold Coord.placeSign
  congr 2
  ext a
  obtain ⟨⟨i, q⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective a
  rcases eq_or_ne i j with rfl | h <;> fin_cases q <;> simp [Prod.Lex.toLex_lt_toLex, *]

theorem placeSign_insert_twin {S : Finset (Coord d)} {j : Fin d} :
    Coord.placeSign (toLex (j, (0 : Fin 2))) (insert (toLex (j, (1 : Fin 2))) S) =
      Coord.placeSign (toLex (j, (0 : Fin 2))) S := by
  unfold Coord.placeSign
  rw [filter_insert, if_neg]
  simp [Prod.Lex.toLex_lt_toLex]

/-- The set with the two coordinates and none exchanged at the indices in `s`. -/
def exchange (s : Finset (Fin d)) (S : Finset (Coord d)) : Finset (Coord d) :=
  ofSlices ((slice 0 S \ s) ∪ (s \ slice 1 S)) ((slice 1 S \ s) ∪ (s \ slice 0 S))

/-- The indices of `s` with neither coordinate in `S`. -/
def absent (s : Finset (Fin d)) (S : Finset (Coord d)) : Finset (Fin d) :=
  s.filter fun i => toLex (i, (0 : Fin 2)) ∉ S ∧ toLex (i, (1 : Fin 2)) ∉ S

theorem pairWedge_apply (j : Fin d) (f : Finset (Coord d) → ℝ) (S : Finset (Coord d)) :
    pairWedge j f S =
      if toLex (j, (0 : Fin 2)) ∈ S ∧ toLex (j, (1 : Fin 2)) ∈ S
        then f (exchange {j} S) else 0 := by
  rw [pairWedge, End.mul_apply, Coord.wedgeOne_apply, Coord.wedgeOne_apply]
  by_cases hx : toLex (j, (0 : Fin 2)) ∈ S <;> by_cases hy : toLex (j, (1 : Fin 2)) ∈ S <;>
    simp only [hx, hy, if_true, if_false, and_true, and_false, mem_erase] <;> simp
  rw [placeSign_twin, Coord.placeSign_mul_self_cast]
  congr 1
  ext a
  obtain ⟨⟨i, q⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective a
  fin_cases q <;> rcases eq_or_ne i j with rfl | h <;> simp [exchange, *]

theorem pairContract_apply (j : Fin d) (f : Finset (Coord d) → ℝ) (S : Finset (Coord d)) :
    pairContract j f S =
      if toLex (j, (0 : Fin 2)) ∉ S ∧ toLex (j, (1 : Fin 2)) ∉ S
        then f (exchange {j} S) else 0 := by
  rw [pairContract, End.mul_apply, Coord.contract_apply, Coord.contract_apply]
  by_cases hx : toLex (j, (0 : Fin 2)) ∈ S <;> by_cases hy : toLex (j, (1 : Fin 2)) ∈ S <;>
    simp only [hx, hy, if_true, if_false, not_true, not_false_iff, and_true, and_false,
      mem_insert] <;> simp
  rw [placeSign_insert_twin]
  have h := placeSign_twin S j
  rw [erase_eq_of_notMem hx] at h
  rw [h, Coord.placeSign_mul_self_cast]
  congr 1
  ext a
  obtain ⟨⟨i, q⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective a
  fin_cases q <;> rcases eq_or_ne i j with rfl | h <;> simp [exchange, *]

theorem exchange_exchange_singleton (j : Fin d) (S : Finset (Coord d))
    (h : (toLex (j, (0 : Fin 2)) ∈ S ↔ toLex (j, (1 : Fin 2)) ∈ S)) :
    exchange {j} (exchange {j} S) = S := by
  ext a
  obtain ⟨⟨i, q⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective a
  fin_cases q <;> rcases eq_or_ne i j with rfl | h' <;> simp [exchange, *]

theorem pairWedge_mul_self (j : Fin d) : pairWedge j * pairWedge j = 0 := by
  refine LinearMap.ext fun f => funext fun S => ?_
  rw [End.mul_apply, pairWedge_apply, pairWedge_apply]
  split_ifs with h h' <;> try rfl
  simp [exchange] at h'
  exact absurd h.2 h'.1

theorem pairContract_mul_self (j : Fin d) : pairContract j * pairContract j = 0 := by
  refine LinearMap.ext fun f => funext fun S => ?_
  rw [End.mul_apply, pairContract_apply, pairContract_apply]
  split_ifs with h h' <;> try rfl
  simp [exchange] at h'
  exact absurd h'.1 h.2

theorem exp_pairWedge (j : Fin d) : IsNilpotent.exp (pairWedge j) = 1 + pairWedge j := by
  rw [IsNilpotent.exp_eq_sum (k := 2) (by rw [pow_two, pairWedge_mul_self])]
  simp [sum_range_succ]

theorem exp_neg_pairContract (j : Fin d) :
    IsNilpotent.exp (-pairContract j) = 1 - pairContract j := by
  rw [IsNilpotent.exp_eq_sum (k := 2)
    (by rw [pow_two]; exact (neg_mul_neg _ _).trans (pairContract_mul_self j))]
  simp [sum_range_succ, sub_eq_add_neg]

/-- The reflection of one index. -/
theorem pair_reflection_apply (j : Fin d) (f : Finset (Coord d) → ℝ) (S : Finset (Coord d)) :
    ((1 + pairWedge j) * (1 - pairContract j) * (1 + pairWedge j)) f S =
      (-1) ^ #(absent {j} S) * f (exchange {j} S) := by
  simp only [End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, End.one_apply,
    Pi.add_apply, Pi.sub_apply, map_add, map_sub, pairWedge_apply, pairContract_apply]
  have h0 : toLex (j, (0 : Fin 2)) ∈ exchange {j} S ↔ toLex (j, (1 : Fin 2)) ∉ S := by
    simp [exchange]
  have h1 : toLex (j, (1 : Fin 2)) ∈ exchange {j} S ↔ toLex (j, (0 : Fin 2)) ∉ S := by
    simp [exchange]
  by_cases hx : toLex (j, (0 : Fin 2)) ∈ S <;> by_cases hy : toLex (j, (1 : Fin 2)) ∈ S
  all_goals
    have ha : #(absent {j} S) = if toLex (j, (0 : Fin 2)) ∈ S ∨ toLex (j, (1 : Fin 2)) ∈ S
        then 0 else 1 := by
      simp [absent, filter_singleton, hx, hy]
  · simp [hx, hy, h0, h1, ha, exchange_exchange_singleton j S (by simp [hx, hy])]
  · have h : exchange {j} S = S := by
      ext a
      obtain ⟨⟨i, q⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective a
      fin_cases q <;> rcases eq_or_ne i j with rfl | h' <;> simp [exchange, *]
    simp [hx, hy, h, ha]
  · have h : exchange {j} S = S := by
      ext a
      obtain ⟨⟨i, q⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective a
      fin_cases q <;> rcases eq_or_ne i j with rfl | h' <;> simp [exchange, *]
    simp [hx, hy, h, ha]
  · simp [hx, hy, h0, h1, ha, exchange_exchange_singleton j S (by simp [hx, hy])]
    ring

theorem commute_pairs {i j : Fin d} (h : i ≠ j) :
    Commute (pairWedge i) (pairWedge j) ∧ Commute (pairContract i) (pairContract j) ∧
      Commute (pairWedge i) (pairContract j) := by
  have hne : ∀ p q : Fin 2, (toLex (i, p) : Coord d) ≠ toLex (j, q) := fun p q => by simp [h]
  refine ⟨?_, ?_, ?_⟩
  · exact (Coord.commute_mul_of_anticommute (Coord.wedgeOne_mul_wedgeOne _ _)
      (Coord.wedgeOne_mul_wedgeOne _ _)).mul_right (Coord.commute_mul_of_anticommute
      (Coord.wedgeOne_mul_wedgeOne _ _) (Coord.wedgeOne_mul_wedgeOne _ _))
  · exact (Coord.commute_mul_of_anticommute (Coord.contract_mul_contract _ _)
      (Coord.contract_mul_contract _ _)).mul_right (Coord.commute_mul_of_anticommute
      (Coord.contract_mul_contract _ _) (Coord.contract_mul_contract _ _))
  · have ha : ∀ p q, Coord.wedgeOne ℝ (toLex (i, p) : Coord d) * Coord.contract ℝ (toLex (j, q)) +
        Coord.contract ℝ (toLex (j, q)) * Coord.wedgeOne ℝ (toLex (i, p)) = 0 := fun p q => by
      rw [Coord.wedgeOne_mul_contract, if_neg (hne p q)]
    exact (Coord.commute_mul_of_anticommute (ha _ _) (ha _ _)).mul_right
      (Coord.commute_mul_of_anticommute (ha _ _) (ha _ _))

theorem commute_exp {R : Type*} [Ring R] [Algebra ℚ R] {x y : R} (hy : IsNilpotent y)
    (h : Commute x y) : Commute x (IsNilpotent.exp y) := by
  obtain ⟨n, hn⟩ := hy
  rw [IsNilpotent.exp_eq_sum hn]
  exact Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _

theorem reflection_pairs (s : Finset (Fin d)) :
    IsNilpotent (∑ j ∈ s, pairWedge j) ∧ IsNilpotent (∑ j ∈ s, pairContract j) ∧
      ∀ (f : Finset (Coord d) → ℝ) (S : Finset (Coord d)),
        (IsNilpotent.exp (∑ j ∈ s, pairWedge j) * IsNilpotent.exp (-∑ j ∈ s, pairContract j) *
          IsNilpotent.exp (∑ j ∈ s, pairWedge j)) f S =
            (-1) ^ #(absent s S) * f (exchange s S) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, by simp, fun f S => ?_⟩
    have h : exchange ∅ S = S := by
      ext a
      rcases eq_toLex_zero_or_one a with h | h <;> rw [h] <;> simp [exchange]
    simp [absent, h]
  | insert j s hj ih =>
    obtain ⟨hW, hC, ih⟩ := ih
    have hw : IsNilpotent (pairWedge j) := ⟨2, by rw [pow_two, pairWedge_mul_self]⟩
    have hc : IsNilpotent (pairContract j) := ⟨2, by rw [pow_two, pairContract_mul_self]⟩
    have hne : ∀ i ∈ s, j ≠ i := fun i hi e => hj (e ▸ hi)
    have c1 : Commute (pairWedge j) (∑ i ∈ s, pairWedge i) :=
      Commute.sum_right _ _ _ fun i hi => (commute_pairs (hne i hi)).1
    have c2 : Commute (pairContract j) (∑ i ∈ s, pairContract i) :=
      Commute.sum_right _ _ _ fun i hi => (commute_pairs (hne i hi)).2.1
    have c3 : Commute (pairWedge j) (∑ i ∈ s, pairContract i) :=
      Commute.sum_right _ _ _ fun i hi => (commute_pairs (hne i hi)).2.2
    have c4 : Commute (pairContract j) (∑ i ∈ s, pairWedge i) :=
      Commute.sum_right _ _ _ fun i hi => (commute_pairs (hne i hi).symm).2.2.symm
    refine ⟨by rw [sum_insert hj]; exact c1.isNilpotent_add hw hW,
      by rw [sum_insert hj]; exact c2.isNilpotent_add hc hC, fun f S => ?_⟩
    set a := IsNilpotent.exp (∑ i ∈ s, pairWedge i)
    set b := IsNilpotent.exp (-∑ i ∈ s, pairContract i)
    have ha : Commute (1 + pairWedge j) a :=
      ((Commute.one_left _).add_left (commute_exp hW c1))
    have hb : Commute (1 + pairWedge j) b :=
      ((Commute.one_left _).add_left (commute_exp hC.neg c3.neg_right))
    have hca : Commute (1 - pairContract j) a :=
      ((Commute.one_left _).sub_left (commute_exp hW c4))
    rw [sum_insert hj, sum_insert hj, neg_add, IsNilpotent.exp_add_of_commute c1 hw hW,
      IsNilpotent.exp_add_of_commute c2.neg_left.neg_right hc.neg hC.neg, exp_pairWedge,
      exp_neg_pairContract]
    have hre : (1 + pairWedge j) * a * ((1 - pairContract j) * b) * ((1 + pairWedge j) * a) =
        (1 + pairWedge j) * (1 - pairContract j) * (1 + pairWedge j) * (a * b * a) := by
      calc (1 + pairWedge j) * a * ((1 - pairContract j) * b) * ((1 + pairWedge j) * a)
          = (1 + pairWedge j) * (a * (1 - pairContract j)) * (b * (1 + pairWedge j)) * a := by
            noncomm_ring
        _ = (1 + pairWedge j) * (1 - pairContract j) * (a * (1 + pairWedge j)) * b * a := by
            rw [← hca.eq, ← hb.eq]; noncomm_ring
        _ = _ := by rw [← ha.eq]; noncomm_ring
    rw [hre, End.mul_apply, pair_reflection_apply, ih, ← mul_assoc, ← pow_add]
    congr 2
    · rw [← card_union_of_disjoint]
      · congr 1
        ext i
        rcases eq_or_ne i j with rfl | h <;> simp [absent, exchange, *]
      · rw [disjoint_left]
        intro i hi
        simp [absent] at hi ⊢
        simp [hi.1, hj]
    · ext a
      obtain ⟨⟨i, q⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective a
      fin_cases q <;> rcases eq_or_ne i j with rfl | h <;> simp [exchange, *]

/-- The reflection of the standard form on coefficients. -/
theorem reflection_standard_apply (f : Finset (Coord d) → ℝ) (S : Finset (Coord d)) :
    Coord.reflection (R := ℝ) standardMatrix (fun a b => -standardMatrix a b) f S =
      (-1) ^ #((slice 0 S)ᶜ ∩ (slice 1 S)ᶜ) * f (ofSlices (slice 1 S)ᶜ (slice 0 S)ᶜ) := by
  rw [Coord.reflection, quadWedge_standard, quadContract_standard]
  refine ((reflection_pairs univ).2.2 f S).trans ?_
  rw [show absent univ S = (slice 0 S)ᶜ ∩ (slice 1 S)ᶜ by ext; simp [absent],
    show exchange univ S = ofSlices (slice 1 S)ᶜ (slice 0 S)ᶜ by
      rw [exchange]; congr 1 <;> ext <;> simp]

namespace Form

/-- The reflection of the standard form after multiplication by `i` is its star. -/
theorem reflection_J_eq_stdStar (h : Form d) :
    Coord.reflection (R := ℝ) standardMatrix (fun a b => -standardMatrix a b) (J d h) =
      stdStar d h := by
  refine funext fun S => (reflection_standard_apply _ S).trans ?_
  refine (congrArg (_ * ·) (J_apply_ofSlices h (slice 0 S)ᶜ (slice 1 S)ᶜ)).trans ?_
  rw [stdStar_apply, ← mul_assoc, ← pow_add, show Sᶜ = ofSlices (slice 0 S)ᶜ (slice 1 S)ᶜ from
    ext_slice (by ext; simp) (by ext; simp)]
  congr 2
  rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _).symm, union_comm,
    sdiff_union_inter]
  congr 1
  ext; simp

end Form

end HodgeRiemann
