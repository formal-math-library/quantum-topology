import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.CrossSign
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Algebra
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.EvalPairExchange

/-!
# The quiver Hecke relations between the last strands

The diagrams by which the crossings of the lowest representation act: the crossing of the last two
strands restricted to their colours, with the sign `-1` for equal colours. With this sign the
nilHecke relation reads `x τ - τ x' = 1` for the last strand first.

## Main statements

* `Canon.KLR.Cyclotomic.crossScalar_mul_crossScalar`: the square of a crossing.
* `Canon.KLR.Cyclotomic.crossScalar_braid`: the braid relation.
-/

noncomputable section

namespace Canon.KLR

universe u v

open SizeAlgebra
open scoped Classical

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [CommRing k]
  {P : KLRParameters D k} {a : I → Polynomial k} {n : ℕ}

namespace Cyclotomic

/-- The colours `i` of the last strand and `j` of the one before. -/
def pairColour (i j : I) (n : ℕ) : SizeAlgebra P (n + 2) :=
  colour P (n + 1) i * colour P n j

omit [Fintype I] in
lemma pairColour_mul_self (i j : I) :
    pairColour (P := P) i j n * pairColour i j n = pairColour i j n := by
  rw [pairColour, mul_assoc, ← mul_assoc (colour P n j), (commute_colour n (n + 1) j i).eq,
    mul_assoc, colour_mul_self, ← mul_assoc, colour_mul_self]

omit [Fintype I] in
lemma pairColour_mul_T (i j : I) :
    pairColour (P := P) i j n * T P n = T P n * pairColour j i n := by
  rw [pairColour, pairColour, ← mul_assoc, T_mul_colour (by omega), Equiv.swap_apply_right,
    mul_assoc (colour P n j), T_mul_colour (by omega), Equiv.swap_apply_left, ← mul_assoc,
    (commute_colour n (n + 1) j i).eq]

lemma pairColour_mul_sameColour (i j : I) :
    pairColour (P := P) i j n * sameColour P n = if i = j then pairColour i j n else 0 := by
  rw [sameColour, Finset.mul_sum, Finset.sum_eq_single j]
  · rw [pairColour, mul_assoc, ← mul_assoc (colour P n j), colour_mul_self,
      (commute_colour n (n + 1) j j).eq, ← mul_assoc, colour_mul_colour]
    split_ifs with h
    · subst h; rfl
    · rw [zero_mul]
  · intro l _ hl
    rw [pairColour, mul_assoc, ← mul_assoc (colour P n j), colour_mul_colour, if_neg hl.symm,
      zero_mul, mul_zero]
  · simp

omit [Fintype I] in
lemma commute_X_pairColour (b : ℕ) (i j : I) :
    Commute (X P b) (pairColour (P := P) i j n) :=
  (commute_X_colour b _ i).mul_right (commute_X_colour b _ j)

/-- The crossing of a pair of colours. -/
def crossScalar (i j : I) (n : ℕ) : SizeAlgebra P (n + 2) :=
  crossSign (k := k) i j • (pairColour i j n * T P n)

/-- The nilHecke relation with the dot on the left. -/
lemma X_mul_crossScalar_self (i : I) :
    X P (n + 1) * crossScalar i i n - crossScalar i i n * X P n =
      pairColour (P := P) i i n := by
  rw [crossScalar, crossSign, if_pos rfl, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
    (commute_X_pairColour (n + 1) i i).eq, mul_assoc, X_succ_mul_T (by omega), mul_assoc,
    neg_smul, one_smul, neg_smul, one_smul, sub_neg_eq_add, mul_sub, pairColour_mul_sameColour,
    if_pos rfl]
  abel

/-- The nilHecke relation with the dot on the right. -/
lemma crossScalar_self_mul_X (i : I) :
    crossScalar i i n * X P (n + 1) - X P n * crossScalar i i n =
      pairColour (P := P) i i n := by
  rw [crossScalar, crossSign, if_pos rfl, mul_smul_comm, smul_mul_assoc, ← mul_assoc (X P n),
    (commute_X_pairColour n i i).eq, mul_assoc _ (X P n), X_mul_T (by omega), mul_assoc,
    neg_smul, one_smul, neg_smul, one_smul, sub_neg_eq_add, mul_add, pairColour_mul_sameColour,
    if_pos rfl]
  abel

/-- A dot on the last strand slides through a crossing of different colours. -/
lemma X_succ_mul_crossScalar {i j : I} (h : i ≠ j) :
    X P (n + 1) * crossScalar i j n = crossScalar (P := P) i j n * X P n := by
  rw [crossScalar, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
    (commute_X_pairColour (n + 1) i j).eq, mul_assoc, X_succ_mul_T (by omega), mul_sub,
    pairColour_mul_sameColour, if_neg h, sub_zero, ← mul_assoc]

/-- A dot on the strand before the last slides through a crossing of different colours. -/
lemma X_mul_crossScalar {i j : I} (h : i ≠ j) :
    X P n * crossScalar i j n = crossScalar (P := P) i j n * X P (n + 1) := by
  rw [crossScalar, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
    (commute_X_pairColour n i j).eq, mul_assoc, X_mul_T (by omega), mul_add,
    pairColour_mul_sameColour, if_neg h, add_zero, ← mul_assoc]

omit [Fintype I] in
/-- The square of a crossing. -/
theorem crossScalar_mul_crossScalar (i j : I) :
    crossScalar (P := P) i j n * crossScalar j i n =
      pairColour i j n * evalPair (P.Q i j) (X P (n + 1)) (X P n) := by
  have hC : Commute (evalPair (P.Q j i) (X P n) (X P (n + 1))) (pairColour (P := P) i j n) :=
    Commute.sum_left _ _ _ fun m _ => Commute.smul_left
      (((commute_X_pairColour n i j).pow_left _).mul_left
        ((commute_X_pairColour (n + 1) i j).pow_left _)) _
  have hT : T P n * T P n * pairColour i j n =
      evalPair (P.Q j i) (X P n) (X P (n + 1)) * pairColour (P := P) i j n := by
    rw [pairColour, (commute_colour (n + 1) n i j).eq]
    exact T_mul_T (by omega) j i
  rw [crossScalar, crossScalar, smul_mul_smul_comm, crossSign_mul_crossSign, one_smul,
    pairColour_mul_T, mul_assoc, ← mul_assoc (pairColour j i n), pairColour_mul_self,
    pairColour_mul_T, ← mul_assoc, hT, hC.eq, ← P.Q_swap i j,
    evalPair_rename_swap _ (commute_X n (n + 1))]

/-! ### Three strands -/

/-- The colours `i`, `j`, `l` of the last three strands, from the last one. -/
def tripleColour (i j l : I) (n : ℕ) : SizeAlgebra P (n + 3) :=
  colour P (n + 2) i * (colour P (n + 1) j * colour P n l)

omit [Fintype I] in
lemma tripleColour_mul_self (i j l : I) :
    tripleColour (P := P) i j l n * tripleColour i j l n = tripleColour i j l n := by
  have h : (colour P (n + 1) j * colour P n l : SizeAlgebra P (n + 3)) *
      (colour P (n + 1) j * colour P n l) = colour P (n + 1) j * colour P n l := by
    rw [mul_assoc, ← mul_assoc (colour P n l), (commute_colour n (n + 1) l j).eq, mul_assoc,
      colour_mul_self, ← mul_assoc, colour_mul_self]
  rw [tripleColour, mul_assoc,
    ← mul_assoc (colour P (n + 1) j * colour P n l) (colour P (n + 2) i),
    ((commute_colour (n + 1) (n + 2) j i).mul_left (commute_colour n (n + 2) l i)).eq, mul_assoc, h,
    ← mul_assoc, colour_mul_self]

omit [Fintype I] in
lemma tripleColour_mul_T_succ (i j l : I) :
    tripleColour (P := P) i j l n * T P (n + 1) = T P (n + 1) * tripleColour j i l n := by
  have hl : Commute (colour P n l) (T (n := n + 3) P (n + 1)) :=
    (commute_T_colour (by omega) (by omega) l).symm
  rw [tripleColour, tripleColour, ← mul_assoc, (commute_colour (n + 2) (n + 1) i j).eq,
    mul_assoc, hl.eq, ← mul_assoc, mul_assoc (colour P (n + 1) j) (colour P (n + 2) i)]
  simp only [← mul_assoc]
  congr 1
  rw [T_mul_colour (by omega), Equiv.swap_apply_right, mul_assoc (colour P (n + 1) j),
    mul_assoc (colour P (n + 1) j) (T P (n + 1)), T_mul_colour (by omega), Equiv.swap_apply_left]

omit [Fintype I] in
lemma tripleColour_mul_T (i j l : I) :
    tripleColour (P := P) i j l n * T P n = T P n * tripleColour i l j n := by
  rw [tripleColour, tripleColour, ← mul_assoc (T P n) (colour P (n + 2) i),
    (commute_T_colour (by omega) (by omega) i).eq, mul_assoc (colour P (n + 2) i) (T P n),
    ← mul_assoc (T P n), T_mul_colour (by omega), Equiv.swap_apply_right,
    mul_assoc (colour P n l), T_mul_colour (by omega), Equiv.swap_apply_left, ← mul_assoc
      (colour P n l), (commute_colour n (n + 1) l j).eq]
  simp only [mul_assoc]

omit [Fintype I] in
lemma commute_X_tripleColour (b : ℕ) (i j l : I) :
    Commute (X P b) (tripleColour (P := P) i j l n) :=
  (commute_X_colour b _ i).mul_right ((commute_X_colour b _ j).mul_right (commute_X_colour b _ l))

/-- The crossing of the last two of three strands. -/
def upperCross (i j l : I) (n : ℕ) : SizeAlgebra P (n + 3) :=
  crossSign (k := k) i j • (tripleColour i j l n * T P (n + 1))

/-- The crossing of the two strands before the last. -/
def lowerCross (i j l : I) (n : ℕ) : SizeAlgebra P (n + 3) :=
  crossSign (k := k) j l • (tripleColour i j l n * T P n)

omit [Fintype I] in
/-- Diagrams that start with one idempotent and are carried to another multiply. -/
lemma mul_mul_mul_of_absorb {R : Type*} [Semigroup R] {C D t : R} (u : R) (hC : C * C = C)
    (h : C * t = t * D) : C * t * (D * u) = C * (t * u) := by
  rw [← mul_assoc, mul_assoc C t D, ← h, ← mul_assoc, hC, mul_assoc]

omit [Fintype I] in
lemma upperCross_lowerCross_upperCross (i j l : I) :
    upperCross (P := P) i j l n * lowerCross j i l n * upperCross j l i n =
      (crossSign (k := k) i j * crossSign i l * crossSign j l) •
        (tripleColour i j l n * (T P (n + 1) * T P n * T P (n + 1))) := by
  have h1 := tripleColour_mul_T_succ (P := P) (n := n) i j l
  have h2 : tripleColour (P := P) i j l n * (T P (n + 1) * T P n) =
      T P (n + 1) * T P n * tripleColour j l i n := by
    rw [← mul_assoc, h1, mul_assoc, tripleColour_mul_T, ← mul_assoc]
  rw [upperCross, lowerCross, upperCross, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_mul_mul_of_absorb _ (tripleColour_mul_self i j l) h1,
    mul_mul_mul_of_absorb _ (tripleColour_mul_self i j l) h2]

omit [Fintype I] in
lemma lowerCross_upperCross_lowerCross (i j l : I) :
    lowerCross (P := P) i j l n * upperCross i l j n * lowerCross l i j n =
      (crossSign (k := k) j l * crossSign i l * crossSign i j) •
        (tripleColour i j l n * (T P n * T P (n + 1) * T P n)) := by
  have h1 := tripleColour_mul_T (P := P) (n := n) i j l
  have h2 : tripleColour (P := P) i j l n * (T P n * T P (n + 1)) =
      T P n * T P (n + 1) * tripleColour l i j n := by
    rw [← mul_assoc, h1, mul_assoc, tripleColour_mul_T_succ, ← mul_assoc]
  rw [upperCross, lowerCross, lowerCross, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_mul_mul_of_absorb _ (tripleColour_mul_self i j l) h1,
    mul_mul_mul_of_absorb _ (tripleColour_mul_self i j l) h2]

omit [Fintype I] in
/-- The difference of the two sides of the braid relation, on three colours. -/
lemma tripleColour_mul_braid (i j l : I) :
    tripleColour (P := P) i j l n *
        (T P n * T P (n + 1) * T P n - T P (n + 1) * T P n * T P (n + 1)) =
      if i = l then tripleColour i j l n * dividedDiff (P.Q i j) (X P n) (X P (n + 1)) (X P (n + 2))
      else 0 := by
  have h := SizeAlgebra.braid (P := P) (show n + 2 < n + 3 by omega) i j l
  have hC : (colour P n i * colour P (n + 1) j * colour P (n + 2) l : SizeAlgebra P (n + 3)) =
      tripleColour l j i n := by
    rw [tripleColour, (commute_colour n (n + 1) i j).eq,
      ((commute_colour (n + 1) (n + 2) j l).mul_left (commute_colour n (n + 2) i l)).eq]
  rw [hC] at h
  have h1 : tripleColour (P := P) i j l n * (T P n * T P (n + 1) * T P n) =
      T P n * T P (n + 1) * T P n * tripleColour l j i n := by
    rw [← mul_assoc, ← mul_assoc, tripleColour_mul_T, mul_assoc (T P n), tripleColour_mul_T_succ,
      ← mul_assoc, mul_assoc (T P n * _), tripleColour_mul_T, ← mul_assoc]
  have h2 : tripleColour (P := P) i j l n * (T P (n + 1) * T P n * T P (n + 1)) =
      T P (n + 1) * T P n * T P (n + 1) * tripleColour l j i n := by
    rw [← mul_assoc, ← mul_assoc, tripleColour_mul_T_succ, mul_assoc (T P (n + 1)),
      tripleColour_mul_T, ← mul_assoc, mul_assoc (T P (n + 1) * _), tripleColour_mul_T_succ,
      ← mul_assoc]
  rw [mul_sub, h1, h2, ← sub_mul, h]
  split_ifs with hil
  · subst hil
    exact Commute.eq <| Commute.sum_left _ _ _ fun m _ => Commute.smul_left
      ((Commute.sum_left _ _ _ fun q _ => ((commute_X_tripleColour n i j i).pow_left _).mul_left
        ((commute_X_tripleColour (n + 2) i j i).pow_left _)).mul_left
          ((commute_X_tripleColour (n + 1) i j i).pow_left _)) _
  · rfl

omit [Fintype I] in
/-- The braid relation where no difference occurs. -/
theorem crossScalar_braid {i j l : I} (h : i = l → i = j) :
    upperCross (P := P) i j l n * lowerCross j i l n * upperCross j l i n =
      lowerCross i j l n * upperCross i l j n * lowerCross l i j n := by
  rw [upperCross_lowerCross_upperCross, lowerCross_upperCross_lowerCross,
    mul_rotate (crossSign (k := k) i j) (crossSign i l) (crossSign j l),
    mul_comm (crossSign (k := k) i l) (crossSign j l)]
  congr 1
  refine (sub_eq_zero.1 ?_).symm
  rw [← mul_sub, tripleColour_mul_braid]
  split_ifs with hil
  · rw [h hil, P.Q_self, dividedDiff_zero, mul_zero]
  · rfl

omit [Fintype I] in
/-- The braid relation with its difference. -/
theorem crossScalar_braid_difference {i j : I} (h : i ≠ j) :
    upperCross (P := P) i j i n * lowerCross j i i n * upperCross j i i n -
        lowerCross i j i n * upperCross i i j n * lowerCross i i j n =
      tripleColour i j i n * dividedDiff (P.Q i j) (X P n) (X P (n + 1)) (X P (n + 2)) := by
  have hb := tripleColour_mul_braid (P := P) (n := n) i j i
  rw [if_pos rfl] at hb
  rw [upperCross_lowerCross_upperCross, lowerCross_upperCross_lowerCross, crossSign, crossSign,
    crossSign, if_neg h, if_pos rfl, if_neg h.symm, one_mul, mul_one, neg_smul, neg_smul, one_smul,
    one_smul, neg_sub_neg, ← mul_sub, hb]

end Cyclotomic

end Canon.KLR

end
