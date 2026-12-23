import Canon.Other.Proofs.Lemmas.Braid.FarClasp
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.StrandLoop

/-!
# A pair of strands brought to the end

A braid with two strands inserted, the first of which turns once around the second, is conjugate
to the braid with a clasp of two new last strands, and adding straight strands commutes with this.

## Main definitions

* `Canon.BraidGroup.pairToLast`: the braid that carries two positions to the last two.
* `Canon.BraidGroup.meridianPair`: the braid with a clasped pair inserted.

## Main results

* `Canon.BraidGroup.inclusion_meridianPair`
* `Canon.BraidGroup.lastLoop_eq_conj_toLast`
* `Canon.BraidGroup.exists_conj_strandLoop`
-/

noncomputable section

namespace Canon.BraidGroup

variable {l m n N M u v : ℕ}

/-- Shifted strands move down by one when a position before them is carried to the last. -/
theorem conj_toLast_shift (hu : u ≤ m) (h : m + l ≤ N) (g : BraidGroup l) :
    toLast N u * shift (m + 1) (show m + 1 + l ≤ N + 1 by omega) g * (toLast N u)⁻¹ =
      inclusion N.le_succ (shift m h g) := by
  have key : ∀ i : Fin (l - 1),
      toLast N u * shift (m + 1) (show m + 1 + l ≤ N + 1 by omega) (σ i) * (toLast N u)⁻¹ =
        inclusion N.le_succ (shift m h (σ i)) := fun i => by
    have hi := i.2
    rw [← natGen_val, shift_natGen _ hi, shift_natGen _ hi,
      inclusion_natGen _ (show m + (i : ℕ) < N - 1 by omega), mul_inv_eq_iff_eq_mul,
      show m + 1 + (i : ℕ) = m + i + 1 by omega,
      natGen_mul_toLast N (show u ≤ m + i by omega) (by omega)]
  induction g using induction_on with
  | one => simp
  | σ_mul i g ih =>
    rw [map_mul, map_mul, map_mul, ← ih, ← key i]
    group
  | inv_σ_mul i g ih =>
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, ← ih, ← key i]
    group

/-- Two passages to the last position, one after the other. -/
theorem toLast_mul_toLast_succ {j : ℕ} (hu : u ≤ j) (hj : j ≤ n) :
    toLast (n + 1) u * toLast (n + 1) (j + 1) =
      inclusion (n + 1).le_succ (toLast n j) * toLast (n + 1) u := by
  rcases eq_or_lt_of_le hj with rfl | h
  · simp [toLast_of_le]
  · rw [toLast_succ _ (show j + 1 < n + 1 by omega), toLast_succ _ h, map_mul,
      inclusion_natGen _ (show j < n + 1 - 1 by omega), ← mul_assoc,
      toLast_mul_toLast_succ (j := j + 1) (by omega) h, mul_assoc, mul_assoc,
      natGen_mul_toLast _ hu (by omega)]
termination_by n - j

/-- The loop of a strand, added at the end, around the strand at `p` is the last clasp, seen from
`p`. -/
theorem lastLoop_eq_conj_toLast (p : Fin (n + 1)) :
    lastLoop (n + 1) p = (inclusion (n + 1).le_succ (toLast n p))⁻¹ * natGen (n + 2) n ^ 2 *
      inclusion (n + 1).le_succ (toLast n p) := by
  have hp := p.2
  set t := inclusion (n + 1).le_succ (toLast n p)
  set a := natGen (n + 2) n
  set T := toLast (n + 1) ((p : ℕ) + 1)
  set b := natGen (n + 2) (p : ℕ)
  have h1 : toLast (n + 1) p = T * b := toLast_succ _ hp
  have h2 : toLast (n + 1) p = a * t := toLast_succ_left (Nat.le_of_lt_succ hp)
  have h3 : a * t * T = t * (T * b) := by
    rw [← h2, toLast_mul_toLast_succ le_rfl (Nat.le_of_lt_succ hp), h1]
  have h4 : T * b * T⁻¹ = t⁻¹ * a * t := by
    rw [mul_inv_eq_iff_eq_mul, ← mul_left_cancel_iff (a := t), ← h3]
    group
  change T * b ^ 2 * T⁻¹ = t⁻¹ * a ^ 2 * t
  rw [pow_two, pow_two, show T * (b * b) * T⁻¹ = (T * b * T⁻¹) * (T * b * T⁻¹) by group, h4]
  group

/-- The braid that carries position `u` to the last and then position `v` of the others to the
last but one. -/
def pairToLast (N u v : ℕ) : BraidGroup (N + 2) :=
  inclusion (N + 1).le_succ (toLast N v) * toLast (N + 1) u

/-- The braid `X` with two strands inserted, the one at `u` and the one at `v` of the others,
that turn once around each other. -/
def meridianPair (u v : ℕ) (X : BraidGroup N) : BraidGroup (N + 2) :=
  (pairToLast N u v)⁻¹ * (inclusion (N.le_add_right 2) X * natGen (N + 2) N ^ 2) *
    pairToLast N u v

theorem toPerm_meridianPair {X : BraidGroup N} (hX : toPerm X = 1) :
    toPerm (meridianPair u v X) = 1 := by
  simp [meridianPair, toPerm_inclusion _ X hX]

theorem pairToLast_mul_meridianPair (X : BraidGroup N) :
    pairToLast N u v * meridianPair u v X * (pairToLast N u v)⁻¹ =
      inclusion (N.le_add_right 2) X * natGen (N + 2) N ^ 2 := by
  rw [meridianPair]
  group

/-- With a straight strand added, a conjugate by the passage to the last two positions is one
by the longer passage, the two crossings of the new strand taken along. -/
theorem inclusion_succ_conj_pairToLast (hu : u ≤ N + 1) (hv : v ≤ N) (Z : BraidGroup (N + 2)) :
    inclusion (N + 2).le_succ ((pairToLast N u v)⁻¹ * Z * pairToLast N u v) =
      (pairToLast (N + 1) u v)⁻¹ * (natGen (N + 3) N * natGen (N + 3) (N + 1) *
        inclusion (N + 2).le_succ Z * (natGen (N + 3) N * natGen (N + 3) (N + 1))⁻¹) *
          pairToLast (N + 1) u v := by
  set a := natGen (N + 3) N
  set b := natGen (N + 3) (N + 1)
  set G := inclusion (N + 2).le_succ (pairToLast N u v) with hG
  have hG' : pairToLast (N + 1) u v = a * b * G := by
    have hc : Commute (inclusion (show N + 1 ≤ N + 3 by omega) (toLast N v)) b :=
      inclusion_commute_natGen _ le_rfl _
    rw [hG, pairToLast, pairToLast, toLast_succ_left hv, toLast_succ_left hu, map_mul, map_mul,
      inclusion_natGen _ (show N < N + 2 - 1 by omega), inclusion_inclusion]
    set t := inclusion (show N + 1 ≤ N + 3 by omega) (toLast N v)
    set t' := inclusion (show N + 2 ≤ N + 3 by omega) (toLast (N + 1) u)
    change a * t * (b * t') = a * b * (t * t')
    rw [mul_assoc a t, ← mul_assoc t, hc.eq]
    group
  rw [map_mul, map_mul, map_inv, hG', ← hG]
  group

/-- The crossings of a new strand carry the clasp of the last two to that of the new last two. -/
theorem conj_clasp_succ (N : ℕ) :
    natGen (N + 3) N * natGen (N + 3) (N + 1) * natGen (N + 3) N ^ 2 *
      (natGen (N + 3) N * natGen (N + 3) (N + 1))⁻¹ = natGen (N + 3) (N + 1) ^ 2 := by
  set a := natGen (N + 3) N
  set b := natGen (N + 3) (N + 1)
  have h : a * b * a * (a * b)⁻¹ = b := by
    rw [mul_inv_eq_iff_eq_mul, ← mul_assoc, natGen_braid (by omega)]
  rw [← conj_pow, h]

/-- A straight strand on the right commutes with inserting a pair. -/
theorem inclusion_succ_meridianPair (hu : u ≤ N + 1) (hv : v ≤ N) (X : BraidGroup N) :
    inclusion (N + 2).le_succ (meridianPair u v X) =
      meridianPair u v (inclusion N.le_succ X) := by
  rw [meridianPair, inclusion_succ_conj_pairToLast hu hv, meridianPair, map_mul, map_pow,
    inclusion_natGen _ (show N < N + 2 - 1 by omega), inclusion_inclusion, inclusion_inclusion,
    ← conj_clasp_succ N]
  set a := natGen (N + 3) N
  set b := natGen (N + 3) (N + 1)
  have hXa : Commute (inclusion (show N ≤ N + 3 by omega) X) (a * b) :=
    (inclusion_commute_natGen _ le_rfl _).mul_right (inclusion_commute_natGen _ N.le_succ _)
  set x := inclusion (show N ≤ N + 3 by omega) X
  change (pairToLast (N + 1) u v)⁻¹ * (a * b * (x * a ^ 2) * (a * b)⁻¹) * pairToLast (N + 1) u v =
    (pairToLast (N + 1) u v)⁻¹ * (x * (a * b * a ^ 2 * (a * b)⁻¹)) * pairToLast (N + 1) u v
  rw [← mul_assoc (a * b), ← hXa.eq]
  group

/-- Straight strands on the right commute with inserting a pair. -/
theorem inclusion_meridianPair (hu : u ≤ N + 1) (hv : v ≤ N) (h : N ≤ M) (X : BraidGroup N) :
    inclusion (Nat.add_le_add_right h 2) (meridianPair u v X) =
      meridianPair u v (inclusion h X) := by
  induction M, h using Nat.le_induction with
  | base => rw [inclusion_le_refl, inclusion_le_refl]
  | succ M h ih =>
    rw [← inclusion_inclusion (Nat.add_le_add_right h 2) (M + 2).le_succ, ih,
      inclusion_succ_meridianPair (by omega) (by omega), inclusion_inclusion]

/-- Straight strands on the right commute with inserting two straight strands. -/
theorem inclusion_conj_pairToLast (hu : u ≤ N + 1) (hv : v ≤ N) (h : N ≤ M) (X : BraidGroup N) :
    inclusion (Nat.add_le_add_right h 2)
        ((pairToLast N u v)⁻¹ * inclusion (N.le_add_right 2) X * pairToLast N u v) =
      (pairToLast M u v)⁻¹ * inclusion (h.trans (M.le_add_right 2)) X * pairToLast M u v := by
  induction M, h using Nat.le_induction with
  | base => rw [inclusion_le_refl]
  | succ M h ih =>
    rw [← inclusion_inclusion (Nat.add_le_add_right h 2) (M + 2).le_succ, ih,
      inclusion_succ_conj_pairToLast (by omega) (by omega), inclusion_inclusion]
    set a := natGen (M + 3) M
    set b := natGen (M + 3) (M + 1)
    have hXa : Commute (inclusion (show N ≤ M + 3 by omega) X) (a * b) :=
      (inclusion_commute_natGen _ h _).mul_right (inclusion_commute_natGen _ (by omega) _)
    rw [← hXa.eq]
    group

/-- The clasp of an inserted pair, the second strand looped backwards around the strand at `k`. -/
theorem inclusion_loop_meridianPair (hu : u ≤ N + 1) (hv : v ≤ N) (h : N ≤ M) (k : Fin N) :
    inclusion (Nat.add_le_add_right h 2)
        ((pairToLast N u v)⁻¹ * (inclusion (N + 1).le_succ (lastLoop N k)⁻¹ *
          natGen (N + 2) N ^ 2) * pairToLast N u v) =
      (pairToLast M u v)⁻¹ * (inclusion (M + 1).le_succ (lastLoop M (k.castLE h))⁻¹ *
        natGen (M + 2) M ^ 2) * pairToLast M u v := by
  induction M, h using Nat.le_induction with
  | base => rw [inclusion_le_refl]; rfl
  | succ M h ih =>
    rw [← inclusion_inclusion (Nat.add_le_add_right h 2) (M + 2).le_succ, ih,
      inclusion_succ_conj_pairToLast (by omega) (by omega), map_mul, map_pow,
      inclusion_natGen _ (show M < M + 2 - 1 by omega), inclusion_inclusion,
      show k.castLE (h.trans M.le_succ) = (k.castLE h).castSucc from rfl, lastLoop_castSucc,
      ← conj_clasp_succ M]
    simp only [map_mul, map_inv, inclusion_inclusion,
      inclusion_natGen (show M + 2 ≤ M + 3 by omega) (show M < M + 2 - 1 by omega)]
    set a := natGen (M + 3) M
    set b := natGen (M + 3) (M + 1)
    have hc : Commute (inclusion (show M + 1 ≤ M + 3 by omega) (lastLoop M (k.castLE h))) b :=
      inclusion_commute_natGen _ le_rfl _
    set x := inclusion (show M + 1 ≤ M + 3 by omega) (lastLoop M (k.castLE h))
    rw [show a * b * (x⁻¹ * a ^ 2) * (a * b)⁻¹ =
      a * (b * x⁻¹) * b⁻¹ * a⁻¹ * (a * b * a ^ 2 * (a * b)⁻¹) by group, ← hc.inv_left.eq]
    group

/-- The position of a strand with two inserted before the end. -/
theorem val_succAbove_succAbove (a : Fin (n + 2)) (b : Fin (n + 1)) (x : Fin n) :
    (a.succAbove (b.succAbove x) : ℕ) =
      if (if (x : ℕ) < b then (x : ℕ) else x + 1) < a then (if (x : ℕ) < b then (x : ℕ) else x + 1)
        else (if (x : ℕ) < b then (x : ℕ) else x + 1) + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp_all

theorem toPerm_pairToLast (a : Fin (n + 2)) (b : Fin (n + 1)) :
    toPerm (pairToLast n a b) a = Fin.last (n + 1) ∧
      toPerm (pairToLast n a b) (a.succAbove b) = (Fin.last n).castSucc ∧
      ∀ x, toPerm (pairToLast n a b) (a.succAbove (b.succAbove x)) = x.castSucc.castSucc := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [pairToLast, map_mul, Equiv.Perm.mul_apply, toPerm_toLast, toPerm_inclusion_last]
  · rw [pairToLast, map_mul, Equiv.Perm.mul_apply, toPerm_toLast_succAbove,
      toPerm_inclusion_castSucc, toPerm_toLast]
  · rw [pairToLast, map_mul, Equiv.Perm.mul_apply, toPerm_toLast_succAbove,
      toPerm_inclusion_castSucc, toPerm_toLast_succAbove]

/-- Conjugation carries the loops of one strand to those of another, exponent sums zero to
exponent sums zero. -/
theorem exists_conj_strandLoop (g : BraidGroup (n + 1)) {i j : Fin (n + 1)}
    (hg : toPerm g i = j) (z : FreeGroup (Fin n)) :
    ∃ z', g * strandLoop i z * g⁻¹ = strandLoop j z' ∧
      (loopExponent z = 1 → loopExponent z' = 1) := by
  have hfix : toPerm (toLast n j * g * (toLast n i)⁻¹) (Fin.last n) = Fin.last n := by
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq.2 (toPerm_toLast n i).symm, hg, toPerm_toLast]
  obtain ⟨X, u, hXu⟩ := exists_eq_inclusion_mul_loop hfix
  refine ⟨loopAction X (u * z * u⁻¹), ?_, fun hz => Multiplicative.toAdd.injective ?_⟩
  · rw [strandLoop_apply, strandLoop_apply, inclusion_conj,
      show g = (toLast n j)⁻¹ * (toLast n j * g * (toLast n i)⁻¹) * toLast n i by group, hXu,
      map_mul (FreeGroup.lift (lastLoop n)), map_mul (FreeGroup.lift (lastLoop n)),
      map_inv (FreeGroup.lift (lastLoop n))]
    group
  · funext p
    obtain ⟨p, rfl⟩ := (toPerm X).surjective p
    rw [loopExponent_loopAction]
    simp [hz]

end Canon.BraidGroup

end
