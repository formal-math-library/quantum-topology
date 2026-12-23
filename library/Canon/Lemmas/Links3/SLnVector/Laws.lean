/-
The laws of the crossings, cups and caps of the vector representation of quantum sl_n.
-/
import Canon.Lemmas.Links3.SLnVector.Legs
import Canon.Published3.SLnSkein.Crossing

/-!
# The laws of the vector representation of quantum `sl_n`

The crossings, cups and caps of `Canon.Published3.SLnSkein.Crossing` satisfy the relations between
elementary tangles.

* `Published3.SLnVector.crossing_rotate_fst`, `Published3.SLnVector.crossing_rotate_snd`: a
  crossing with one strand bent back is an inverse crossing.
* `Published3.SLnVector.crossing_yangBaxter`: the Yang–Baxter equation for all orientations.
* `Published3.SLnVector.sum_cup_mul_cap`, `Published3.SLnVector.sum_cap_mul_cup`: a cup next to a
  cap straightens out.
* `Published3.SLnVector.sum_crossing_mul_cup_right`,
  `Published3.SLnVector.sum_crossing_mul_cup_left`,
  `Published3.SLnVector.sum_cap_mul_crossing_right`,
  `Published3.SLnVector.sum_cap_mul_crossing_left`: cups and caps pass by a strand.
* `Published3.SLnVector.sum_cap_mul_crossing_mul_cup`: the value of a curl.
-/

open Matrix

namespace Published3.SLnVector

open Skein.FramedWeb (arcConstant)

variable {R : Type*} [CommRing R] (v : Rˣ) {n : ℕ}

/-- The quotient of two arc constants is a power of `-q`. -/
theorem arcConstant_mul_inv (i j : Fin n) :
    arcConstant n v j * (arcConstant n v i)⁻¹ = (-(v ^ (2 * n))) ^ ((i : ℤ) - (j : ℤ)) := by
  have hi : ((n - 1 - (i : ℕ) : ℕ) : ℤ) = (n : ℤ) - 1 - i := by omega
  have hj : ((n - 1 - (j : ℕ) : ℕ) : ℤ) = (n : ℤ) - 1 - j := by omega
  rw [arcConstant, arcConstant, mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]
  generalize -(v ^ (2 * n)) = u
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, hi, hj]
  congr 1
  ring

/-- The entries of the crossing of two strands of the same orientation. -/
theorem crossingMatrix_self_apply (b : Bool) (k l i j : Fin n) :
    crossingMatrix v n b b (k, l) (i, j) = (((v ^ 2)⁻¹ : Rˣ) : R) *
      ((if k = j ∧ l = i then (if i = j then ((v ^ (2 * n) : Rˣ) : R) else 1) else 0) +
        if k = i ∧ l = j ∧ i < j then
          ((v ^ (2 * n) : Rˣ) : R) - (((v ^ (2 * n))⁻¹ : Rˣ) : R) else 0) := by
  rw [crossingMatrix, if_pos rfl, Matrix.smul_apply, smul_eq_mul, submatrix_apply,
    QuantumGroup.glRMatrix, of_apply]
  simp only [Prod.swap_prod_mk, id, Prod.mk.injEq]
  congr 2 <;> grind

/-- The entries of the crossing of two strands of opposite orientations. -/
theorem crossingMatrix_apply_of_ne {b c : Bool} (h : b ≠ c) (k l i j : Fin n) :
    crossingMatrix v n b c (k, l) (i, j) = ((v ^ 2 : Rˣ) : R) *
      ((if k = j ∧ l = i then (if i = j.rev then (((v ^ (2 * n))⁻¹ : Rˣ) : R) else 1) else 0) -
        if i = j.rev ∧ l = k.rev ∧ k < j then
          (((-(v ^ (2 * n))) ^ ((k : ℤ) - (j : ℤ)) : Rˣ) : R) *
            (((v ^ (2 * n) : Rˣ) : R) - (((v ^ (2 * n))⁻¹ : Rˣ) : R)) else 0) := by
  rw [crossingMatrix, if_neg h, Matrix.smul_apply, smul_eq_mul, of_apply]
  simp only [Prod.swap_prod_mk, Prod.mk.injEq]

/-- The entries of the crossing. -/
theorem crossing_apply (b c : Bool) (x y : Fin n × Fin n) :
    (crossing v n b c).val x y = crossingMatrix v n b c x y := rfl

/-- The entries of the inverse crossing. -/
theorem crossing_inv_apply (b c : Bool) (k l i j : Fin n) :
    (crossing v n b c)⁻¹.val (k, l) (i, j) = crossingMatrix v⁻¹ n b c (l, k) (j, i) := rfl

private theorem rev_sub_rev (k j : Fin n) : (j.rev : ℤ) - (k.rev : ℤ) = (k : ℤ) - (j : ℤ) := by
  rw [Fin.val_rev, Fin.val_rev]
  omega

private theorem zpow_sub_mul_zpow_sub (u : Rˣ) (a b : ℤ) :
    ((u ^ (a - b) : Rˣ) : R) * ((u ^ (b - a) : Rˣ) : R) = 1 := by
  rw [← Units.val_mul, ← zpow_add, sub_add_sub_cancel', sub_self, zpow_zero, Units.val_one]

/-- The crossing does not change under a half turn of the picture. -/
theorem crossingMatrix_rev (b c : Bool) (k l i j : Fin n) :
    crossingMatrix v n b c (l.rev, k.rev) (j.rev, i.rev) = crossingMatrix v n b c (k, l) (i, j) := by
  by_cases h : b = c
  · subst h
    simp only [crossingMatrix_self_apply, Fin.rev_inj, Fin.rev_lt_rev]
    congr 2 <;> grind
  · simp only [crossingMatrix_apply_of_ne _ h, Fin.rev_inj, Fin.rev_rev, Fin.rev_lt_rev,
      rev_sub_rev]
    refine congrArg (_ * ·) (congrArg₂ (· - ·) ?_ ?_)
    · grind
    · by_cases h1 : i = j.rev ∧ l = k.rev
      · obtain ⟨rfl, rfl⟩ := h1
        simp
      · rw [if_neg fun h => h1 ⟨h.1.symm, h.2.1.symm⟩, if_neg fun h => h1 ⟨h.1, h.2.1⟩]

/-- A crossing with its second strand bent back is the inverse crossing. -/
theorem crossing_rotate_snd (b c : Bool) (k l i j : Fin n) :
    (crossing v n b c).val (k, l) (i, j) =
      ((arcConstant n v j * (arcConstant n v k)⁻¹ : Rˣ) : R) *
        (crossing v n b (!c))⁻¹.val (l, j.rev) (k.rev, i) := by
  rw [arcConstant_mul_inv, crossing_inv_apply, crossing_apply]
  by_cases h : b = c
  · subst h
    rw [crossingMatrix_self_apply, crossingMatrix_apply_of_ne _ (by simp)]
    simp only [inv_pow, inv_inv, Fin.rev_rev, Fin.rev_inj, Fin.rev_lt_rev, rev_sub_rev]
    generalize hq : v ^ (2 * n) = q
    have hu : (-q⁻¹ : Rˣ) = (-q)⁻¹ := by simp
    rw [hu, inv_zpow', neg_sub, mul_left_comm]
    refine congrArg (_ * ·) ?_
    by_cases h1 : k = j ∧ l = i
    · obtain ⟨rfl, rfl⟩ := h1
      have h2 : ¬ (k = l ∧ l = k ∧ l < k) := fun h => h.2.2.ne h.2.1
      have h3 : ¬ (l = k ∧ l = k ∧ k < l) := fun h => h.2.2.ne h.1.symm
      simp [h2]
    · have h1' : ¬ (j = k ∧ l = i) := fun h => h1 ⟨h.1.symm, h.2⟩
      rw [if_neg h1, if_neg h1']
      by_cases h2 : k = i ∧ l = j ∧ i < j
      · obtain ⟨rfl, rfl, h3⟩ := h2
        simp only [true_and, if_pos h3]
        linear_combination ((↑q⁻¹ : R) - q) * zpow_sub_mul_zpow_sub (-q) k l
      · have h3 : ¬ (i = k ∧ l = j ∧ k < j) := fun h => h2 ⟨h.1.symm, h.2.1, h.1 ▸ h.2.2⟩
        rw [if_neg h2, if_neg h3]
        simp
  · have h' : b = !c := by revert h; revert b c; decide
    subst h'
    rw [crossingMatrix_self_apply, crossingMatrix_apply_of_ne _ (by simp)]
    simp only [inv_pow, inv_inv, Fin.rev_inj]
    rw [mul_left_comm]
    refine congrArg (_ * ·) ?_
    by_cases h1 : k = j ∧ l = i
    · obtain ⟨rfl, rfl⟩ := h1
      have h2 : ¬ (k.rev = l ∧ l = k.rev ∧ l < k.rev) := fun h => h.2.2.ne h.2.1
      simp only [and_self, if_true, sub_self, zpow_zero, Units.val_one, one_mul, lt_irrefl,
        and_false, if_false, sub_zero, if_neg h2, add_zero]
    · have h1' : ¬ (j = k ∧ l = i) := fun h => h1 ⟨h.1.symm, h.2⟩
      rw [if_neg h1, if_neg h1']
      by_cases h2 : i = j.rev ∧ l = k.rev ∧ k < j
      · have h3 : j.rev = i ∧ l = k.rev ∧ i < k.rev :=
          ⟨h2.1.symm, h2.2.1, by rw [h2.1]; exact Fin.rev_lt_rev.2 h2.2.2⟩
        rw [if_pos h2, if_pos h3]
        ring
      · have h3 : ¬ (j.rev = i ∧ l = k.rev ∧ i < k.rev) := fun h =>
          h2 ⟨h.1.symm, h.2.1, Fin.rev_lt_rev.1 (h.1 ▸ h.2.2)⟩
        rw [if_neg h2, if_neg h3]
        ring

/-- A crossing with its first strand bent back is the inverse crossing. -/
theorem crossing_rotate_fst (b c : Bool) (k l i j : Fin n) :
    (crossing v n b c).val (k, l) (i, j) =
      ((arcConstant n v l * (arcConstant n v i)⁻¹ : Rˣ) : R) *
        (crossing v n (!b) c)⁻¹.val (i.rev, k) (j, l.rev) := by
  have h1 : crossingMatrix v⁻¹ n (!b) c = crossingMatrix v⁻¹ n b (!c) := by
    cases b <;> cases c <;> rfl
  have h2 := crossing_rotate_snd v b c l.rev k.rev j.rev i.rev
  rw [crossing_apply, crossingMatrix_rev, arcConstant_mul_inv, rev_sub_rev, crossing_inv_apply,
    Fin.rev_rev, Fin.rev_rev] at h2
  rw [crossing_apply, h2, arcConstant_mul_inv, crossing_inv_apply, h1, ← crossingMatrix_rev,
    Fin.rev_rev, Fin.rev_rev]

/-- The Yang–Baxter equation for strands of the orientations `a`, `b` and `c`. -/
private def ThirdMove (v : Rˣ) (n : ℕ) (a b c : Bool) : Prop :=
  onFirst n (crossing v n b c) * onLast n (crossing v n a c) * onFirst n (crossing v n a b) =
    onLast n (crossing v n a b) * onFirst n (crossing v n a c) * onLast n (crossing v n b c)

private theorem thirdMove_of_not {a b c : Bool} (h : ThirdMove v n a b (!c)) :
    ThirdMove v n a b c := by
  have h1 : onLast n (crossing v n a (!c))⁻¹ * onFirst n (crossing v n b (!c))⁻¹ *
      onLast n (crossing v n a b) =
      onFirst n (crossing v n a b) * onLast n (crossing v n b (!c))⁻¹ *
        onFirst n (crossing v n a (!c))⁻¹ := by
    rw [ThirdMove] at h
    rw [map_inv, map_inv, map_inv, map_inv, eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
    rw [mul_assoc, mul_assoc, ← mul_assoc (onLast n (crossing v n a b)), ← h]
    group
  rw [ThirdMove, Units.ext_iff]
  ext ⟨p, q, w⟩ ⟨i, j, k⟩
  have h2 := congrArg (fun M : (Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) R)ˣ =>
    M.val (q, w, k.rev) (p.rev, i, j)) h1
  simp only [Units.val_mul, onFirst_val, onLast_val, leg12_mul_leg23_mul_leg12_apply,
    leg23_mul_leg12_mul_leg23_apply] at h2 ⊢
  have hc : ∀ u : Fin n, (((arcConstant n v u)⁻¹ : Rˣ) : R) * (arcConstant n v u : R) = 1 :=
    fun u => Units.inv_mul _
  have hL := congrArg (((arcConstant n v k * (arcConstant n v p)⁻¹ : Rˣ) : R) * ·) h2
  simp only [Finset.mul_sum] at hL
  refine Eq.trans ?_ (hL.trans ?_)
  · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      Fintype.sum_equiv Fin.revPerm _ _ fun u => ?_
    rw [crossing_rotate_snd v b c, crossing_rotate_snd v a c, Fin.revPerm_apply]
    simp only [Units.val_mul]
    linear_combination ((arcConstant n v k).val * (arcConstant n v p)⁻¹.val *
      ((crossing v n a !c)⁻¹.val (w, k.rev) (u.rev, t) *
        (crossing v n b !c)⁻¹.val (q, u.rev) (p.rev, s) *
          (crossing v n a b).val (s, t) (i, j))) * hc u
  · rw [Finset.sum_comm]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun s => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
    rw [crossing_rotate_snd v b c, crossing_rotate_snd v a c, Fin.revPerm_apply, Fin.rev_rev]
    simp only [Units.val_mul]
    linear_combination (-((arcConstant n v k).val * (arcConstant n v p)⁻¹.val *
      ((crossing v n a b).val (q, w) (u, t) * (crossing v n b !c)⁻¹.val (t, k.rev) (s, j) *
        (crossing v n a !c)⁻¹.val (u, s) (p.rev, i)))) * hc s.rev

/-- A half turn of the third Reidemeister move. -/
private theorem thirdMove_reverse {a b c : Bool} (h : ThirdMove v n a b c) :
    ThirdMove v n c b a := by
  have hs : ∀ a b : Bool, crossing v n a b = crossing v n b a := fun a b => by
    cases a <;> cases b <;> rfl
  have hr : ∀ (a b : Bool) (k l i j : Fin n), (crossing v n a b).val (k, l) (i, j) =
      (crossing v n a b).val (l.rev, k.rev) (j.rev, i.rev) := fun a b k l i j =>
    (crossingMatrix_rev v a b k l i j).symm
  rw [ThirdMove, Units.ext_iff]
  ext ⟨p, q, w⟩ ⟨i, j, k⟩
  have h2 := congrArg (fun M : (Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) R)ˣ =>
    M.val (w.rev, q.rev, p.rev) (k.rev, j.rev, i.rev)) h
  simp only [Units.val_mul, onFirst_val, onLast_val, leg12_mul_leg23_mul_leg12_apply,
    leg23_mul_leg12_mul_leg23_apply] at h2 ⊢
  rw [hs b a, hs c a, hs c b]
  refine Eq.trans ?_ (h2.symm.trans ?_)
  · rw [Finset.sum_comm]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun t => Fintype.sum_equiv Fin.revPerm _ _ fun s =>
      Fintype.sum_equiv Fin.revPerm _ _ fun u => ?_
    rw [hr a b, hr a c, hr b c]
    rfl
  · rw [Finset.sum_comm]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun t => Fintype.sum_equiv Fin.revPerm _ _ fun s =>
      Fintype.sum_equiv Fin.revPerm _ _ fun u => ?_
    rw [hr b c q, hr a c p, hr a b _ _ j]
    simp

private theorem leg12_crossing_mulVec (b : Bool) (f : Fin n × Fin n × Fin n → R) (i j l : Fin n) :
    (QuantumGroup.leg12 (crossing v n b b).val *ᵥ f) (i, j, l) = (((v ^ 2)⁻¹ : Rˣ) : R) *
      (QuantumGroup.glRDiag (v ^ (2 * n)) j i * f (j, i, l) +
        QuantumGroup.glROff (v ^ (2 * n)) j i * f (i, j, l)) := by
  have h := crossingMatrix_self_mulVec v b (fun y => f (y.1, y.2, l)) i j
  rw [← h]
  simp [QuantumGroup.leg12, mulVec, dotProduct, Fintype.sum_prod_type, crossing]

private theorem leg23_crossing_mulVec (b : Bool) (f : Fin n × Fin n × Fin n → R) (i j l : Fin n) :
    (QuantumGroup.leg23 (crossing v n b b).val *ᵥ f) (i, j, l) = (((v ^ 2)⁻¹ : Rˣ) : R) *
      (QuantumGroup.glRDiag (v ^ (2 * n)) l j * f (i, l, j) +
        QuantumGroup.glROff (v ^ (2 * n)) l j * f (i, j, l)) := by
  have h := crossingMatrix_self_mulVec v b (fun y => f (i, y)) j l
  rw [← h]
  simp [QuantumGroup.leg23, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_ite_irrel, crossing]

private theorem thirdMove_self (b : Bool) : ThirdMove v n b b b := by
  rw [ThirdMove, Units.ext_iff]
  refine Matrix.ext_of_mulVec_single fun s => funext ?_
  rintro ⟨i, j, l⟩
  generalize (Pi.single s 1 : Fin n × Fin n × Fin n → R) = f
  simp only [Units.val_mul, onFirst_val, onLast_val, ← mulVec_mulVec, leg12_crossing_mulVec,
    leg23_crossing_mulVec]
  generalize v ^ (2 * n) = q
  generalize (v ^ 2)⁻¹ = u
  have h1 : (q : R) * ↑q⁻¹ = 1 := q.mul_inv
  rcases lt_trichotomy i j with h | h | h <;> rcases lt_trichotomy j l with h' | h' | h' <;>
    rcases lt_trichotomy i l with h'' | h'' | h'' <;>
    first
      | (exfalso; omega)
      | (simp [QuantumGroup.glRDiag, QuantumGroup.glROff, h, h', h'', h.ne, h'.ne, h''.ne, h.ne',
          h'.ne', h''.ne', not_lt.2 h.le, not_lt.2 h'.le, not_lt.2 h''.le] <;> grind)
      | (simp only [QuantumGroup.glRDiag, QuantumGroup.glROff]; grind)

/-- **The Yang–Baxter equation** for strands of all orientations. -/
theorem crossing_yangBaxter (a b c : Bool) :
    onFirst n (crossing v n b c) * onLast n (crossing v n a c) * onFirst n (crossing v n a b) =
      onLast n (crossing v n a b) * onFirst n (crossing v n a c) * onLast n (crossing v n b c) := by
  have h1 : ThirdMove v n true true false := thirdMove_of_not v (thirdMove_self v true)
  have h2 : ThirdMove v n false true false := thirdMove_of_not v (thirdMove_reverse v h1)
  cases a <;> cases b <;> cases c
  exacts [thirdMove_self v true, h1, h2, thirdMove_reverse v h1, thirdMove_reverse v h1, h2, h1,
    thirdMove_self v true]

private theorem cup_apply (i j : Fin n) :
    cup v n (i, j) = if j = i.rev then (arcConstant n v j : R) else 0 := by
  have h : (i = j.rev) = (j = i.rev) := by
    rw [eq_iff_iff]
    constructor <;> rintro rfl <;> simp
  simp only [cup, h]

private theorem cap_apply (i j : Fin n) :
    cap v n (i, j) = if j = i.rev then (((arcConstant n v i)⁻¹ : Rˣ) : R) else 0 := by
  have h : (i = j.rev) = (j = i.rev) := by
    rw [eq_iff_iff]
    constructor <;> rintro rfl <;> simp
  simp only [cap, h]

/-- A strand with a cup on its right and a cap on its left is straight. -/
theorem sum_cup_mul_cap (i k : Fin n) :
    ∑ j, cup v n (i, j) * cap v n (j, k) = if i = k then 1 else 0 := by
  rw [Finset.sum_eq_single i.rev (fun j _ hj => by rw [cup_apply, if_neg hj, zero_mul]) (by simp),
    cup_apply, cap_apply, if_pos rfl, Fin.rev_rev, mul_ite, mul_zero, Units.mul_inv]
  simp only [eq_comm]

/-- A strand with a cap on its right and a cup on its left is straight. -/
theorem sum_cap_mul_cup (i k : Fin n) :
    ∑ j, cap v n (i, j) * cup v n (j, k) = if i = k then 1 else 0 := by
  rw [Finset.sum_eq_single i.rev (fun j _ hj => by rw [cap_apply, if_neg hj, zero_mul]) (by simp),
    cup_apply, cap_apply, if_pos rfl, Fin.rev_rev]
  by_cases h : k = i
  · rw [h, if_pos rfl, if_pos rfl, Units.inv_mul]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

/-- The constants of two conjugate states multiply to the value of a full twist. -/
theorem arcConstant_mul_rev (i : Fin n) :
    arcConstant n v i * arcConstant n v i.rev = twist v n := by
  have hi := i.isLt
  have h1 : n - 1 - (i : ℕ) + (n - 1 - (i.rev : ℕ)) = n - 1 := by
    rw [Fin.val_rev]
    omega
  have h2 : n - 1 + (n - 1) + 2 * n * (n - 1) = 2 * (n ^ 2 - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : (m + 1) ^ 2 - 1 = m ^ 2 + 2 * m := by
      rw [show (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 by ring, Nat.add_sub_cancel]
    rw [this, Nat.add_sub_cancel]
    ring
  rw [arcConstant, arcConstant, mul_mul_mul_comm, ← pow_add, ← pow_add, h1, neg_pow, ← pow_mul,
    mul_left_comm, ← pow_add, h2, twist]

/-- A crossing times its inverse. -/
private theorem sum_mul_inv (X : (Matrix (Fin n × Fin n) (Fin n × Fin n) R)ˣ) (i j k l : Fin n) :
    ∑ s, ∑ t, X.val (i, j) (s, t) * X⁻¹.val (s, t) (k, l) =
      if i = k ∧ j = l then 1 else 0 := by
  have h := congrFun (congrFun X.mul_inv (i, j)) (k, l)
  rw [mul_apply, Fintype.sum_prod_type, one_apply] at h
  simpa only [Prod.mk.injEq] using h

private theorem sum_inv_mul (X : (Matrix (Fin n × Fin n) (Fin n × Fin n) R)ˣ) (i j k l : Fin n) :
    ∑ s, ∑ t, X⁻¹.val (i, j) (s, t) * X.val (s, t) (k, l) =
      if i = k ∧ j = l then 1 else 0 := by
  simpa using sum_mul_inv X⁻¹ i j k l

/-- A cup on the right of a strand passes to its left. -/
theorem sum_crossing_mul_cup_right (a b : Bool) (i p r w : Fin n) :
    ∑ t, ∑ k, ∑ j, (crossing v n a (!b)).val (r, w) (t, k) * (crossing v n a b).val (p, t) (i, j) *
      cup v n (j, k) = if w = i then cup v n (p, r) else 0 := by
  have h1 : ∀ t k, ∑ j, (crossing v n a (!b)).val (r, w) (t, k) *
      (crossing v n a b).val (p, t) (i, j) * cup v n (j, k) =
      (arcConstant n v p.rev : R) * ((crossing v n a (!b)).val (r, w) (t, k) *
        (crossing v n a (!b))⁻¹.val (t, k) (p.rev, i)) := fun t k => by
    simp only [cup, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hc : arcConstant n v k.rev * (arcConstant n v p)⁻¹ * arcConstant n v k =
        arcConstant n v p.rev := by
      rw [mul_right_comm, mul_comm (arcConstant n v k.rev), arcConstant_mul_rev,
        ← arcConstant_mul_rev v p, mul_comm (arcConstant n v p), mul_inv_cancel_right]
    rw [crossing_rotate_snd v a b, ← hc, Fin.rev_rev]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => h1 t k]
  simp only [← Finset.mul_sum, sum_mul_inv]
  rw [cup_apply]
  split_ifs <;> simp_all

/-- A cup on the left of a strand passes to its right. -/
theorem sum_crossing_mul_cup_left (a b : Bool) (i p r w : Fin n) :
    ∑ j, ∑ t, ∑ k, (crossing v n b a).val (p, r) (j, t) * (crossing v n (!b) a).val (t, w) (k, i) *
      cup v n (j, k) = if p = i then cup v n (r, w) else 0 := by
  have h1 : ∀ j t, ∑ k, (crossing v n b a).val (p, r) (j, t) *
      (crossing v n (!b) a).val (t, w) (k, i) * cup v n (j, k) =
      (arcConstant n v w : R) * ((crossing v n b a).val (p, r) (j, t) *
        (crossing v n b a)⁻¹.val (j, t) (i, w.rev)) := fun j t => by
    simp only [cup_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [crossing_rotate_fst v (!b) a, Bool.not_not, Fin.rev_rev]
    have hc : (((arcConstant n v j.rev)⁻¹ : Rˣ) : R) * (arcConstant n v j.rev : R) = 1 :=
      Units.inv_mul _
    rw [Units.val_mul]
    linear_combination ((arcConstant n v w : R) * ((crossing v n b a).val (p, r) (j, t) *
        (crossing v n b a)⁻¹.val (j, t) (i, w.rev))) * hc
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => h1 j t]
  simp only [← Finset.mul_sum, sum_mul_inv]
  rw [cup]
  split_ifs <;> simp_all

/-- A cap on the right of a strand passes to its left. -/
theorem sum_cap_mul_crossing_right (a b : Bool) (i j k w : Fin n) :
    ∑ p, ∑ t, ∑ r, cap v n (p, r) * (crossing v n a (!b)).val (r, w) (t, k) *
      (crossing v n a b).val (p, t) (i, j) = if w = i then cap v n (j, k) else 0 := by
  have h1 : ∀ p t, ∑ r, cap v n (p, r) * (crossing v n a (!b)).val (r, w) (t, k) *
      (crossing v n a b).val (p, t) (i, j) =
      (((arcConstant n v k.rev)⁻¹ : Rˣ) : R) * ((crossing v n a b)⁻¹.val (w, k.rev) (p, t) *
        (crossing v n a b).val (p, t) (i, j)) := fun p t => by
    simp only [cap_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hc : (arcConstant n v p)⁻¹ * (arcConstant n v k * (arcConstant n v p.rev)⁻¹) =
        (arcConstant n v k.rev)⁻¹ := by
      rw [mul_left_comm, ← mul_inv, arcConstant_mul_rev, ← arcConstant_mul_rev v k, mul_inv,
        mul_inv_cancel_left]
    rw [crossing_rotate_snd v a (!b), ← hc, Fin.rev_rev, Bool.not_not]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => h1 p t]
  simp only [← Finset.mul_sum, sum_inv_mul]
  rw [cap]
  split_ifs <;> simp_all

/-- A cap on the left of a strand passes to its right. -/
theorem sum_cap_mul_crossing_left (a b : Bool) (i j k p : Fin n) :
    ∑ t, ∑ w, ∑ r, cap v n (r, w) * (crossing v n b a).val (p, r) (j, t) *
      (crossing v n (!b) a).val (t, w) (k, i) = if p = i then cap v n (j, k) else 0 := by
  have h1 : ∀ t w, ∑ r, cap v n (r, w) * (crossing v n b a).val (p, r) (j, t) *
      (crossing v n (!b) a).val (t, w) (k, i) =
      (((arcConstant n v j)⁻¹ : Rˣ) : R) * ((crossing v n (!b) a)⁻¹.val (j.rev, p) (t, w) *
        (crossing v n (!b) a).val (t, w) (k, i)) := fun t w => by
    simp only [cap, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [crossing_rotate_fst v b a, Fin.rev_rev]
    have hc : (((arcConstant n v w.rev)⁻¹ : Rˣ) : R) * (arcConstant n v w.rev : R) = 1 :=
      Units.inv_mul _
    rw [Units.val_mul]
    linear_combination ((((arcConstant n v j)⁻¹ : Rˣ) : R) *
      ((crossing v n (!b) a)⁻¹.val (j.rev, p) (t, w) *
        (crossing v n (!b) a).val (t, w) (k, i))) * hc
  rw [Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => h1 t w]
  simp only [← Finset.mul_sum, sum_inv_mul]
  rw [cap_apply]
  by_cases hk : k = j.rev
  · subst hk
    simp
  · rw [if_neg hk, if_neg fun h => hk h.1.symm, mul_zero, ite_self]

private theorem sum_gt_zpow (u : Rˣ) (i : Fin n) :
    ∑ l : Fin n, (if i < l then ((↑u⁻¹ : R) - u) * ((u ^ ((l : ℤ) - (l.rev : ℤ)) : Rˣ) : R)
      else 0) = ((u ^ ((i : ℤ) - (i.rev : ℤ) + 1) : Rˣ) : R) - ((u ^ n : Rˣ) : R) := by
  have h1 : ∀ N : ℕ, (i : ℕ) + 1 ≤ N → ∑ l ∈ Finset.range N, (if (i : ℕ) < l then
      ((↑u⁻¹ : R) - u) * ((u ^ (2 * (l : ℤ) + 1 - n) : Rˣ) : R) else 0) =
        ((u ^ (2 * (i : ℤ) + 2 - n) : Rˣ) : R) - ((u ^ (2 * (N : ℤ) - n) : Rˣ) : R) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      rw [Finset.sum_eq_zero fun l hl => if_neg (by rw [Finset.mem_range] at hl; omega)]
      push_cast
      rw [show 2 * ((i : ℤ) + 1) - n = 2 * (i : ℤ) + 2 - n by ring, sub_self]
    | succ N hN ih =>
      rw [Finset.sum_range_succ, ih, if_pos (by omega), sub_mul, ← Units.val_mul, ← Units.val_mul,
        ← zpow_one_add, ← zpow_neg_one, ← zpow_add,
        show -1 + (2 * (N : ℤ) + 1 - n) = 2 * (N : ℤ) - n by ring,
        show 1 + (2 * (N : ℤ) + 1 - n) = 2 * ((N + 1 : ℕ) : ℤ) - n by push_cast; ring]
      ring
  have h2 := h1 n i.isLt
  rw [← Fin.sum_univ_eq_sum_range (fun l => if (i : ℕ) < l then
      ((↑u⁻¹ : R) - u) * ((u ^ (2 * (l : ℤ) + 1 - n) : Rˣ) : R) else 0)] at h2
  have h3 : ∀ l : Fin n, (l : ℤ) - (l.rev : ℤ) = 2 * (l : ℤ) + 1 - n := fun l => by
    rw [Fin.val_rev]
    omega
  simp only [h3, Fin.lt_def]
  rw [h2, show 2 * (n : ℤ) - n = (n : ℕ) by ring, zpow_natCast]
  congr 4
  ring

/-- A positive curl on the right of a strand is a full positive twist. -/
theorem sum_cap_mul_crossing_mul_cup (b : Bool) (i m : Fin n) :
    ∑ l, ∑ k, ∑ j, cap v n (l, k) * (crossing v n b b).val (m, l) (i, j) * cup v n (j, k) =
      if m = i then (twist v n : R) else 0 := by
  have h1 : ∀ l, ∑ k, ∑ j, cap v n (l, k) * (crossing v n b b).val (m, l) (i, j) * cup v n (j, k) =
      (((-(v ^ (2 * n))) ^ ((l : ℤ) - (l.rev : ℤ)) : Rˣ) : R) *
        (crossing v n b b).val (m, l) (i, l) := fun l => by
    simp only [cup, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, cap_apply,
      ite_mul, zero_mul, Fin.rev_rev]
    rw [← arcConstant_mul_inv, Units.val_mul]
    ring
  rw [Finset.sum_congr rfl fun l _ => h1 l]
  by_cases h : m = i
  · subst h
    have h2 : ∀ l : Fin n, (((-(v ^ (2 * n))) ^ ((l : ℤ) - (l.rev : ℤ)) : Rˣ) : R) *
        (crossing v n b b).val (m, l) (m, l) =
        (((v ^ 2)⁻¹ : Rˣ) : R) * ((if l = m then ((v ^ (2 * n) : Rˣ) : R) *
          (((-(v ^ (2 * n))) ^ ((m : ℤ) - (m.rev : ℤ)) : Rˣ) : R) else 0) +
            if m < l then ((↑(-(v ^ (2 * n)))⁻¹ : R) - ((-(v ^ (2 * n)) : Rˣ) : R)) *
              (((-(v ^ (2 * n))) ^ ((l : ℤ) - (l.rev : ℤ)) : Rˣ) : R) else 0) := fun l => by
      have hi : (-(v ^ (2 * n)) : Rˣ)⁻¹ = -(v ^ (2 * n))⁻¹ := by simp
      rw [crossing_apply, crossingMatrix_self_apply]
      rcases lt_trichotomy m l with h | rfl | h
      · rw [if_neg fun h' => h.ne h'.1, if_neg h.ne', if_pos ⟨rfl, rfl, h⟩, if_pos h, hi,
          Units.val_neg, Units.val_neg]
        ring
      · simp only [and_self, if_true, lt_irrefl, and_false, if_false]
        ring
      · rw [if_neg fun h' => h.ne' h'.1, if_neg h.ne, if_neg fun h' => h.not_gt h'.2.2,
          if_neg h.not_gt]
        ring
    rw [Finset.sum_congr rfl fun l _ => h2 l, ← Finset.mul_sum, Finset.sum_add_distrib,
      sum_gt_zpow, Finset.sum_ite_eq', if_pos (Finset.mem_univ m), if_pos rfl]
    have hn : 2 * n * n = 2 + 2 * (n ^ 2 - 1) := by
      have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by have := m.isLt; omega)
      zify [this]
      ring
    have h3 : ((v ^ 2)⁻¹ : Rˣ) * -(-(v ^ (2 * n))) ^ n = twist v n := by
      have h1 : (-1 : Rˣ) ^ n = -(-1) ^ (n - 1) := by
        conv_lhs => rw [show n = n - 1 + 1 by have := m.isLt; omega]
        rw [pow_succ, mul_neg_one]
      rw [neg_pow, ← pow_mul, hn, pow_add, twist, h1, neg_mul, neg_neg, mul_left_comm,
        inv_mul_cancel_left]
    rw [← h3, zpow_add_one]
    push_cast
    ring
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [crossing_apply, crossingMatrix_self_apply, if_neg fun h' => h (h'.1.trans h'.2),
      if_neg fun h' => h h'.1]
    ring

end Published3.SLnVector
