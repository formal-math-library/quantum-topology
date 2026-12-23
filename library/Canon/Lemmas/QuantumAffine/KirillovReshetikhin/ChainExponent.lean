import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Factors

/-!
# The exponents of a chain

Coordinates of the exponents of a chain: at the node of the string they are a string minus the
strings removed by the factors `A`, at another node they are the tiles of the T-system factors.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {i : I}

omit [Fintype I] [DecidableEq I] in
/-- A string has no exponents at other nodes. -/
theorem stringExponent_apply_of_ne (r : ℂˣ) (n : ℕ) (a : ℂˣ) {x : I × ℂˣ} (h : x.1 ≠ i) :
    stringExponent r i n a x = 0 := by
  rw [stringExponent, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun t _ => Finsupp.single_eq_of_ne fun he => h (congrArg Prod.fst he)

omit [Fintype I] [DecidableEq I] in
/-- A string lies to the left of the points beyond its last variable. -/
theorem stringExponent_mem_leftExponents (n : ℕ) (a : ℂˣ) {B : ℂˣ}
    (h : ∀ t < n, ∃ e : ℕ, a * qPow C q i ^ (2 * t) * q ^ e = B) :
    stringExponent (qPow C q i) i n a ∈ leftExponents (I := I) q B :=
  Submodule.sum_mem _ fun t ht => single_mem_leftExponents 1 (h t (Finset.mem_range.mp ht))

/-- An exponent of `A_{i,a r}` at node `i`, with `r = q_i`. -/
theorem aExponent_apply_self (a x : ℂˣ) :
    aExponent C q i (a * qPow C q i) (i, x) =
      (Finsupp.single a 1 + Finsupp.single (a * qPow C q i ^ 2) 1 : ℂˣ →₀ ℤ) x := by
  have h : nodeExponent i (aExponent C q i (a * qPow C q i)) =
      (Finsupp.single ((), a) 1 + Finsupp.single ((), a * qPow C q i ^ 2) 1 :
        Unit × ℂˣ →₀ ℤ) := by
    rw [aExponent, nodeExponent_rootExponent, rootExponent,
      show (Finset.univ : Finset Unit).erase () = ∅ from rfl, Finset.sum_empty, sub_zero, pow_one]
    simp [qPow, pow_two, mul_assoc]
  rw [← nodeExponent_apply i, h]
  simp [Finsupp.single_apply]

/-- An exponent of `A_{i,c}` at another node. -/
theorem aExponent_apply_of_ne {j : I} (hj : j ≠ i) (c x : ℂˣ) :
    aExponent C q i c (j, x) = -(∑ l ∈ Finset.range (-C.cartan j i).toNat,
      Finsupp.single (j, c * qPow C q j ^ (2 * (l : ℤ) + 1 - (-C.cartan j i).toNat)) 1 :
        I × ℂˣ →₀ ℤ) (j, x) := by
  rw [aExponent, rootExponent, Finsupp.sub_apply, Finsupp.add_apply,
    Finsupp.single_eq_of_ne fun he => hj (congrArg Prod.fst he),
    Finsupp.single_eq_of_ne fun he => hj (congrArg Prod.fst he), add_zero, zero_sub,
    Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · rfl
  · intro l _ hl
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun k _ =>
      Finsupp.single_eq_of_ne fun he => hl (congrArg Prod.fst he).symm
  · exact fun h => absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h

/-- The exponents of a chain at the node of its string. -/
theorem chainExponent_apply_self (n : ℕ) (b : ℂˣ) (m : ℕ) (x : ℂˣ) :
    chainExponent C q i n b m (i, x) = stringExponent (qPow C q i) i m b (i, x) +
      stringExponent (qPow C q i) i m (b * qPow C q i ^ 2) (i, x) -
        stringExponent (qPow C q i) i n (b * qPow C q i ^ 2) (i, x) := by
  have h : ∀ t, rootString C q i b t (i, x) = stringExponent (qPow C q i) i t b (i, x) +
      stringExponent (qPow C q i) i t (b * qPow C q i ^ 2) (i, x) := fun t => by
    simp only [rootString, stringExponent, Finsupp.finsetSum_apply, ← Finset.sum_add_distrib,
      aExponent_apply_self]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [Finsupp.single_apply, mul_right_comm]
  rw [chainExponent, Finsupp.add_apply, Finsupp.sub_apply, h, h]
  ring

/-- The exponents of a chain at another node are those of the T-system strings. -/
theorem chainExponent_apply_of_ne (hC : C.IsFiniteType) {j : I} (hj : j ≠ i) {n : ℕ} (b : ℂˣ)
    {m : ℕ} (hm : m ≤ n) (x : ℂˣ) :
    chainExponent C q i n b m (j, x) = ((tSystemParameters C q i j (n - m)
      (b * qPow C q i ^ (2 * m))).map fun p =>
        stringExponent (qPow C q j) j p.1 p.2).sum (j, x) := by
  rw [sum_tSystemParameters q hC hj, chainExponent, Finsupp.add_apply, Finsupp.sub_apply,
    stringExponent_apply_of_ne _ _ _ (show ((j, x) : I × ℂˣ).1 ≠ i from hj), rootString,
    rootString, ← Finset.sum_range_add_sum_Ico _ hm, Finsupp.add_apply, Finset.sum_Ico_eq_sum_range,
    zero_sub, neg_add_rev, neg_add_cancel_right]
  simp only [Finsupp.finsetSum_apply, aExponent_apply_of_ne hj, Finset.sum_neg_distrib, neg_neg]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc b (qPow C q i ^ (2 * m)), ← pow_add, mul_add]

/-- A chain lies to the left of every point beyond `b r^{2n}`. -/
theorem chainExponent_mem_leftExponents (hC : C.IsFiniteType) {n : ℕ} (b : ℂˣ) {m : ℕ}
    (hm : m ≤ n) :
    chainExponent C q i n b m ∈ leftExponents q (b * qPow C q i ^ (2 * n)) := by
  have hA : ∀ t ≤ n, rootString C q i b t ∈ leftExponents q (b * qPow C q i ^ (2 * n)) :=
    fun t ht => Submodule.sum_mem _ fun u hu => rootExponent_mem_leftExponents hC.shortStrings i
      ⟨C.d i * (2 * (n - u - 1)), by
        have hu' := Finset.mem_range.mp hu
        rw [pow_mul q (C.d i), ← show qPow C q i = q ^ C.d i from rfl, mul_assoc _ (qPow C q i) (qPow C q i),
          ← pow_two, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
        congr 2
        omega⟩
  refine add_mem (sub_mem (stringExponent_mem_leftExponents n b fun t ht =>
    ⟨C.d i * (2 * (n - t)), ?_⟩) (hA n le_rfl)) (hA m hm)
  rw [pow_mul q (C.d i), ← show qPow C q i = q ^ C.d i from rfl, mul_assoc, ← pow_add]
  congr 2
  omega

end QuantumGroup.QuantumAffine
