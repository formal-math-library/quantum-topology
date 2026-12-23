import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.KeyLemma

/-!
# The T-system of string characters

Both sides of the T-system are killed by all screening operators, and up to right-negative
monomials both are the sum of the chain of the first string times the second string. Hence they
are equal.

## Main statements

* `QuantumGroup.QuantumAffine.IsStringCharacter.tSystem`.
-/

open AddMonoidAlgebra

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {i : I}

/-- The monomials of a string character are the string plus the cone. -/
theorem IsStringCharacter.exists_cone {n : ℕ} {b : ℂˣ} {χ : QCharacterRing I}
    (hχ : IsStringCharacter C q i n b χ) {x : I × ℂˣ →₀ ℤ} (hx : χ.coeff x ≠ 0) :
    ∃ y ∈ lowerCone C q, x = stringExponent (qPow C q i) i n b + y := by
  rcases coeff_sub_single_mem hχ.below hx with rfl | ⟨A, hA, y, hy, rfl⟩
  · exact ⟨0, zero_mem _, (add_zero _).symm⟩
  · exact ⟨-A + y, add_mem (neg_mem_lowerCone_of_mem_lastRoot hA) hy, by abel⟩

omit [Fintype I] [DecidableEq I] in
/-- The two sums of strings on the right and on the left of the T-system agree. -/
theorem stringExponent_exchange (r a : ℂˣ) (p : ℕ) :
    stringExponent r i (p + 2) a + stringExponent r i p (a * r ^ 2) =
      stringExponent r i (p + 1) a + stringExponent r i (p + 1) (a * r ^ 2) := by
  rw [stringExponent_succ r i (p + 1) a, stringExponent_succ r i p (a * r ^ 2), mul_assoc a (r ^ 2),
    ← pow_add, show 2 + 2 * p = 2 * (p + 1) by ring]
  abel

/-- The chain of the shorter string times the longer one is the chain of the first string times
the second. -/
theorem chainExponent_exchange (p : ℕ) (a : ℂˣ) (m : ℕ) :
    chainExponent C q i p (a * qPow C q i ^ 2) m + stringExponent (qPow C q i) i (p + 2) a =
      chainExponent C q i (p + 1) a (m + 1) +
        stringExponent (qPow C q i) i (p + 1) (a * qPow C q i ^ 2) := by
  have hroot : ∀ t, rootString C q i (a * qPow C q i ^ 2) t =
      rootString C q i a (t + 1) - aExponent C q i (a * qPow C q i) := fun t => by
    rw [rootString, rootString, Finset.sum_range_succ', Nat.mul_zero, pow_zero, mul_one,
      add_sub_cancel_right]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_assoc a (qPow C q i ^ 2), ← pow_add, mul_add, add_comm 2]
  have h := stringExponent_exchange (i := i) (qPow C q i) a p
  rw [chainExponent, chainExponent, hroot, hroot, ← sub_eq_zero]
  refine Eq.trans ?_ (sub_eq_zero.mpr h)
  abel

/-- The lowest monomial of the chain times the second string is the product of the strings of the
T-system factors. -/
theorem chainExponent_zero_add (hC : C.IsFiniteType) (k : ℕ) (a : ℂˣ) {L : List I}
    (hnd : L.Nodup) (hL : ∀ j, j ∈ L ↔ j ≠ i ∧ C.cartan j i ≠ 0) :
    chainExponent C q i k a 0 + stringExponent (qPow C q i) i k (a * qPow C q i ^ 2) =
      (L.map fun j => ((tSystemParameters C q i j k a).map fun p =>
        stringExponent (qPow C q j) j p.1 p.2).sum).sum := by
  have hzero : ∀ j l x, l ≠ j → ((tSystemParameters C q i j k a).map fun p =>
      stringExponent (qPow C q j) j p.1 p.2).sum (l, x) = (0 : ℤ) := fun j l x hlj => by
    induction tSystemParameters C q i j k a with
    | nil => rfl
    | cons p ps ih =>
      rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih,
        stringExponent_apply_of_ne _ _ _ (show ((l, x) : I × ℂˣ).1 ≠ j from hlj), add_zero]
  rw [← List.sum_toFinset _ hnd]
  refine Finsupp.ext fun ⟨l, x⟩ => ?_
  rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
  rcases eq_or_ne l i with rfl | hl
  · rw [chainExponent_apply_self, stringExponent_zero, stringExponent_zero, Finsupp.zero_apply,
      zero_add, zero_sub, neg_add_cancel, Finset.sum_eq_zero fun j hj =>
        hzero j l x (Ne.symm ((hL j).mp (List.mem_toFinset.mp hj)).1)]
  rw [stringExponent_apply_of_ne _ _ _ (show ((l, x) : I × ℂˣ).1 ≠ i from hl), add_zero,
    chainExponent_apply_of_ne hC hl a (Nat.zero_le k), Nat.sub_zero, mul_zero, pow_zero, mul_one]
  refine (Finset.sum_eq_single l (fun j _ hj => hzero j l x hj.symm) fun hlL => ?_).symm
  have h0 : C.cartan l i = 0 := by
    by_contra h
    exact hlL (List.mem_toFinset.mpr ((hL l).mpr ⟨hl, h⟩))
  simp [tSystemParameters, h0]

/-- **The T-system of string characters.** -/
theorem IsStringCharacter.tSystem (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {W : I → ℕ → ℂˣ → QCharacterRing I} (hW : ∀ j n b, IsStringCharacter C q j n b (W j n b))
    (p : ℕ) (a : ℂˣ) {L : List I} (hnd : L.Nodup)
    (hL : ∀ j, j ∈ L ↔ j ≠ i ∧ C.cartan j i ≠ 0) :
    W i (p + 1) a * W i (p + 1) (a * qPow C q i ^ 2) =
      W i (p + 2) a * W i p (a * qPow C q i ^ 2) +
        (L.flatMap fun j =>
          (tSystemParameters C q i j (p + 1) a).map fun x => W j x.1 x.2).prod := by
  classical
  set r := qPow C q i with hr
  set B := a * r ^ (2 * (p + 1)) with hB
  set M1 := stringExponent r i (p + 1) a with hM1
  set M2 := stringExponent r i (p + 1) (a * r ^ 2) with hM2
  set M3 := stringExponent r i (p + 2) a with hM3
  set M4 := stringExponent r i p (a * r ^ 2) with hM4
  set Z := supported ℤ ℤ {x : I × ℂˣ →₀ ℤ | IsStrictlyRightNegative q x} with hZ
  have hM34 : M3 + M4 = M1 + M2 := stringExponent_exchange r a p
  have hone : ∀ {m : I × ℂˣ →₀ ℤ}, (single m 1 : QCharacterRing I) ∈ supported ℤ ℤ {m} :=
    fun hx => Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
  have hleft : M1 + M2 ∈ leftExponents q B := by
    refine add_mem (stringExponent_mem_leftExponents _ _ fun t ht =>
        ⟨C.d i * (2 * (p + 1 - t)), ?_⟩)
      (stringExponent_mem_leftExponents _ _ fun t ht => ⟨C.d i * (2 * (p - t)), ?_⟩) <;>
    · rw [pow_mul q (C.d i), ← show qPow C q i = q ^ C.d i from rfl, hB, hr]
      simp only [mul_assoc, ← pow_add]
      congr 2
      omega
  have htop : ∀ y ∈ lowerCone C q, IsStrictlyRightNegative q
      (M1 + M2 - aExponent C q i (a * r ^ 2 * r ^ (2 * (p + 1)) * r⁻¹) + y) := fun y hy =>
    isStrictlyRightNegative_sub_add hC hq hleft hy
      ⟨C.d i * 2, by have := C.d_pos i; omega, by
        rw [inv_mul_cancel_right, pow_mul q (C.d i), ← show qPow C q i = q ^ C.d i from rfl, hB,
          mul_right_comm]⟩
  have h12 : W i (p + 1) a * W i (p + 1) (a * r ^ 2) -
      ∑ m ∈ Finset.range (p + 2), single (chainExponent C q i (p + 1) a m + M2) 1 ∈ Z := by
    rw [show (∑ m ∈ Finset.range (p + 2), single (chainExponent C q i (p + 1) a m + M2) 1) =
        chainSum C q i (p + 1) a * single M2 1 by
      simp only [chainSum, Finset.sum_mul, single_mul_single, one_mul],
      show W i (p + 1) a * W i (p + 1) (a * r ^ 2) - chainSum C q i (p + 1) a * single M2 1 =
        W i (p + 1) a * (W i (p + 1) (a * r ^ 2) - single M2 1) +
          (W i (p + 1) a - chainSum C q i (p + 1) a) * single M2 1 by ring]
    refine add_mem (mul_mem_supported (fun x hx => Finsupp.mem_support_iff.mp hx)
      (hW i _ _).below ?_) (mul_mem_supported
        ((hW i _ _).sub_chainSum_mem hC hq (zero_mem _)) hone ?_)
    · rintro x hx _ ⟨_, ⟨-, rfl⟩, y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (hW i (p + 1) a).exists_cone hx
      show IsStrictlyRightNegative q _
      rw [show ∀ A : I × ℂˣ →₀ ℤ, M1 + z + (M2 - A + y) = M1 + M2 - A + (z + y) from
        fun A => by abel]
      exact htop _ (add_mem hz hy)
    · rintro x hx _ rfl
      simpa only [negativeWith, add_zero] using! hx
  have h34 : W i (p + 2) a * W i p (a * r ^ 2) -
      ∑ m ∈ Finset.range (p + 1), single (chainExponent C q i (p + 1) a (m + 1) + M2) 1 ∈ Z := by
    rw [show (∑ m ∈ Finset.range (p + 1), single (chainExponent C q i (p + 1) a (m + 1) + M2) 1) =
        single M3 1 * chainSum C q i p (a * r ^ 2) by
      simp only [chainSum, Finset.mul_sum, single_mul_single, one_mul, hM2, hM3, hr,
        ← chainExponent_exchange, add_comm],
      show W i (p + 2) a * W i p (a * r ^ 2) - single M3 1 * chainSum C q i p (a * r ^ 2) =
        (W i (p + 2) a - single M3 1) * W i p (a * r ^ 2) +
          single M3 1 * (W i p (a * r ^ 2) - chainSum C q i p (a * r ^ 2)) by ring]
    refine add_mem (mul_mem_supported (hW i _ _).below
      (fun x hx => Finsupp.mem_support_iff.mp hx) ?_) (mul_mem_supported hone
        ((hW i _ _).sub_chainSum_mem hC hq
          (E := Finsupp.single (i, a) 1 + Finsupp.single (i, a * r ^ 2) 1) ?_) ?_)
    · rintro _ ⟨_, ⟨-, rfl⟩, y, hy, rfl⟩ x hx
      obtain ⟨z, hz, rfl⟩ := (hW i p (a * r ^ 2)).exists_cone hx
      show IsStrictlyRightNegative q _
      rw [show ∀ A : I × ℂˣ →₀ ℤ, M3 - A + y + (M4 + z) = M3 + M4 - A + (y + z) from
        fun A => by abel, hM34, show a * r ^ (2 * (p + 2)) * r⁻¹ =
          a * r ^ 2 * r ^ (2 * (p + 1)) * r⁻¹ by rw [mul_assoc a (r ^ 2), ← pow_add]; ring_nf]
      exact htop _ (add_mem hy hz)
    · refine add_mem (single_mem_leftExponents 1 ⟨C.d i * (2 * (p + 1)), ?_⟩)
        (single_mem_leftExponents 1 ⟨C.d i * (2 * p), ?_⟩) <;>
      rw [pow_mul q (C.d i), ← show qPow C q i = q ^ C.d i from rfl, hr]
      simp only [mul_assoc, ← pow_add]
      congr 2
      omega
    · rintro _ rfl y hy
      show IsStrictlyRightNegative q _
      rw [hM3, stringExponent_succ', stringExponent_succ', add_comm]
      simpa only [negativeWith, ← hr, add_comm, add_left_comm, add_assoc] using! hy
  have hS : (L.flatMap fun j => (tSystemParameters C q i j (p + 1) a).map fun x =>
      W j x.1 x.2).prod -
      single (chainExponent C q i (p + 1) a 0 + M2) 1 ∈ Z := by
    set l := L.flatMap fun j => (tSystemParameters C q i j (p + 1) a).map (Prod.mk j) with hl
    have hsum : (l.map fun x => stringExponent (qPow C q x.1) x.1 x.2.1 x.2.2).sum =
        chainExponent C q i (p + 1) a 0 + M2 := by
      rw [chainExponent_zero_add hC (p + 1) a hnd hL, hl]
      clear hnd hL hl
      induction L with
      | nil => rfl
      | cons j L ih => simp [ih, List.map_map, Function.comp_def]
    rw [show (L.flatMap fun j => (tSystemParameters C q i j (p + 1) a).map fun x => W j x.1 x.2) =
      l.map fun x => W x.1 x.2.1 x.2.2 by simp [hl, List.map_flatMap, List.map_map,
        Function.comp_def], ← hsum]
    refine supported_mono ?_ (list_prod_sub_single_mem l (fun x => W x.1 x.2.1 x.2.2)
      (fun x => stringExponent (qPow C q x.1) x.1 x.2.1 x.2.2)
      (fun x => lastRoot C q x.1 x.2.1 x.2.2) (fun x y hy => neg_mem_lowerCone_of_mem_lastRoot hy)
      fun x _ => (hW x.1 x.2.1 x.2.2).below)
    rintro _ ⟨_, ⟨x, hx, hne, rfl⟩, y, hy, rfl⟩
    obtain ⟨j, hj, hmem⟩ := List.mem_flatMap.mp hx
    obtain ⟨x, hxmem, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨e, he, hxe⟩ := tSystemParameters_top q hC ((hL j).mp hj).1 (p + 1) a hxmem hne
    rw [hsum]
    exact isStrictlyRightNegative_sub_add hC hq
      (add_mem (chainExponent_mem_leftExponents hC a (Nat.zero_le _))
        (stringExponent_mem_leftExponents _ _ fun t ht => ⟨C.d i * (2 * (p - t)), by
          rw [pow_mul q (C.d i), ← show qPow C q i = q ^ C.d i from rfl, hr]
          simp only [mul_assoc, ← pow_add]
          congr 2
          omega⟩)) hy ⟨e, he, by rw [inv_mul_cancel_right, hxe]⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_exists_neg hC hq (fun j => ?_) fun x hx => ?_
  · rw [map_sub, map_add, screeningOperator_mul_eq_zero ((hW i _ _).screening j)
      ((hW i _ _).screening j), screeningOperator_mul_eq_zero ((hW i _ _).screening j)
      ((hW i _ _).screening j), screeningOperator_list_prod fun P hP => ?_, add_zero, sub_zero]
    obtain ⟨l, -, hl⟩ := List.mem_flatMap.mp hP
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hl
    exact (hW l y.1 y.2).screening j
  · refine IsStrictlyRightNegative.exists_neg (q := q) ?_
    have h := sub_mem h12 (add_mem h34 hS)
    rw [Finset.sum_range_succ' _ (p + 1), sub_add_sub_comm, sub_sub_sub_cancel_right] at h
    exact h (Finsupp.mem_support_iff.mpr hx)

end QuantumGroup.QuantumAffine
