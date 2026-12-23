import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.CartanType.Pair
import Canon.Published3.Nichols.FiniteCartanType

/-!
# Pairs of indices of finite Cartan type

`GarsideBaxter.FiniteGeneration.Pointed.IsCartanPair` is a condition on two indices of the matrix of
a braiding of diagonal type.  When the two diagonal entries differ from `1`, it says that the part
of the braiding at these indices is of finite Cartan type in the official sense.
-/

open Matrix GarsideBaxter.FiniteGeneration.Pointed

namespace Published3.Links.CartanPair

/-- The Cartan matrices of finite type and of rank two. -/
theorem isFiniteTypeCartan_iff {A : Matrix (Fin 2) (Fin 2) ℤ} : A.IsFiniteTypeCartan ↔
    ∃ a b : ℕ, A = !![2, -(a : ℤ); -(b : ℤ), 2] ∧ (a = 0 ↔ b = 0) ∧ a * b ≤ 3 := by
  have hdet (a b : ℤ) : ((!![2, -a; -b, 2] : Matrix (Fin 2) (Fin 2) ℤ).submatrix
      (fun i : (Finset.univ : Finset (Fin 2)) => (i : Fin 2))
        fun i : (Finset.univ : Finset (Fin 2)) => (i : Fin 2)).det = 4 - a * b := by
    refine (det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Finset.mem_univ) _).trans ?_
    simp [det_fin_two]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 (h.1.nonpos 0 1 (by decide)))
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 (h.1.nonpos 1 0 (by decide)))
    have hA : A = !![2, -(a : ℤ); -(b : ℤ), 2] := by
      ext i j
      fin_cases i <;> fin_cases j
      exacts [h.1.diag 0, by simp [← ha], by simp [← hb], h.1.diag 1]
    have h1 := h.1.eq_zero_iff 0 1
    have h2 := h.2 Finset.univ
    rw [hA] at h1 h2
    rw [hdet] at h2
    simp at h1
    exact ⟨a, b, hA, h1, by zify; omega⟩
  · rintro ⟨a, b, rfl, h1, h2⟩
    refine ⟨⟨fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩, fun s => ?_⟩
    · fin_cases i <;> rfl
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · fin_cases i <;> fin_cases j <;> simp [h1]
    · obtain rfl | rfl | rfl | rfl : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by
        decide +revert
      · simp
      · simp [det_unique]
      · simp [det_unique]
      · rw [hdet]
        zify at h2
        omega

variable {I k : Type*} [Field k] {q : I → I → kˣ} {i j : I}

/-- **Cartan pairs.**  Two indices with diagonal entries other than `1` are a Cartan pair exactly
when the braiding at these indices is of finite Cartan type, for some Cartan matrix. -/
theorem isCartanPair_iff (hi : q i i ≠ 1) (hj : q j j ≠ 1) :
    IsCartanPair (fun x y => (q x y : k)) i j ↔
      ∃ A, Nichols.IsFiniteCartanType (fun x y : Fin 2 => q (![i, j] x) (![i, j] y)) A := by
  constructor
  · rintro ⟨a, b, hab, -, -, -, h1, h2⟩
    have h1' : q i j * q j i = q i i ^ (-(a : ℤ)) := Units.ext (by simpa using h1)
    have h2' : q i j * q j i = q j j ^ (-(b : ℤ)) := Units.ext (by simpa using h2)
    have hz : orderOf (q i i) ∣ a ↔ orderOf (q j j) ∣ b := by
      rw [orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one, ← inv_eq_one,
        ← inv_eq_one (a := q j j ^ b), ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg,
        ← h1', ← h2']
    refine ⟨!![2, -(a % orderOf (q i i) : ℕ); -(b % orderOf (q j j) : ℕ), 2],
      isFiniteTypeCartan_iff.2 ⟨_, _, rfl, ?_,
        (Nat.mul_le_mul (Nat.mod_le _ _) (Nat.mod_le _ _)).trans hab⟩,
      Fin.forall_fin_two.2 ⟨hi, hj⟩, ?_, ?_⟩
    · rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero, hz]
    · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨(zpow_two _).symm, ?_⟩,
        Fin.forall_fin_two.2 ⟨?_, (zpow_two _).symm⟩⟩
      · show q i j * q j i = q i i ^ (-((a % orderOf (q i i) : ℕ) : ℤ))
        rw [zpow_neg, zpow_natCast, pow_mod_orderOf, h1', zpow_neg, zpow_natCast]
      · show q j i * q i j = q j j ^ (-((b % orderOf (q j j) : ℕ) : ℤ))
        rw [zpow_neg, zpow_natCast, pow_mod_orderOf, mul_comm, h2', zpow_neg, zpow_natCast]
    · have hlt (x : kˣ) (c : ℕ) (hx : IsOfFinOrder x) :
          -(-((c % orderOf x : ℕ) : ℤ)) < orderOf x := by
        rw [neg_neg]
        exact_mod_cast Nat.mod_lt c (orderOf_pos_iff.2 hx)
      exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => hlt _ a⟩,
        Fin.forall_fin_two.2 ⟨fun _ => hlt _ b, fun h => absurd rfl h⟩⟩
  · rintro ⟨A, hA⟩
    obtain ⟨a, b, rfl, hz, hab⟩ := isFiniteTypeCartan_iff.1 hA.isFiniteType
    have h1 : q i j * q j i = q i i ^ (-(a : ℤ)) := hA.cartan 0 1
    have h2 : q j i * q i j = q j j ^ (-(b : ℤ)) := hA.cartan 1 0
    refine ⟨a, b, hab, ?_, ?_, hz, by simpa using congrArg Units.val h1,
      by simpa [mul_comm] using congrArg Units.val h2⟩ <;>
    · rcases Nat.eq_zero_or_pos a with ha | ha
      · omega
      · have hb : 0 < b := Nat.pos_of_ne_zero fun h => ha.ne' (hz.2 h)
        nlinarith

end Published3.Links.CartanPair
