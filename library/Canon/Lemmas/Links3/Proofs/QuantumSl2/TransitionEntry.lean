/-
The entries of a crossing as functions of all integers, and the crossing matrices of quantum `sl₂`.
-/
import Canon.Lemmas.Links3.Proofs.QuantumSl2.CrossingMatrix

/-!
# The entries of a crossing as functions of all integers

The proof that the coloured Jones function is `q`-holonomic continues the entries of a crossing by
zero to all integers.  Where the integers are highest weights and labels of basis vectors these are
the entries of the official crossing matrix in another basis, with labels that are counted from the
lowest weight.

The entries of the proof are divided by quantum factorials.  The agreement holds as long as these do
not vanish, in particular if `A` is not a root of unity, and not beyond.

## Main results

* `Published3.Links.SlTwoCrossing.transitionEntry_eq`
* `Published3.Links.SlTwoCrossing.irreducibleEntry_eq`
* `Published3.Links.SlTwoCrossing.exists_of_irreducibleEntry_ne_zero`
* `Published3.Links.SlTwoCrossing.transitionEntry_eq_zero`
-/

open Canon.QHolonomicity (irreducibleEntry transitionEntry quantumUnit)
open QuantumGroup (qFactorial)

namespace Published3.Links.SlTwoCrossing

variable {K : Type*} [Field K] {A : Kˣ}

/-- The factorials do not vanish if `A` is not a root of unity. -/
theorem qFactorial_ne_zero (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) (j : ℕ) :
    qFactorial (A ^ 2) j ≠ 0 := by
  rw [← QuantumGroup.otherQFactorial_eq]
  exact Canon.QHolonomicity.qFactorial_quantumUnit_ne_zero hA j

/-- **The entry of a crossing** that moves the labels from `(a, b)` to `(a - k, b + k)`, on the
modules of highest weights `N` and `M`, is the one of the official crossing matrix, up to the
factorials by which the change of basis acts. -/
theorem irreducibleEntry_eq (pos : Bool) {N M k : ℕ}
    (hF : ∀ j ≤ max N M, qFactorial (A ^ 2) j ≠ 0)
    {a a' : Fin (N + 1)} {b b' : Fin (M + 1)} (ha : (a : ℕ) = a' + k) (hb : (b' : ℕ) = b + k) :
    irreducibleEntry A pos N M (a : ℕ) (b : ℕ) k =
      SlTwoCrossing.matrix A (if pos then 1 else -1) N M (a.rev, b.rev) (a'.rev, b'.rev) *
        (qFactorial (A ^ 2) a'.rev * qFactorial (A ^ 2) b'.rev /
          (qFactorial (A ^ 2) a.rev * qFactorial (A ^ 2) b.rev)) := by
  have hN : ∀ j ≤ N, Canon.qFactorial (A ^ 2) j ≠ 0 := fun j hj => by
    rw [QuantumGroup.otherQFactorial_eq]
    exact hF j (hj.trans (le_max_left _ _))
  have hM : ∀ j ≤ M, Canon.qFactorial (A ^ 2) j ≠ 0 := fun j hj => by
    rw [QuantumGroup.otherQFactorial_eq]
    exact hF j (hj.trans (le_max_right _ _))
  have haN : (a : ℕ) ≤ N := Nat.le_of_lt_succ a.2
  have hbM : (b' : ℕ) ≤ M := Nat.le_of_lt_succ b'.2
  -- the labels counted from the other end
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le haN
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hbM
  have e1 : (a.rev : ℕ) = u := by rw [Fin.val_rev]; omega
  have e2 : (a'.rev : ℕ) = u + k := by rw [Fin.val_rev]; omega
  have e3 : (b'.rev : ℕ) = l := by rw [Fin.val_rev]; omega
  have e4 : (b.rev : ℕ) = l + k := by rw [Fin.val_rev]; omega
  rw [Canon.QHolonomicity.irreducibleEntry_natCast A (by omega) haN (by omega), ← crossingEntry_eq,
    Canon.RankOneBridge.crossingEntry, if_pos (by omega), Canon.RankOneBridge.crossingCoeff_eq]
  simp only [e1, e2, e3, e4, ← QuantumGroup.otherQFactorial_eq, quantumUnit]
  have hexp : Canon.QHolonomicity.entryExponent pos N M (a : ℕ) (b : ℕ) k =
      Canon.RankOneBridge.cartanExponent pos N M u (l + k) (u + k) l +
        (if pos then 1 else -1) * ((k : ℤ) * (k - 1)) := by
    have hN' : (N : ℤ) = a' + k + u := by exact_mod_cast ha ▸ hu
    have hM' : (M : ℤ) = b + k + l := by exact_mod_cast hb ▸ hl
    rw [ha, Canon.QHolonomicity.entryExponent, Canon.RankOneBridge.cartanExponent, hN', hM']
    cases pos <;> simp <;> ring
  have h1 := Canon.qBinom_mul_qFactorial (A ^ 2) k a'
  have h2 := Canon.qBinom_mul_qFactorial (A ^ 2) k l
  rw [hexp, Nat.add_sub_cancel_left, show N - u = k + a' by omega, show (a : ℕ) = k + a' by omega,
    Nat.add_sub_cancel_left, show N - (k + a') = u by omega, add_comm l k, ← h1, ← h2, zpow_add,
    Units.val_mul]
  have := hN k (by omega)
  have := hN a' (by omega)
  have := hN u (by omega)
  have := hM l (by omega)
  have h3 := hM (k + l) (by omega)
  have := left_ne_zero_of_mul (left_ne_zero_of_mul (h2.trans_ne h3))
  field_simp

/-- Elsewhere the entries of the proof vanish: an entry that does not vanish belongs to labels of
basis vectors. -/
theorem exists_of_irreducibleEntry_ne_zero {pos : Bool} {N M a b k : ℤ}
    (h : irreducibleEntry A pos N M a b k ≠ 0) :
    ∃ (n m l : ℕ) (i i' : Fin (n + 1)) (j j' : Fin (m + 1)), N = n ∧ M = m ∧ k = l ∧
      a = (i : ℕ) ∧ b = (j : ℕ) ∧ (i : ℕ) = i' + l ∧ (j' : ℕ) = j + l := by
  obtain ⟨hk, hka, haN, hb, hbM⟩ := Canon.QHolonomicity.range_of_irreducibleEntry_ne_zero A h
  exact ⟨N.toNat, M.toNat, k.toNat, ⟨a.toNat, by omega⟩, ⟨(a - k).toNat, by omega⟩,
    ⟨b.toNat, by omega⟩, ⟨(b + k).toNat, by omega⟩, by omega, by omega, by omega, by simp; omega,
    by simp; omega, by simp; omega, by simp; omega⟩

/-- **The entry of a crossing** from the labels `(a, b)` to `(a', b')`, on the modules of highest
weights `N` and `M`, is the one of the official crossing matrix, up to the factorials by which the
change of basis acts. -/
theorem transitionEntry_eq (pos : Bool) {N M : ℕ} (hF : ∀ j ≤ max N M, qFactorial (A ^ 2) j ≠ 0)
    (a a' : Fin (N + 1)) (b b' : Fin (M + 1)) :
    transitionEntry A pos N M (a : ℕ) (b : ℕ) (a' : ℕ) (b' : ℕ) =
      SlTwoCrossing.matrix A (if pos then 1 else -1) N M (a.rev, b.rev) (a'.rev, b'.rev) *
        (qFactorial (A ^ 2) a'.rev * qFactorial (A ^ 2) b'.rev /
          (qFactorial (A ^ 2) a.rev * qFactorial (A ^ 2) b.rev)) := by
  by_cases h : ∃ k : ℕ, (a : ℕ) = a' + k ∧ (b' : ℕ) = b + k
  · obtain ⟨k, ha, hb⟩ := h
    rw [← irreducibleEntry_eq pos hF ha hb, transitionEntry, if_pos (by omega), ha]
    simp
  · rw [SlTwoCrossing.matrix, if_neg, zero_mul, transitionEntry]
    · split_ifs with h'
      · by_contra hne
        have := Canon.QHolonomicity.range_of_irreducibleEntry_ne_zero A hne
        exact h ⟨(a : ℕ) - a', by omega, by omega⟩
      · rfl
    · simp only [Fin.val_rev, Fin.le_def]
      exact fun h' => h ⟨(a : ℕ) - a', by omega, by omega⟩

/-- **At a root of unity** the entries differ.  If a factorial up to `[N]!` vanishes, the entry of
the proof is zero at two lowest weight vectors, where the official entry is a power of `A`. -/
theorem transitionEntry_eq_zero (pos : Bool) {N : ℕ} (M : ℕ) (h : qFactorial (A ^ 2) N = 0) :
    transitionEntry A pos N M 0 0 0 0 = 0 ∧
      SlTwoCrossing.matrix A (if pos then 1 else -1) N M (Fin.last N, Fin.last M)
        (Fin.last N, Fin.last M) ≠ 0 := by
  constructor
  · have h0 := Canon.QHolonomicity.irreducibleEntry_natCast A (pos := pos) (le_refl 0)
      (Nat.zero_le N) (Nat.zero_le M)
    have h1 : Canon.qFactorial (quantumUnit A) N = 0 :=
      (QuantumGroup.otherQFactorial_eq _ _).trans h
    simpa [transitionEntry, h1] using h0
  · simp [SlTwoCrossing.matrix, SlTwoCrossing.coeff, zpow_ne_zero]

end Published3.Links.SlTwoCrossing
