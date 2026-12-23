import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Chain
import Canon.QuantumGroup.QuantumAffineTSystem

/-!
# The strings of the T-system factors

For `j ≠ i` the strings of `tSystemParameters C q i j k a` tile the points
`a r^{2u+1} q_j^{2l+1-s}`, `u < k`, `l < s = -C_{ji}`, of the inverses of the factors `A` of a
chain,
and each nonempty one ends less than `q_j²` left of a point beyond `a r^{2k}`.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] {C : CartanDatum I} (q : ℂˣ)

/-- Splitting an initial segment by parity. -/
theorem sum_range_two_split {G : Type*} [AddCommGroup G] (f : ℕ → G) (k : ℕ) :
    ∑ t ∈ Finset.range ((k + 1) / 2), f (2 * t) + ∑ t ∈ Finset.range (k / 2), f (2 * t + 1) =
      ∑ u ∈ Finset.range k, f u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ _ k, ← ih]
    obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [show (2 * p + 1 + 1) / 2 = p + 1 by omega, show (2 * p + 1) / 2 = p by omega,
        show 2 * p / 2 = p by omega, Finset.sum_range_succ]
      abel
    · rw [show (2 * p + 1 + 1 + 1) / 2 = p + 1 by omega, show (2 * p + 1 + 1) / 2 = p + 1 by omega,
        show (2 * p + 1) / 2 = p by omega, Finset.sum_range_succ (fun t => f (2 * t + 1))]
      abel

/-- Splitting an initial segment by residues modulo three. -/
theorem sum_range_three_split {G : Type*} [AddCommGroup G] (f : ℕ → G) (k : ℕ) :
    ∑ t ∈ Finset.range ((k + 2) / 3), f (3 * t) +
      (∑ t ∈ Finset.range ((k + 1) / 3), f (3 * t + 1) +
        ∑ t ∈ Finset.range (k / 3), f (3 * t + 2)) = ∑ u ∈ Finset.range k, f u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ _ k, ← ih]
    obtain ⟨p, rfl | rfl | rfl⟩ : ∃ p, k = 3 * p ∨ k = 3 * p + 1 ∨ k = 3 * p + 2 :=
      ⟨k / 3, by omega⟩
    · rw [show (3 * p + 1 + 2) / 3 = p + 1 by omega, show (3 * p + 1 + 1) / 3 = p by omega,
        show (3 * p + 1) / 3 = p by omega, show 3 * p / 3 = p by omega, Finset.sum_range_succ]
      abel
    · rw [show (3 * p + 1 + 1 + 2) / 3 = p + 1 by omega,
        show (3 * p + 1 + 1 + 1) / 3 = p + 1 by omega, show (3 * p + 1 + 1) / 3 = p by omega,
        show (3 * p + 1) / 3 = p by omega,
        Finset.sum_range_succ (fun t => f (3 * t + 1))]
      abel
    · rw [show (3 * p + 2 + 1 + 2) / 3 = p + 1 by omega,
        show (3 * p + 2 + 1 + 1) / 3 = p + 1 by omega, show (3 * p + 2 + 1) / 3 = p + 1 by omega,
        show (3 * p + 2) / 3 = p by omega,
        Finset.sum_range_succ (fun t => f (3 * t + 2))]
      abel

/-- In finite type the symmetrisers at an edge are in the ratio of the two entries, one of which
is `-1`. -/
theorem edge_cases (hC : C.IsFiniteType) {i j : I} (hji : j ≠ i) :
    (C.cartan j i = 0) ∨
      (C.cartan j i = -1 ∧ (C.d j = C.d i ∨ C.d j = 2 * C.d i ∨ C.d j = 3 * C.d i)) ∨
      (C.cartan j i ≠ -1 ∧ C.d i = (-C.cartan j i).toNat * C.d j) := by
  have h4 := hC.cartan_mul_cartan_lt_four hji
  have hsym := C.symm j i
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hd' : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
  have h1 := C.cartan_nonpos j i hji
  have h2 := C.cartan_nonpos i j (Ne.symm hji)
  rcases eq_or_lt_of_le h1 with h | h
  · exact Or.inl h
  have h3 : C.cartan i j < 0 := by nlinarith
  right
  rcases eq_or_lt_of_le (show C.cartan j i ≤ -1 by omega) with h' | h'
  · left
    refine ⟨h', ?_⟩
    have h5 : -3 ≤ C.cartan i j := by nlinarith
    rw [h'] at hsym
    interval_cases hc : C.cartan i j <;> omega
  · right
    refine ⟨by omega, ?_⟩
    have h6 : C.cartan i j = -1 := by nlinarith
    rw [h6] at hsym
    have : ((-C.cartan j i).toNat : ℤ) = -C.cartan j i := Int.toNat_of_nonneg (by omega)
    exact_mod_cast (show (C.d i : ℤ) = ((-C.cartan j i).toNat : ℤ) * C.d j by rw [this]; nlinarith)

/-- The strings of the factors tile the points of the chain at the neighbour. -/
theorem sum_tSystemParameters (hC : C.IsFiniteType) {i j : I} (hji : j ≠ i) (k : ℕ) (a : ℂˣ) :
    ((tSystemParameters C q i j k a).map fun p =>
        stringExponent (qPow C q j) j p.1 p.2).sum =
      ∑ u ∈ Finset.range k, ∑ l ∈ Finset.range (-C.cartan j i).toNat,
        Finsupp.single (j, a * qPow C q i ^ (2 * u) * qPow C q i *
          qPow C q j ^ (2 * (l : ℤ) + 1 - (-C.cartan j i).toNat)) 1 := by
  rcases edge_cases hC hji with h | ⟨h, hd⟩ | ⟨h, hd⟩
  · simp [tSystemParameters, h]
  · rw [h, show (-(-1 : ℤ)).toNat = 1 from rfl]
    simp only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, sub_self,
      zpow_zero, mul_one]
    rw [tSystemParameters, if_pos h]
    set f : ℕ → (I × ℂˣ →₀ ℤ) := fun u =>
      Finsupp.single (j, a * qPow C q i ^ (2 * u) * qPow C q i) 1 with hf
    have hstr : ∀ τ e n, qPow C q j = qPow C q i ^ τ →
        stringExponent (qPow C q j) j n (a * qPow C q i ^ (2 * e + 1)) =
          ∑ t ∈ Finset.range n, f (τ * t + e) := fun τ e n hτ => by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hτ, hf, ← pow_mul]
      dsimp only
      rw [mul_assoc, mul_assoc, ← pow_add, ← pow_succ]
      ring_nf
    have hq1 : ∀ τ, C.d j = τ * C.d i → qPow C q j = qPow C q i ^ τ := fun τ hτ => by
      rw [qPow, qPow, hτ, ← pow_mul, mul_comm]
    have hdi := C.d_pos i
    rcases hd with hd | hd | hd
    · rw [if_neg (by omega), if_neg (by omega)]
      simpa [pow_one] using hstr 1 0 k (hq1 1 (by omega))
    · rw [if_neg (by omega), if_pos hd, ← sum_range_two_split f k]
      simpa [pow_one] using congrArg₂ (· + ·) (hstr 2 0 ((k + 1) / 2) (hq1 2 hd))
        (hstr 2 1 (k / 2) (hq1 2 hd))
    · rw [if_pos hd, ← sum_range_three_split f k]
      simpa [pow_one] using congrArg₂ (· + ·) (hstr 3 0 ((k + 2) / 3) (hq1 3 hd))
        (congrArg₂ (· + ·) (hstr 3 1 ((k + 1) / 3) (hq1 3 hd)) (hstr 3 2 (k / 3) (hq1 3 hd)))
  · rw [tSystemParameters, if_neg h]
    set s := (-C.cartan j i).toNat
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show qPow C q i = qPow C q j ^ s by rw [qPow, qPow, hd, ← pow_mul, mul_comm]]
    set w := qPow C q j
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, stringExponent, stringExponent, Nat.mul_succ,
        Finset.sum_range_add]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun l _ => ?_)
      congr 2
      rw [← pow_mul, mul_assoc, mul_assoc, mul_assoc, ← pow_succ', ← zpow_natCast, ← zpow_natCast,
        ← zpow_natCast, ← zpow_add, ← zpow_add]
      congr 2
      push_cast
      ring

/-- A nonempty factor ends less than `q_j²` left of a point strictly beyond `a r^{2k}`. -/
theorem tSystemParameters_top (hC : C.IsFiniteType) {i j : I} (hji : j ≠ i) (k : ℕ) (a : ℂˣ)
    {p : ℕ × ℂˣ} (hp : p ∈ tSystemParameters C q i j k a) (hne : p.1 ≠ 0) :
    ∃ e : ℕ, 0 < e ∧
      p.2 * qPow C q j ^ (2 * p.1) = a * qPow C q i ^ (2 * k) * q ^ e := by
  have key : ∀ x : ℕ, 2 * (k * C.d i) < x →
      ∃ e : ℕ, 0 < e ∧ a * q ^ x = a * qPow C q i ^ (2 * k) * q ^ e := fun x hx =>
    ⟨x - 2 * (k * C.d i), by omega, by
      rw [qPow, mul_assoc, ← pow_mul, ← pow_add]
      congr 2
      rw [show C.d i * (2 * k) = 2 * (k * C.d i) by ring]
      omega⟩
  have hx : ∀ c n, a * qPow C q i ^ c * qPow C q j ^ (2 * n) =
      a * q ^ (C.d i * c + C.d j * (2 * n)) := fun c n => by
    rw [qPow, qPow, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
  have hdi := C.d_pos i
  rcases edge_cases hC hji with h | ⟨h, hd⟩ | ⟨h, hd⟩
  · simp [tSystemParameters, h] at hp
    simp [hp] at hne
  · rcases hd with hd | hd | hd
    · rw [tSystemParameters, if_pos h, if_neg (by omega), if_neg (by omega),
          List.mem_singleton] at hp
      subst hp
      rw [show a * qPow C q i = a * qPow C q i ^ 1 by rw [pow_one], hx]
      exact key _ (by rw [hd]; nlinarith)
    · rw [tSystemParameters, if_pos h, if_neg (by omega), if_pos hd] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · rw [show a * qPow C q i = a * qPow C q i ^ 1 by rw [pow_one], hx]
        exact key _ (by rw [hd]; nlinarith [show k ≤ 2 * ((k + 1) / 2) by omega])
      · rw [hx]
        exact key _ (by rw [hd]; nlinarith [show k ≤ 2 * (k / 2) + 1 by omega])
    · rw [tSystemParameters, if_pos h, if_pos hd] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rw [show a * qPow C q i = a * qPow C q i ^ 1 by rw [pow_one], hx]
        exact key _ (by rw [hd]; nlinarith [show k ≤ 3 * ((k + 2) / 3) by omega])
      · rw [hx]
        exact key _ (by rw [hd]; nlinarith [show k ≤ 3 * ((k + 1) / 3) + 1 by omega])
      · rw [hx]
        exact key _ (by rw [hd]; nlinarith [show k ≤ 3 * (k / 3) + 2 by omega])
  · rw [tSystemParameters, if_neg h, List.mem_singleton] at hp
    subst hp
    rw [show a * qPow C q j * qPow C q j ^ (2 * ((-C.cartan j i).toNat * k)) =
      a * q ^ (C.d j * (1 + 2 * ((-C.cartan j i).toNat * k))) by
        rw [qPow, mul_assoc, ← pow_succ', ← pow_mul, add_comm]]
    exact key _ (by rw [hd]; nlinarith [C.d_pos j])

end QuantumGroup.QuantumAffine
