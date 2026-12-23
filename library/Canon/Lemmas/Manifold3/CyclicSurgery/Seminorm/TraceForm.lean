/-
The pole orders of the traces of a lattice at a place are the absolute values of a linear form.
-/
import Canon.Lemmas.AlgebraicSet.PlaceOrder
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Trace functions of a lattice at a place

A trace function on `ℤ²` with values in a function field is a map `t` with `t 0 = 2` and
`t a * t b = t (a + b) + t (a - b)`, as the traces of two commuting matrices of determinant one
satisfy.  At a place, its pole order is unchanged by adding a vector of regular trace and is
homogeneous, and of two vectors with equal poles the sum or the difference has regular trace.  So
it is the absolute value of a linear form.

## Main result

* `AlgebraicSet.Place.exists_addMonoidHom_abs_eq_poleOrder`: the linear form.
-/

namespace AlgebraicSet.Place

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (x : Place k K)
  {A : Type*} [AddCommGroup A] {t : A → K} (h0 : t 0 = 2)
  (hmul : ∀ a b, t a * t b = t (a + b) + t (a - b))

include h0 hmul in
/-- A trace function is even. -/
theorem traceForm_neg (a : A) : t (-a) = t a := by
  have := hmul 0 a
  rw [h0, zero_add, zero_sub] at this
  linear_combination -this

include h0 hmul in
/-- The trace of twice a vector. -/
theorem traceForm_two_nsmul (a : A) : t (a + a) = t a * t a - 2 := by
  have := hmul a a
  rw [sub_self, h0] at this
  linear_combination -this

include hmul in
/-- The product of the traces of a sum and of a difference. -/
theorem traceForm_add_mul_sub (a b : A) :
    t (a + b) * t (a - b) = t (a + a) + t (b + b) := by
  rw [hmul]
  congr 2 <;> abel

/-- The constant two is regular. -/
theorem two_mem : (2 : K) ∈ x.ring :=
  one_add_one_eq_two (R := K) ▸ add_mem (one_mem _) (one_mem _)

include h0 hmul in
/-- The vectors of regular trace are closed under sums. -/
theorem traceForm_add_mem {a b : A} (ha : t a ∈ x.ring) (hb : t b ∈ x.ring) :
    t (a + b) ∈ x.ring := by
  by_contra h
  obtain ⟨-, hneg⟩ := x.poleOrder_of_notMem h
  have hX : t (a + b) ≠ 0 := fun h' => by simp [h'] at hneg
  have hs : t (a + b) + t (a - b) ∈ x.ring := hmul a b ▸ mul_mem ha hb
  have hp : t (a + b) * t (a - b) ∈ x.ring := by
    rw [traceForm_add_mul_sub hmul, traceForm_two_nsmul h0 hmul, traceForm_two_nsmul h0 hmul]
    exact add_mem (sub_mem (mul_mem ha ha) x.two_mem) (sub_mem (mul_mem hb hb) x.two_mem)
  have hY : t (a - b) ∉ x.ring := fun hy => h (by simpa using sub_mem hs hy)
  obtain ⟨-, hneg'⟩ := x.poleOrder_of_notMem hY
  have hY0 : t (a - b) ≠ 0 := fun h' => by simp [h'] at hneg'
  rw [← ord_nonneg_iff, ord_mul x hX hY0] at hp
  omega

include h0 hmul in
/-- Adding a vector of regular trace does not change a pole. -/
theorem poleOrder_traceForm_add {a b : A} (hb : t b ∈ x.ring) :
    x.poleOrder (t (a + b)) = x.poleOrder (t a) := by
  by_cases ha : t a ∈ x.ring
  · rw [x.poleOrder_eq_zero_iff.2 ha, x.poleOrder_eq_zero_iff.2 (x.traceForm_add_mem h0 hmul ha hb)]
  obtain ⟨-, hneg⟩ := x.poleOrder_of_notMem ha
  have ha0 : t a ≠ 0 := fun h' => by simp [h'] at hneg
  have hb' : 0 ≤ x.ord (t b) := x.ord_nonneg_iff.2 hb
  have hp : t (a + b) * t (a - b) ≠ 0 ∧
      x.ord (t (a + b) * t (a - b)) = 2 * x.ord (t a) := by
    rw [traceForm_add_mul_sub hmul]
    have h2 : t (a + a) ≠ 0 ∧ x.ord (t (a + a)) = 2 * x.ord (t a) := by
      rw [traceForm_two_nsmul h0 hmul, sub_eq_add_neg]
      have hsq : x.ord (t a * t a) = 2 * x.ord (t a) := by rw [ord_mul x ha0 ha0]; ring
      rw [← hsq]
      refine x.ord_add_eq_of_lt (mul_ne_zero ha0 ha0) (Or.inr ?_)
      rw [hsq, ord_neg]
      linarith [x.ord_nonneg_iff.2 x.two_mem]
    rw [← h2.2]
    refine x.ord_add_eq_of_lt h2.1 (Or.inr ?_)
    have := x.ord_nonneg_iff.2 (x.traceForm_add_mem h0 hmul hb hb)
    linarith [h2.2]
  have hX : t (a + b) ≠ 0 := left_ne_zero_of_mul hp.1
  have hY : t (a - b) ≠ 0 := right_ne_zero_of_mul hp.1
  have hxy : x.ord (t (a + b)) + x.ord (t (a - b)) = 2 * x.ord (t a) :=
    (ord_mul x hX hY).symm.trans hp.2
  have hsum : t (a + b) + t (a - b) = t a * t b := (hmul a b).symm
  have hprod : t a * t b = 0 ∨ x.ord (t a) ≤ x.ord (t a * t b) := by
    rcases eq_or_ne (t b) 0 with h | h
    · simp [h]
    · right
      rw [ord_mul x ha0 h]
      omega
  have heq : x.ord (t (a + b)) = x.ord (t a) := by
    rcases lt_trichotomy (x.ord (t (a + b))) (x.ord (t (a - b))) with h | h | h
    · have h' := x.ord_add_eq_of_lt hX (Or.inr h)
      rw [hsum] at h'
      have := hprod.resolve_left h'.1
      omega
    · omega
    · have h' := x.ord_add_eq_of_lt hY (Or.inr h)
      rw [add_comm, hsum] at h'
      have := hprod.resolve_left h'.1
      omega
  rw [poleOrder, poleOrder, heq]

include h0 hmul in
/-- The pole orders are homogeneous. -/
theorem poleOrder_traceForm_zsmul (a : A) (n : ℤ) :
    x.poleOrder (t (n • a)) = |n| * x.poleOrder (t a) := by
  by_cases ha : t a ∈ x.ring
  · rw [x.poleOrder_eq_zero_iff.2 ha, mul_zero, poleOrder_eq_zero_iff]
    have hnat : ∀ m : ℕ, t (m • a) ∈ x.ring := fun m => by
      induction m with
      | zero => rw [zero_nsmul, h0]; exact x.two_mem
      | succ m ih => rw [succ_nsmul]; exact x.traceForm_add_mem h0 hmul ih ha
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [natCast_zsmul]; exact hnat m
    · rw [neg_zsmul, natCast_zsmul, traceForm_neg h0 hmul]; exact hnat m
  obtain ⟨hP, hneg⟩ := x.poleOrder_of_notMem ha
  have ha0 : t a ≠ 0 := fun h' => by simp [h'] at hneg
  have key : ∀ m : ℕ, (t ((m + 1) • a) ≠ 0 ∧
      x.ord (t ((m + 1) • a)) = (m + 1) * x.ord (t a)) ∧
      (m : ℤ) * x.ord (t a) ≤ x.ord (t (m • a)) := fun m => by
    induction m with
    | zero =>
      refine ⟨by simp [ha0], ?_⟩
      rw [zero_nsmul, h0, Nat.cast_zero, zero_mul, ord_nonneg_iff]
      exact x.two_mem
    | succ m ih =>
      refine ⟨?_, by push_cast; exact ih.1.2.ge⟩
      have h := hmul ((m + 1) • a) a
      rw [← succ_nsmul, show (m + 1) • a - a = m • a by rw [succ_nsmul, add_sub_cancel_right]] at h
      rw [show t ((m + 1 + 1) • a) = t ((m + 1) • a) * t a + -t (m • a) by linear_combination -h]
      have hm : x.ord (t ((m + 1) • a) * t a) = ((m + 1 : ℕ) + 1 : ℤ) * x.ord (t a) := by
        rw [ord_mul x ih.1.1 ha0, ih.1.2]; push_cast; ring
      rw [← hm]
      refine x.ord_add_eq_of_lt (mul_ne_zero ih.1.1 ha0) (Or.inr ?_)
      rw [hm, ord_neg]
      push_cast
      linarith [ih.2]
  have hnat : ∀ m : ℕ, x.poleOrder (t (m • a)) = m * x.poleOrder (t a) := by
    rintro (_ | m)
    · rw [zero_nsmul, h0, Nat.cast_zero, zero_mul, poleOrder_eq_zero_iff]; exact x.two_mem
    · have h := (key m).1.2
      rw [hP, poleOrder, h]
      push_cast
      rw [max_eq_right (by nlinarith)]
      ring
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [natCast_zsmul, hnat]; simp
  · rw [neg_zsmul, natCast_zsmul, traceForm_neg h0 hmul, hnat]; simp

include h0 hmul in
/-- Of two vectors with equal poles, the sum or the difference has regular trace. -/
theorem traceForm_add_mem_or_sub_mem {a b : A}
    (hab : x.poleOrder (t a) = x.poleOrder (t b)) :
    t (a + b) ∈ x.ring ∨ t (a - b) ∈ x.ring := by
  by_cases ha : t a ∈ x.ring
  · rw [x.poleOrder_eq_zero_iff.2 ha, eq_comm, poleOrder_eq_zero_iff] at hab
    exact Or.inl (x.traceForm_add_mem h0 hmul ha hab)
  have hb : t b ∉ x.ring := fun h => ha <| by
    rw [← poleOrder_eq_zero_iff, hab, poleOrder_eq_zero_iff]; exact h
  by_contra! h
  obtain ⟨hPa, hna⟩ := x.poleOrder_of_notMem ha
  obtain ⟨hPb, hnb⟩ := x.poleOrder_of_notMem hb
  obtain ⟨-, hnX⟩ := x.poleOrder_of_notMem h.1
  obtain ⟨-, hnY⟩ := x.poleOrder_of_notMem h.2
  have ha0 : t a ≠ 0 := fun h' => by simp [h'] at hna
  have hb0 : t b ≠ 0 := fun h' => by simp [h'] at hnb
  have hX : t (a + b) ≠ 0 := fun h' => by simp [h'] at hnX
  have hY : t (a - b) ≠ 0 := fun h' => by simp [h'] at hnY
  have hsum0 : t (a + b) + t (a - b) ≠ 0 := hmul a b ▸ mul_ne_zero ha0 hb0
  have hmin : min (x.ord (t (a + b))) (x.ord (t (a - b))) ≤ x.ord (t a) + x.ord (t b) := by
    have := x.le_ord_add hsum0 hX hY
    rwa [← hmul, ord_mul x ha0 hb0] at this
  have hsq : ∀ c : A, t c ∉ x.ring → t c * t c - 2 ≠ 0 ∧
      x.ord (t c * t c - 2) = 2 * x.ord (t c) := fun c hc => by
    obtain ⟨-, hn⟩ := x.poleOrder_of_notMem hc
    have hc0 : t c ≠ 0 := fun h' => by simp [h'] at hn
    have hm : x.ord (t c * t c) = 2 * x.ord (t c) := by rw [ord_mul x hc0 hc0]; ring
    rw [← hm, sub_eq_add_neg]
    refine x.ord_add_eq_of_lt (mul_ne_zero hc0 hc0) (Or.inr ?_)
    rw [hm, ord_neg]
    linarith [x.ord_nonneg_iff.2 x.two_mem]
  have hp0 : t (a + a) + t (b + b) ≠ 0 :=
    traceForm_add_mul_sub hmul a b ▸ mul_ne_zero hX hY
  rw [traceForm_two_nsmul h0 hmul, traceForm_two_nsmul h0 hmul] at hp0
  have hle := x.le_ord_add hp0 (hsq a ha).1 (hsq b hb).1
  rw [(hsq a ha).2, (hsq b hb).2, ← traceForm_two_nsmul h0 hmul, ← traceForm_two_nsmul h0 hmul,
    ← traceForm_add_mul_sub hmul, ord_mul x hX hY] at hle
  omega

/-- **The pole order of a trace function of `ℤ²` at a place is the absolute value of a linear
form.** -/
theorem exists_addMonoidHom_abs_eq_poleOrder {t : ℤ × ℤ → K} (h0 : t 0 = 2)
    (hmul : ∀ a b, t a * t b = t (a + b) + t (a - b)) :
    ∃ φ : ℤ × ℤ →+ ℤ, ∀ v, x.poleOrder (t v) = |φ v| := by
  set i := x.poleOrder (t (1, 0)) with hi
  set j := x.poleOrder (t (0, 1)) with hj
  have hi0 : 0 ≤ i := x.poleOrder_nonneg _
  have hj0 : 0 ≤ j := x.poleOrder_nonneg _
  obtain ⟨σ, hσ, hv₀⟩ : ∃ σ : ℤ, |σ| = 1 ∧
      t (j • (1, 0) + (σ * i) • (0, 1)) ∈ x.ring := by
    have heq : x.poleOrder (t (j • (1, 0))) = x.poleOrder (t (i • (0, 1))) := by
      rw [poleOrder_traceForm_zsmul x h0 hmul, poleOrder_traceForm_zsmul x h0 hmul, ← hi, ← hj,
        abs_of_nonneg hi0, abs_of_nonneg hj0, mul_comm]
    rcases x.traceForm_add_mem_or_sub_mem h0 hmul heq with h | h
    · exact ⟨1, rfl, by rwa [one_mul]⟩
    · exact ⟨-1, rfl, by rwa [neg_one_mul, neg_smul, ← sub_eq_add_neg]⟩
  refine ⟨AddMonoidHom.mk' (fun v => σ * i * v.1 - j * v.2) fun a b => by
    simp only [Prod.fst_add, Prod.snd_add]; ring, fun v => ?_⟩
  simp only [AddMonoidHom.mk'_apply]
  rcases eq_or_ne j 0 with hj' | hj'
  · -- the second basis vector is regular
    have hb : t (v.2 • (0, 1)) ∈ x.ring := by
      rw [← poleOrder_eq_zero_iff, poleOrder_traceForm_zsmul x h0 hmul, ← hj, hj', mul_zero]
    have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by simp
    rw [hv, x.poleOrder_traceForm_add h0 hmul hb, poleOrder_traceForm_zsmul x h0 hmul, ← hi]
    simp [hj', abs_mul, hσ, abs_of_nonneg hi0, mul_comm]
  · have hv : j • v = (j * v.2 - σ * i * v.1) • (0, 1) +
        v.1 • (j • (1, 0) + (σ * i) • (0, 1)) := by
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    have hb : t (v.1 • (j • (1, 0) + (σ * i) • (0, 1))) ∈ x.ring := by
      rw [← poleOrder_eq_zero_iff, poleOrder_traceForm_zsmul x h0 hmul,
        x.poleOrder_eq_zero_iff.2 hv₀, mul_zero]
    have h := poleOrder_traceForm_zsmul x h0 hmul v j
    rw [hv, x.poleOrder_traceForm_add h0 hmul hb, poleOrder_traceForm_zsmul x h0 hmul, ← hj,
      abs_of_nonneg hj0] at h
    have h' : x.poleOrder (t v) = |j * v.2 - σ * i * v.1| :=
      mul_left_cancel₀ hj' (by rw [← h, mul_comm])
    rw [h', abs_sub_comm]

end AlgebraicSet.Place
