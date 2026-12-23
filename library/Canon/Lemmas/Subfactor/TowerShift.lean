import Canon.Lemmas.Subfactor.TowerExpectation

/-!
# The canonical shift of a Jones tower

For the levels `T 0 ⊆ T 1 ⊆ ⋯` of a Jones tower, with Jones projections `e 1, e 2, …` and Markov
constant `τ`, the canonical shift is the injective star-homomorphism of the union of the relative
commutants `(T 0)' ∩ T k` that sends `(T 0)' ∩ T k` into `(T 2)' ∩ T (k + 2)` and `e j` to
`e (j + 2)`. In the pictures of planar algebras it adds two strings on the left of a box. Here it
is defined by the relation `shift x * e 1 = τ⁻ᵏ • u * x * star u` with
`u = e 1 * e 2 * ⋯ * e (k + 1)`, which determines it among the elements that commute with `T 1`.

## Main definitions

* `Subfactor.Tower.IsShiftAt T e tr k x y`: `y` is the canonical shift of `x` in `(T 0)' ∩ T k`.
* `Subfactor.Tower.shift T e tr`: the canonical shift, as a function on the ambient algebra.

## Main results

* `Subfactor.Tower.exists_isShiftAt`, `Subfactor.Tower.IsShiftAt.unique`: existence and
  uniqueness.
* `Subfactor.Tower.shift_mem`, `Subfactor.Tower.shift_mul`, `Subfactor.Tower.shift_star`,
  `Subfactor.Tower.shift_e`, `Subfactor.Tower.shift_mul_up`: the shift is a star-homomorphism
  into `(T 2)' ∩ T (k + 2)`, moves the Jones projections two steps, and is intertwined by `u`.
-/

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

section Defs

variable (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)

/-- `y` is the canonical shift of the element `x` of `(T 0)' ∩ T k`: it lies in
`(T 1)' ∩ T (k + 2)` and `y * e 1 = τ⁻ᵏ • u * x * star u` with `u = e 1 * e 2 * ⋯ * e (k + 1)`. -/
def IsShiftAt (k : ℕ) (x y : B) : Prop :=
  x ∈ relativeCommutant (T 0) (T k) ∧ y ∈ relativeCommutant (T 1) (T (k + 2)) ∧
    y * e 1 = (tr (e 1))⁻¹ ^ k • (up e 1 (k + 1) * x * down e 1 (k + 1))

open Classical in
/-- The canonical shift of the relative commutants of a Jones tower, as a function on the
ambient algebra: on `(T 0)' ∩ T k` it takes values in `(T 2)' ∩ T (k + 2)`; it is `0` on elements
that lie in no relative commutant `(T 0)' ∩ T k`. -/
noncomputable def shift (x : B) : B :=
  if hx : ∃ k y, IsShiftAt T e tr k x y then hx.choose_spec.choose else 0

end Defs

variable {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### The words `e 1 * ⋯ * e (k + 1)` and the compression -/

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- `e 1 * ⋯ * e (k + 2)` is `e 1 * ⋯ * e (k + 1)` times `e (k + 2)`. -/
private theorem up_one_succ (e : ℕ → B) (k : ℕ) :
    up e 1 (k + 2) = up e 1 (k + 1) * e (k + 2) := by
  rw [up_succ_right e 1 (k + 1), show 1 + (k + 1) = k + 2 by omega]

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- `e (k + 2) * ⋯ * e 1` is `e (k + 2)` times `e (k + 1) * ⋯ * e 1`. -/
private theorem down_one_succ (e : ℕ → B) (k : ℕ) :
    down e 1 (k + 2) = e (k + 2) * down e 1 (k + 1) := by
  rw [down_succ_right e 1 (k + 1), show 1 + (k + 1) = k + 2 by omega]

/-- `e 1 * (e 1 * ⋯ * e (k + 1)) = e 1 * ⋯ * e (k + 1)`. -/
private theorem e_one_mul_up (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    e 1 * up e 1 (k + 1) = up e 1 (k + 1) := by
  rw [up_succ, ← mul_assoc, h.e_mul_self 0]

/-- `(e (k + 1) * ⋯ * e 1) * e 1 = e (k + 1) * ⋯ * e 1`. -/
private theorem down_mul_e_one (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    down e 1 (k + 1) * e 1 = down e 1 (k + 1) := by
  rw [down_succ, mul_assoc, h.e_mul_self 0]

/-- `(e 1 * ⋯ * e (k + 1)) * e (k + 1) = e 1 * ⋯ * e (k + 1)`. -/
private theorem up_mul_e_last (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    up e 1 (k + 1) * e (k + 1) = up e 1 (k + 1) := by
  rw [up_succ_right, mul_assoc, Nat.add_comm 1 k, h.e_mul_self k]

/-- `e (k + 1) * (e (k + 1) * ⋯ * e 1) = e (k + 1) * ⋯ * e 1`. -/
private theorem e_last_mul_down (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    e (k + 1) * down e 1 (k + 1) = down e 1 (k + 1) := by
  rw [down_succ_right, ← mul_assoc, Nat.add_comm 1 k, h.e_mul_self k]

/-- `star u * u = τ ^ k • e (k + 1)` for `u = e 1 * ⋯ * e (k + 1)`. -/
private theorem down_mul_up_one (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    down e 1 (k + 1) * up e 1 (k + 1) = tr (e 1) ^ k • e (k + 1) := by
  rw [down_mul_up h le_rfl k, Nat.add_comm 1 k]

/-- `u = e 1 * ⋯ * e (k + 1)` lies in `T (k + 2)`. -/
private theorem up_one_mem (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    up e 1 (k + 1) ∈ T (k + 2) := by
  have h1 := up_mem h (i := 1) le_rfl (k + 1)
  rwa [show 1 + (k + 1) = k + 2 by omega] at h1

/-- The compression `τ⁻ᵏ • u * x * star u` of `x` by `u = e 1 * ⋯ * e (k + 1)`: for `x` in
`(T 0)' ∩ T k` it is the product of the canonical shift of `x` with `e 1`. -/
private noncomputable def shiftAux (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (k : ℕ) (x : B) : B :=
  (tr (e 1))⁻¹ ^ k • (up e 1 (k + 1) * x * down e 1 (k + 1))

/-- `e 1` times the compression is the compression. -/
private theorem e_one_mul_shiftAux (h : IsAlgebraicJonesTower T e tr) (k : ℕ) (x : B) :
    e 1 * shiftAux e tr k x = shiftAux e tr k x := by
  rw [shiftAux, mul_smul_comm, ← mul_assoc, ← mul_assoc, e_one_mul_up h k]

/-- The compression of an element of `T k` is the same at the level `k + 1`. -/
private theorem shiftAux_succ (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ T k) : shiftAux e tr (k + 1) x = shiftAux e tr k x := by
  have h1 : e (k + 2) * x = x * e (k + 2) := h.e_commute_of_le (Nat.le_succ k) hx
  have h2 : e (k + 1) * x = x * e (k + 1) := h.e_commute k hx
  have key : up e 1 (k + 2) * x * down e 1 (k + 2) =
      tr (e 1) • (up e 1 (k + 1) * x * down e 1 (k + 1)) := by
    calc up e 1 (k + 2) * x * down e 1 (k + 2)
        = up e 1 (k + 1) * (e (k + 2) * x) * (e (k + 2) * down e 1 (k + 1)) := by
          rw [up_one_succ, down_one_succ]
          simp only [mul_assoc]
      _ = up e 1 (k + 1) * x * (e (k + 2) * e (k + 2)) * down e 1 (k + 1) := by
          rw [h1]
          simp only [mul_assoc]
      _ = up e 1 (k + 1) * e (k + 1) * x * e (k + 2) * (e (k + 1) * down e 1 (k + 1)) := by
          rw [h.e_mul_self (k + 1), up_mul_e_last h k, e_last_mul_down h k]
      _ = up e 1 (k + 1) * (e (k + 1) * x) * e (k + 2) * e (k + 1) * down e 1 (k + 1) := by
          simp only [mul_assoc]
      _ = up e 1 (k + 1) * x * (e (k + 1) * e (k + 2) * e (k + 1)) * down e 1 (k + 1) := by
          rw [h2]
          simp only [mul_assoc]
      _ = tr (e 1) • (up e 1 (k + 1) * x * down e 1 (k + 1)) := by
          rw [h.e_mul_e_succ_mul_e k, mul_smul_comm, smul_mul_assoc,
            mul_assoc (up e 1 (k + 1)) x, ← h2, ← mul_assoc, up_mul_e_last h k]
  rw [shiftAux, shiftAux, key, smul_smul, pow_succ, mul_assoc, inv_mul_cancel₀ h.tau_ne_zero,
    mul_one]

/-- The compression of an element of `T k` is the same at every higher level. -/
private theorem shiftAux_of_le (h : IsAlgebraicJonesTower T e tr) {k l : ℕ} (hkl : k ≤ l)
    {x : B} (hx : x ∈ T k) : shiftAux e tr l x = shiftAux e tr k x := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hkl ih => rw [shiftAux_succ h (h.mono_le hkl hx), ih]

/-- The compression does not depend on the level. -/
private theorem shiftAux_eq (h : IsAlgebraicJonesTower T e tr) {k l : ℕ} {x : B}
    (hk : x ∈ T k) (hl : x ∈ T l) : shiftAux e tr k x = shiftAux e tr l x := by
  rcases le_total k l with hkl | hlk
  · exact (shiftAux_of_le h hkl hk).symm
  · exact shiftAux_of_le h hlk hl

/-- The compression is multiplicative on `T k`. -/
private theorem shiftAux_mul (h : IsAlgebraicJonesTower T e tr) {k : ℕ} (x : B) {y : B}
    (hy : y ∈ T k) : shiftAux e tr k (x * y) = shiftAux e tr k x * shiftAux e tr k y := by
  have h2 : e (k + 1) * y = y * e (k + 1) := h.e_commute k hy
  have key : up e 1 (k + 1) * x * down e 1 (k + 1) * (up e 1 (k + 1) * y * down e 1 (k + 1)) =
      tr (e 1) ^ k • (up e 1 (k + 1) * (x * y) * down e 1 (k + 1)) := by
    calc up e 1 (k + 1) * x * down e 1 (k + 1) * (up e 1 (k + 1) * y * down e 1 (k + 1))
        = up e 1 (k + 1) * x * (down e 1 (k + 1) * up e 1 (k + 1)) * y *
            down e 1 (k + 1) := by simp only [mul_assoc]
      _ = tr (e 1) ^ k • (up e 1 (k + 1) * x * (e (k + 1) * y) * down e 1 (k + 1)) := by
          rw [down_mul_up_one h k]
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = tr (e 1) ^ k • (up e 1 (k + 1) * (x * y) * (e (k + 1) * down e 1 (k + 1))) := by
          rw [h2]
          simp only [mul_assoc]
      _ = tr (e 1) ^ k • (up e 1 (k + 1) * (x * y) * down e 1 (k + 1)) := by
          rw [e_last_mul_down h k]
  have hτ : (tr (e 1))⁻¹ ^ k * (tr (e 1))⁻¹ ^ k * tr (e 1) ^ k = (tr (e 1))⁻¹ ^ k := by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ h.tau_ne_zero, one_pow, mul_one]
  rw [shiftAux, shiftAux, shiftAux, smul_mul_smul_comm, key, smul_smul, hτ]

/-- The compression commutes with the star. -/
private theorem star_shiftAux (h : IsAlgebraicJonesTower T e tr) (k : ℕ) (x : B) :
    star (shiftAux e tr k x) = shiftAux e tr k (star x) := by
  obtain ⟨r, -, hr⟩ := h.exists_tau_pos
  have hstar : star ((tr (e 1))⁻¹ ^ k) = (tr (e 1))⁻¹ ^ k := by
    rw [hr, star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [shiftAux, shiftAux, star_smul, hstar, star_mul, star_mul, star_down h le_rfl,
    star_up h le_rfl, mul_assoc]

/-- The compression of the unit is `e 1`. -/
private theorem shiftAux_one (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    shiftAux e tr k 1 = e 1 := by
  rw [shiftAux, mul_one, up_mul_down h le_rfl k, smul_smul, ← mul_pow,
    inv_mul_cancel₀ h.tau_ne_zero, one_pow, one_smul]

/-- The compression of `e j` is `e (j + 2) * e 1`, for `1 ≤ j < k`. -/
private theorem shiftAux_e (h : IsAlgebraicJonesTower T e tr) {k j : ℕ} (hj : 1 ≤ j)
    (hjk : j + 1 ≤ k) : shiftAux e tr k (e j) = e (j + 2) * e 1 := by
  rw [shiftAux, up_mul_e h le_rfl hj (by omega), mul_assoc, up_mul_down h le_rfl k,
    mul_smul_comm, smul_smul, ← mul_pow, inv_mul_cancel₀ h.tau_ne_zero, one_pow, one_smul]

/-- The compression of `x` in `T k` times `u = e 1 * ⋯ * e (k + 1)` is `u * x`. -/
private theorem shiftAux_mul_up (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ T k) : shiftAux e tr k x * up e 1 (k + 1) = up e 1 (k + 1) * x := by
  rw [shiftAux, smul_mul_assoc, mul_assoc, down_mul_up_one h k, mul_smul_comm, smul_smul,
    ← mul_pow, inv_mul_cancel₀ h.tau_ne_zero, one_pow, one_smul, mul_assoc, ← h.e_commute k hx,
    ← mul_assoc, up_mul_e_last h k]

/-- For `x` in `(T 0)' ∩ T k` and `u = e 1 * ⋯ * e (k + 1)`, the element `u * x * star u` lies
in `T (k + 2)`, commutes with `T 0` and is fixed by the multiplications with `e 1`. -/
private theorem up_mul_mul_down_spec (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    up e 1 (k + 1) * x * down e 1 (k + 1) ∈ T (k + 2) ∧
      (∀ n ∈ T 0, up e 1 (k + 1) * x * down e 1 (k + 1) * n =
        n * (up e 1 (k + 1) * x * down e 1 (k + 1))) ∧
      e 1 * (up e 1 (k + 1) * x * down e 1 (k + 1)) = up e 1 (k + 1) * x * down e 1 (k + 1) ∧
      up e 1 (k + 1) * x * down e 1 (k + 1) * e 1 = up e 1 (k + 1) * x * down e 1 (k + 1) := by
  obtain ⟨hxk, hx0⟩ := mem_relativeCommutant_iff.1 hx
  refine ⟨mul_mem (mul_mem (up_one_mem h k) (h.mono_le (by omega) hxk))
    (down_one_mem h (k + 1)), fun n hn => ?_, ?_, ?_⟩
  · have hu : up e 1 (k + 1) * n = n * up e 1 (k + 1) :=
      up_mul_comm_of_mem h (j := 0) le_rfl (k + 1) hn
    have hd : down e 1 (k + 1) * n = n * down e 1 (k + 1) :=
      down_mul_comm_of_mem h (j := 0) le_rfl (k + 1) hn
    calc up e 1 (k + 1) * x * down e 1 (k + 1) * n
        = up e 1 (k + 1) * x * (down e 1 (k + 1) * n) := by simp only [mul_assoc]
      _ = up e 1 (k + 1) * (n * x) * down e 1 (k + 1) := by
          rw [hd, hx0 n hn]
          simp only [mul_assoc]
      _ = n * (up e 1 (k + 1) * x * down e 1 (k + 1)) := by
          rw [← mul_assoc (up e 1 (k + 1)) n, hu]
          simp only [mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, e_one_mul_up h k]
  · rw [mul_assoc, down_mul_e_one h k]

/-- For dual bases `a`, `b` of `T 1` over `T 0`, the element
`τ⁻ᵏ • ∑ j, a j * (u * x * star u) * b j` is a canonical shift of `x`. -/
private theorem isShiftAt_sum (h : IsAlgebraicJonesTower T e tr) {n : ℕ} {a b : Fin n → B}
    (hab : IsBasisPair T e a b) {k : ℕ} {x : B} (hx : x ∈ relativeCommutant (T 0) (T k)) :
    IsShiftAt T e tr k x
      ((tr (e 1))⁻¹ ^ k • ∑ j, a j * (up e 1 (k + 1) * x * down e 1 (k + 1)) * b j) := by
  obtain ⟨hz, hz0, hz1, hz2⟩ := up_mul_mul_down_spec h hx
  have hT1 : T 1 ≤ T (k + 2) := h.mono_le (by omega)
  refine ⟨hx, mem_relativeCommutant_iff.2 ⟨?_, fun m hm => ?_⟩, ?_⟩
  · exact (T (k + 2)).smul_mem
      (sum_mem fun j _ => mul_mem (mul_mem (hT1 (hab.1 j)) hz) (hT1 (hab.2.1 j))) _
  · rw [mul_smul_comm, smul_mul_assoc, hab.sum_mul_mul_comm h hz0 hm]
  · rw [smul_mul_assoc, (hab.sum_mul_mul_mul_e h hz0 hz1 hz2).1]

/-! ### Existence and uniqueness -/

/-- Every element of `(T 0)' ∩ T k` has a canonical shift. -/
theorem exists_isShiftAt (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) : ∃ y, IsShiftAt T e tr k x y := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPair h
  exact ⟨_, isShiftAt_sum h hab hx⟩

/-- The canonical shift of `x` does not depend on the level `k` with `x` in `(T 0)' ∩ T k`. -/
theorem IsShiftAt.unique (h : IsAlgebraicJonesTower T e tr) {k k' : ℕ} {x y y' : B}
    (hy : IsShiftAt T e tr k x y) (hy' : IsShiftAt T e tr k' x y') : y = y' := by
  obtain ⟨hxk, -⟩ := mem_relativeCommutant_iff.1 hy.1
  obtain ⟨hxk', -⟩ := mem_relativeCommutant_iff.1 hy'.1
  obtain ⟨-, hy1⟩ := mem_relativeCommutant_iff.1 hy.2.1
  obtain ⟨-, hy1'⟩ := mem_relativeCommutant_iff.1 hy'.2.1
  have he : y * e 1 = y' * e 1 := by
    rw [hy.2.2, hy'.2.2]
    exact shiftAux_eq h hxk hxk'
  have hd : ∀ m ∈ T 1, (y - y') * m = m * (y - y') := fun m hm => by
    rw [sub_mul, mul_sub, hy1 m hm, hy1' m hm]
  exact sub_eq_zero.1 (eq_zero_of_mul_e_one h hd (by rw [sub_mul, he, sub_self]))

/-- The canonical shift of an element of `(T 0)' ∩ T k` has the defining properties. -/
theorem isShiftAt_shift (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) : IsShiftAt T e tr k x (shift T e tr x) := by
  obtain ⟨y, hy⟩ := exists_isShiftAt h hx
  have hex : ∃ k y, IsShiftAt T e tr k x y := ⟨k, y, hy⟩
  have hs : shift T e tr x = hex.choose_spec.choose := dif_pos hex
  rw [hs, hex.choose_spec.choose_spec.unique h hy]
  exact hy

/-- An element with the defining properties of the canonical shift of `x` is the shift of
`x`. -/
theorem IsShiftAt.shift_eq (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x y : B}
    (hy : IsShiftAt T e tr k x y) : shift T e tr x = y := by
  exact (isShiftAt_shift h hy.1).unique h hy

/-- The canonical shift in terms of dual bases of `T 1` over `T 0`. -/
theorem shift_eq_sum (h : IsAlgebraicJonesTower T e tr) {n : ℕ} {a b : Fin n → B}
    (hab : IsBasisPair T e a b) {k : ℕ} {x : B} (hx : x ∈ relativeCommutant (T 0) (T k)) :
    shift T e tr x =
      (tr (e 1))⁻¹ ^ k • ∑ j, a j * (up e 1 (k + 1) * x * down e 1 (k + 1)) * b j := by
  exact (isShiftAt_sum h hab hx).shift_eq h

/-- The canonical shift times `e 1` is the compression `τ⁻ᵏ • u * x * star u`. -/
theorem shift_mul_e_one (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    shift T e tr x * e 1 = (tr (e 1))⁻¹ ^ k • (up e 1 (k + 1) * x * down e 1 (k + 1)) := by
  exact (isShiftAt_shift h hx).2.2

/-- `e 1` times the canonical shift is the compression `τ⁻ᵏ • u * x * star u`: the shift
commutes with `e 1`. -/
theorem e_one_mul_shift (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    e 1 * shift T e tr x = (tr (e 1))⁻¹ ^ k • (up e 1 (k + 1) * x * down e 1 (k + 1)) := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPair h
  obtain ⟨-, hz0, hz1, hz2⟩ := up_mul_mul_down_spec h hx
  rw [shift_eq_sum h hab hx, mul_smul_comm, (hab.sum_mul_mul_mul_e h hz0 hz1 hz2).2]

/-- The canonical shift maps `(T 0)' ∩ T k` into `(T 2)' ∩ T (k + 2)`. -/
theorem shift_mem (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    shift T e tr x ∈ relativeCommutant (T 2) (T (k + 2)) := by
  obtain ⟨hmem, hy1⟩ := mem_relativeCommutant_iff.1 (isShiftAt_shift h hx).2.1
  have he : e 1 * shift T e tr x = shift T e tr x * e 1 := by
    rw [e_one_mul_shift h hx, shift_mul_e_one h hx]
  refine mem_relativeCommutant_iff.2 ⟨hmem, fun w hw => ?_⟩
  obtain ⟨m, a, c, ha, hc, rfl⟩ := h.exists_sum_mul_e_mul_eq 0 hw
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc a i * e 1 * c i * shift T e tr x = a i * (e 1 * shift T e tr x) * c i := by
        rw [mul_assoc, hy1 (c i) (hc i)]
        simp only [mul_assoc]
    _ = shift T e tr x * (a i * e 1 * c i) := by
        rw [he, ← mul_assoc, hy1 (a i) (ha i)]
        simp only [mul_assoc]

/-! ### The shift is an injective star-homomorphism -/

/-- The canonical shift is additive. -/
theorem shift_add (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x y : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) (hy : y ∈ relativeCommutant (T 0) (T k)) :
    shift T e tr (x + y) = shift T e tr x + shift T e tr y := by
  refine IsShiftAt.shift_eq h ⟨add_mem hx hy,
    add_mem (isShiftAt_shift h hx).2.1 (isShiftAt_shift h hy).2.1, ?_⟩
  rw [add_mul, shift_mul_e_one h hx, shift_mul_e_one h hy, mul_add, add_mul, smul_add]

/-- The canonical shift is homogeneous. -/
theorem shift_smul (h : IsAlgebraicJonesTower T e tr) {k : ℕ} (c : ℂ) {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    shift T e tr (c • x) = c • shift T e tr x := by
  refine IsShiftAt.shift_eq h ⟨(relativeCommutant (T 0) (T k)).smul_mem hx c,
    (relativeCommutant (T 1) (T (k + 2))).smul_mem (isShiftAt_shift h hx).2.1 c, ?_⟩
  rw [smul_mul_assoc, shift_mul_e_one h hx, mul_smul_comm, smul_mul_assoc, smul_comm]

/-- The canonical shift is multiplicative. -/
theorem shift_mul (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x y : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) (hy : y ∈ relativeCommutant (T 0) (T k)) :
    shift T e tr (x * y) = shift T e tr x * shift T e tr y := by
  obtain ⟨hyk, -⟩ := mem_relativeCommutant_iff.1 hy
  refine IsShiftAt.shift_eq h ⟨mul_mem hx hy,
    mul_mem (isShiftAt_shift h hx).2.1 (isShiftAt_shift h hy).2.1, ?_⟩
  have h1 : shift T e tr y * e 1 = shiftAux e tr k y := shift_mul_e_one h hy
  have h2 : shift T e tr x * e 1 = shiftAux e tr k x := shift_mul_e_one h hx
  have h3 : shift T e tr x * shift T e tr y * e 1 = shiftAux e tr k (x * y) := by
    rw [mul_assoc, h1, ← e_one_mul_shiftAux h k y, ← mul_assoc, h2, shiftAux_mul h x hyk]
  exact h3

/-- The canonical shift of the unit is the unit. -/
theorem shift_one (h : IsAlgebraicJonesTower T e tr) : shift T e tr (1 : B) = 1 := by
  refine IsShiftAt.shift_eq (k := 0) h ⟨one_mem _, one_mem _, ?_⟩
  have h1 : (1 : B) * e 1 = shiftAux e tr 0 1 := by rw [one_mul, shiftAux_one h 0]
  exact h1

/-- The canonical shift commutes with the star. -/
theorem shift_star (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    shift T e tr (star x) = star (shift T e tr x) := by
  refine IsShiftAt.shift_eq h ⟨star_mem hx, star_mem (isShiftAt_shift h hx).2.1, ?_⟩
  have h1 : e 1 * shift T e tr x = shiftAux e tr k x := e_one_mul_shift h hx
  have h2 : star (shift T e tr x) * e 1 = shiftAux e tr k (star x) := by
    rw [← star_shiftAux h k x, ← h1, star_mul, h.star_e 0]
  exact h2

/-- The canonical shift moves the Jones projections two steps. -/
theorem shift_e (h : IsAlgebraicJonesTower T e tr) {j : ℕ} (hj : 1 ≤ j) :
    shift T e tr (e j) = e (j + 2) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hx : e (i + 1) ∈ relativeCommutant (T 0) (T (i + 1 + 1)) :=
    mem_relativeCommutant_iff.2 ⟨h.e_mem i, fun s hs =>
      (h.e_commute_of_le (Nat.zero_le i) hs).symm⟩
  have hy : e (i + 1 + 2) ∈ relativeCommutant (T 1) (T (i + 1 + 1 + 2)) :=
    mem_relativeCommutant_iff.2 ⟨h.e_mem (i + 2), fun s hs =>
      (h.e_commute_of_le (i := 1) (k := i + 2) (by omega) hs).symm⟩
  have h1 : e (i + 1 + 2) * e 1 = shiftAux e tr (i + 1 + 1) (e (i + 1)) :=
    (shiftAux_e h hj le_rfl).symm
  exact IsShiftAt.shift_eq h ⟨hx, hy, h1⟩

/-- The word `u = e 1 * ⋯ * e (k + 1)` intertwines `x` and its shift. -/
theorem shift_mul_up (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    shift T e tr x * up e 1 (k + 1) = up e 1 (k + 1) * x := by
  obtain ⟨hxk, -⟩ := mem_relativeCommutant_iff.1 hx
  have h1 : shift T e tr x * e 1 = shiftAux e tr k x := shift_mul_e_one h hx
  calc shift T e tr x * up e 1 (k + 1) = shift T e tr x * e 1 * up e 1 (k + 1) := by
        rw [mul_assoc, e_one_mul_up h k]
    _ = up e 1 (k + 1) * x := by rw [h1, shiftAux_mul_up h hxk]

/-- The word `star u = e (k + 1) * ⋯ * e 1` intertwines the shift of `x` and `x`. -/
theorem down_mul_shift (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    down e 1 (k + 1) * shift T e tr x = x * down e 1 (k + 1) := by
  have h1 := congrArg star (shift_mul_up h (star_mem hx))
  rwa [star_mul, star_mul, star_star, shift_star h hx, star_star, star_up h le_rfl] at h1

end Tower

end Subfactor
