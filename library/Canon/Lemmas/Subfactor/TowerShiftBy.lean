import Canon.Lemmas.Subfactor.TowerShift

/-!
# Iterates of the canonical shift

The tower `T 1 ⊆ T 2 ⊆ ⋯` of the levels above `T 1` of a Jones tower is again a Jones tower, and
on `(T 1)' ∩ T k` its canonical shift agrees with that of the tower itself. Hence the canonical
shift maps `(T j)' ∩ T k` into `(T (j + 2))' ∩ T (k + 2)`, and its iterates `shiftBy i`, for even
`i`, map `(T 0)' ∩ T k` into `(T i)' ∩ T (k + i)`: they add `i` strings on the left of a box.

## Main definitions

* `Subfactor.Tower.succE e`: the Jones projections of the tower above `T 1`.
* `Subfactor.Tower.shiftBy T e tr i`: the canonical shift by `i` strings, for even `i`.
-/

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

section Defs

variable (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)

/-- The Jones projections of the tower `T 1 ⊆ T 2 ⊆ ⋯`: the projection of index `j + 1` is
`e (j + 2)`, and the one of index `0` is `0`. -/
def succE : ℕ → B
  | 0 => 0
  | j + 1 => e (j + 2)

/-- The canonical shift by `i` strings, for even `i`: the shift iterated `i / 2` times. -/
noncomputable def shiftBy (i : ℕ) (x : B) : B :=
  (shift T e tr)^[i / 2] x

end Defs

variable {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### Membership in relative commutants -/

/-- The Jones projection `e j`, `1 ≤ j`, lies in `(T 0)' ∩ T k` for `j + 1 ≤ k`. -/
private theorem e_mem_relativeCommutant (h : IsAlgebraicJonesTower T e tr) {j k : ℕ} (hj : 1 ≤ j)
    (hjk : j + 1 ≤ k) : e j ∈ relativeCommutant (T 0) (T k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact mem_relativeCommutant_iff.2
    ⟨h.e_mem_of_le hjk, fun s hs => (h.e_commute_of_le (Nat.zero_le j) hs).symm⟩

/-! ### The tower above `T 1` -/

/-- The levels `T 1 ⊆ T 2 ⊆ ⋯` of a Jones tower, with the Jones projections `succE e` and the
same trace, satisfy the algebraic laws of a Jones tower again. -/
theorem isAlgebraicJonesTower_succ (h : IsAlgebraicJonesTower T e tr) :
    IsAlgebraicJonesTower (fun k => T (k + 1)) (succE e) tr := by
  refine ⟨fun k => h.mono (k + 1), h.tr_one, fun k => h.tr_mul_comm (k + 1),
    fun k => h.tr_star_mul_self_pos (k + 1), rfl, fun k => h.e_isStarProjection (k + 1),
    fun k => h.e_mul_mul_e (k + 1), fun k => h.span_eq (k + 1), fun k x hx => ?_⟩
  have hτ : tr (e 2) = tr (e 1) := h.tr_e 1
  show tr (x * e (k + 2)) = tr (e 2) * tr x
  rw [hτ]
  exact h.markov (k + 1) x hx

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- The ascending words of the tower above `T 1` are those of the tower, one step higher. -/
theorem up_succE (e : ℕ → B) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) : up (succE e) i n = up e (i + 1) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    show succE e (i + 1) * up (succE e) (i + 1 + 1) n = e (i + 1 + 1) * up e (i + 1 + 1 + 1) n
    rw [ih (Nat.le_add_left 1 (i + 1))]
    rfl

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- The descending words of the tower above `T 1` are those of the tower, one step higher. -/
theorem down_succE (e : ℕ → B) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    down (succE e) i n = down e (i + 1) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    show down (succE e) (i + 1 + 1) n * succE e (i + 1) =
      down e (i + 1 + 1 + 1) n * e (i + 1 + 1)
    rw [ih (Nat.le_add_left 1 (i + 1))]
    rfl

/-- On `(T 1)' ∩ T (k + 1)` the canonical shifts of the tower and of the tower above `T 1`
agree. -/
theorem shift_eq_shift_succ (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 1) (T (k + 1))) :
    shift T e tr x = shift (fun k => T (k + 1)) (succE e) tr x := by
  have hS := isShiftAt_shift (isAlgebraicJonesTower_succ h) (k := k) (x := x) hx
  set y := shift (fun k => T (k + 1)) (succE e) tr x
  have hy : y ∈ relativeCommutant (T 2) (T (k + 3)) := hS.2.1
  have hτ : tr (e 2) = tr (e 1) := h.tr_e 1
  have hye : y * e 2 = (tr (e 1))⁻¹ ^ k • (up e 2 (k + 1) * x * down e 2 (k + 1)) := by
    have h1 : y * e 2 =
        (tr (e 2))⁻¹ ^ k • (up (succE e) 1 (k + 1) * x * down (succE e) 1 (k + 1)) := hS.2.2
    rwa [up_succE e le_rfl, down_succE e le_rfl, hτ] at h1
  have hcomm : e 1 * y = y * e 1 := (mem_relativeCommutant_iff.1 hy).2 (e 1) (h.e_mem 0)
  have hTL : e 1 * e 2 * e 1 = tr (e 1) • e 1 := h.e_mul_e_succ_mul_e 0
  have hw : up e 1 (k + 1 + 1) * x * down e 1 (k + 1 + 1) =
      e 1 * (up e 2 (k + 1) * x * down e 2 (k + 1)) * e 1 := by
    show e 1 * up e 2 (k + 1) * x * (down e 2 (k + 1) * e 1) = _
    simp only [mul_assoc]
  refine IsShiftAt.shift_eq h (k := k + 1) ⟨mem_relativeCommutant_of_le (h.mono 0) le_rfl hx,
    mem_relativeCommutant_of_le (h.mono 1) le_rfl hy, ?_⟩
  calc y * e 1 = (tr (e 1))⁻¹ • (y * (e 1 * e 2 * e 1)) := by
        rw [hTL, mul_smul_comm, smul_smul, inv_mul_cancel₀ h.tau_ne_zero, one_smul]
    _ = (tr (e 1))⁻¹ • (e 1 * (y * e 2) * e 1) := by
        rw [← mul_assoc (e 1) y, hcomm]
        simp only [mul_assoc]
    _ = (tr (e 1))⁻¹ ^ (k + 1) • (up e 1 (k + 1 + 1) * x * down e 1 (k + 1 + 1)) := by
        rw [hye, hw, pow_succ', mul_smul, mul_smul_comm, smul_mul_assoc]

/-- The canonical shift maps `(T j)' ∩ T k` into `(T (j + 2))' ∩ T (k + 2)`. -/
theorem shift_mem_of_mem (h : IsAlgebraicJonesTower T e tr) {j k : ℕ} (hjk : j ≤ k) {x : B}
    (hx : x ∈ relativeCommutant (T j) (T k)) :
    shift T e tr x ∈ relativeCommutant (T (j + 2)) (T (k + 2)) := by
  induction j generalizing T e k x with
  | zero => exact shift_mem h hx
  | succ j ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hjk)
    rw [shift_eq_shift_succ h
      (mem_relativeCommutant_of_le (h.mono_le (Nat.le_add_left 1 j)) le_rfl hx)]
    exact ih (isAlgebraicJonesTower_succ h) (Nat.le_of_succ_le_succ hjk) hx

/-! ### Iterates -/

/-- The shift by no string is the identity. -/
theorem shiftBy_zero (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (x : B) :
    shiftBy T e tr 0 x = x := rfl

/-- The shift by `i + 2` strings is the shift by `i` strings followed by the canonical shift. -/
theorem shiftBy_add_two (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (i : ℕ)
    (x : B) : shiftBy T e tr (i + 2) x = shift T e tr (shiftBy T e tr i x) := by
  unfold shiftBy
  rw [Nat.add_div_right i two_pos, Function.iterate_succ_apply']

/-- The shift by `i + 2` strings is the canonical shift followed by the shift by `i` strings. -/
theorem shiftBy_two_add (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (i : ℕ)
    (x : B) : shiftBy T e tr (i + 2) x = shiftBy T e tr i (shift T e tr x) := by
  unfold shiftBy
  rw [Nat.add_div_right i two_pos, Function.iterate_succ_apply]

/-- For even `i` and `j`, the shift by `i + j` strings is the shift by `j` strings followed by
the shift by `i` strings. -/
theorem shiftBy_add (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) {i j : ℕ}
    (hi : Even i) (hj : Even j) (x : B) :
    shiftBy T e tr (i + j) x = shiftBy T e tr i (shiftBy T e tr j x) := by
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨b, rfl⟩ := hj
  unfold shiftBy
  rw [← Function.iterate_add_apply, show (a + a + (b + b)) / 2 = (a + a) / 2 + (b + b) / 2 by omega]

/-- The `a`-th iterate of the canonical shift maps `(T j)' ∩ T k` into
`(T (j + 2 * a))' ∩ T (k + 2 * a)`. -/
private theorem iterate_shift_mem (h : IsAlgebraicJonesTower T e tr) (a : ℕ) {j k : ℕ}
    (hjk : j ≤ k) {x : B} (hx : x ∈ relativeCommutant (T j) (T k)) :
    (shift T e tr)^[a] x ∈ relativeCommutant (T (j + 2 * a)) (T (k + 2 * a)) := by
  induction a generalizing j k x with
  | zero => exact hx
  | succ a ih =>
    have h1 := ih (Nat.add_le_add_right hjk 2) (shift_mem_of_mem h hjk hx)
    rwa [show j + 2 + 2 * a = j + 2 * (a + 1) by ring,
      show k + 2 + 2 * a = k + 2 * (a + 1) by ring] at h1

/-- The `a`-th iterate of the canonical shift maps `(T 0)' ∩ T k` into `(T 0)' ∩ T (k + 2 * a)`. -/
private theorem iterate_shift_mem_zero (h : IsAlgebraicJonesTower T e tr) (a : ℕ) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    (shift T e tr)^[a] x ∈ relativeCommutant (T 0) (T (k + 2 * a)) :=
  mem_relativeCommutant_of_le (h.mono_le (Nat.zero_le _)) le_rfl
    (iterate_shift_mem h a (Nat.zero_le k) hx)

/-- The shift by `i` strings maps `(T j)' ∩ T k` into `(T (j + i))' ∩ T (k + i)`. -/
theorem shiftBy_mem (h : IsAlgebraicJonesTower T e tr) {i j k : ℕ} (hi : Even i) (hjk : j ≤ k)
    {x : B} (hx : x ∈ relativeCommutant (T j) (T k)) :
    shiftBy T e tr i x ∈ relativeCommutant (T (j + i)) (T (k + i)) := by
  have h1 := iterate_shift_mem h (i / 2) hjk hx
  rwa [Nat.two_mul_div_two_of_even hi] at h1

/-- The shift by `i` strings is additive on `(T 0)' ∩ T k`. -/
theorem shiftBy_add_eq (h : IsAlgebraicJonesTower T e tr) (i : ℕ) {k : ℕ} {x y : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) (hy : y ∈ relativeCommutant (T 0) (T k)) :
    shiftBy T e tr i (x + y) = shiftBy T e tr i x + shiftBy T e tr i y := by
  unfold shiftBy
  generalize i / 2 = a
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, shift_add h (iterate_shift_mem_zero h a hx) (iterate_shift_mem_zero h a hy)]

/-- The shift by `i` strings commutes with multiplication by scalars on `(T 0)' ∩ T k`. -/
theorem shiftBy_smul (h : IsAlgebraicJonesTower T e tr) (i : ℕ) {k : ℕ} (c : ℂ) {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    shiftBy T e tr i (c • x) = c • shiftBy T e tr i x := by
  unfold shiftBy
  generalize i / 2 = a
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, shift_smul h c (iterate_shift_mem_zero h a hx)]

/-- The shift by `i` strings is multiplicative on `(T 0)' ∩ T k`. -/
theorem shiftBy_mul (h : IsAlgebraicJonesTower T e tr) (i : ℕ) {k : ℕ} {x y : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) (hy : y ∈ relativeCommutant (T 0) (T k)) :
    shiftBy T e tr i (x * y) = shiftBy T e tr i x * shiftBy T e tr i y := by
  unfold shiftBy
  generalize i / 2 = a
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, shift_mul h (iterate_shift_mem_zero h a hx) (iterate_shift_mem_zero h a hy)]

/-- The shift by `i` strings fixes `1`. -/
theorem shiftBy_one (h : IsAlgebraicJonesTower T e tr) (i : ℕ) :
    shiftBy T e tr i (1 : B) = 1 :=
  Function.iterate_fixed (shift_one h) (i / 2)

/-- The shift by `i` strings commutes with the adjoint on `(T 0)' ∩ T k`. -/
theorem shiftBy_star (h : IsAlgebraicJonesTower T e tr) (i : ℕ) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    shiftBy T e tr i (star x) = star (shiftBy T e tr i x) := by
  unfold shiftBy
  generalize i / 2 = a
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, shift_star h (iterate_shift_mem_zero h a hx)]

/-- The shift by an even number `i` of strings maps the Jones projection `e j`, `1 ≤ j`, to
`e (j + i)`. -/
theorem shiftBy_e (h : IsAlgebraicJonesTower T e tr) {i j : ℕ} (hi : Even i) (hj : 1 ≤ j) :
    shiftBy T e tr i (e j) = e (j + i) := by
  obtain ⟨a, rfl⟩ := hi
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show a + 1 + (a + 1) = a + a + 2 by ring, shiftBy_add_two, ih,
      shift_e h (Nat.le_add_right_of_le hj)]
    rfl

/-- The shift by an even number `i` of strings maps the ascending word of length `n` from `e j`
to the one from `e (j + i)`. -/
theorem shiftBy_up (h : IsAlgebraicJonesTower T e tr) {i j : ℕ} (hi : Even i) (hj : 1 ≤ j)
    (n : ℕ) : shiftBy T e tr i (up e j n) = up e (j + i) n := by
  induction n generalizing j with
  | zero => exact shiftBy_one h i
  | succ n ih =>
    show shiftBy T e tr i (e j * up e (j + 1) n) = e (j + i) * up e (j + i + 1) n
    rw [shiftBy_mul h i (k := j + 1 + n) (e_mem_relativeCommutant h hj (Nat.le_add_right _ n))
        (up_mem_relativeCommutant h (Nat.le_add_left 1 j) n le_rfl),
      shiftBy_e h hi hj, ih (Nat.le_add_left 1 j), Nat.add_right_comm j 1 i]

/-- The shift by an even number `i` of strings maps the descending word of length `n` down to
`e j` to the one down to `e (j + i)`. -/
theorem shiftBy_down (h : IsAlgebraicJonesTower T e tr) {i j : ℕ} (hi : Even i) (hj : 1 ≤ j)
    (n : ℕ) : shiftBy T e tr i (down e j n) = down e (j + i) n := by
  induction n generalizing j with
  | zero => exact shiftBy_one h i
  | succ n ih =>
    show shiftBy T e tr i (down e (j + 1) n * e j) = down e (j + i + 1) n * e (j + i)
    rw [shiftBy_mul h i (k := j + 1 + n)
        (down_mem_relativeCommutant h (Nat.le_add_left 1 j) n le_rfl)
        (e_mem_relativeCommutant h hj (Nat.le_add_right _ n)),
      shiftBy_e h hi hj, ih (Nat.le_add_left 1 j), Nat.add_right_comm j 1 i]

/-- The shift by an even number `i` of strings maps `pad e c m` to `pad e (c + i) m`. -/
private theorem shiftBy_pad (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : Even i) (c m : ℕ) :
    shiftBy T e tr i (pad e c m) = pad e (c + i) m := by
  induction m generalizing c with
  | zero => exact shiftBy_one h i
  | succ m ih =>
    show shiftBy T e tr i (e (c + 1) * pad e (c + 2) m) = e (c + i + 1) * pad e (c + i + 2) m
    rw [shiftBy_mul h i (k := c + 2 + 2 * m)
        (e_mem_relativeCommutant h (Nat.le_add_left 1 c) (Nat.le_add_right _ (2 * m)))
        (pad_mem_relativeCommutant h (c + 2) m le_rfl),
      shiftBy_e h hi (Nat.le_add_left 1 c), ih, Nat.add_right_comm c 1 i,
      Nat.add_right_comm c 2 i]

/-- The shift by an even number `i` of strings maps the completion of `c` strings to `N` strings
to the completion of `c + i` strings to `N + i` strings. -/
theorem shiftBy_padTo (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : Even i) (c N : ℕ) :
    shiftBy T e tr i (padTo e c N) = padTo e (c + i) (N + i) := by
  unfold padTo
  rw [shiftBy_pad h hi, Nat.add_sub_add_right]

/-- The ascending word from `e (p + 1)` intertwines the shifts by `p` and by `p + 2` of an
element of `(T 0)' ∩ T k`. -/
theorem shiftBy_mul_up (h : IsAlgebraicJonesTower T e tr) {p k : ℕ} (hp : Even p) {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    shiftBy T e tr (p + 2) x * up e (p + 1) (k + 1) =
      up e (p + 1) (k + 1) * shiftBy T e tr p x := by
  have hu : up e 1 (k + 1) ∈ relativeCommutant (T 0) (T (k + 2)) :=
    up_mem_relativeCommutant h le_rfl (k + 1) (Nat.add_comm 1 (k + 1)).le
  have hs : shift T e tr x ∈ relativeCommutant (T 0) (T (k + 2)) :=
    mem_relativeCommutant_of_le (h.mono_le (Nat.zero_le 2)) le_rfl (shift_mem h hx)
  have hx' : x ∈ relativeCommutant (T 0) (T (k + 2)) :=
    mem_relativeCommutant_of_le le_rfl (h.mono_le (Nat.le_add_right k 2)) hx
  have key := congrArg (shiftBy T e tr p) (shift_mul_up h hx)
  rwa [shiftBy_mul h p hs hu, shiftBy_mul h p hu hx', shiftBy_up h hp le_rfl, ← shiftBy_two_add,
    Nat.add_comm 1 p] at key

/-- The descending word down to `e (p + 1)` intertwines the shifts by `p + 2` and by `p` of an
element of `(T 0)' ∩ T k`. -/
theorem down_mul_shiftBy (h : IsAlgebraicJonesTower T e tr) {p k : ℕ} (hp : Even p) {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    down e (p + 1) (k + 1) * shiftBy T e tr (p + 2) x =
      shiftBy T e tr p x * down e (p + 1) (k + 1) := by
  have hd : down e 1 (k + 1) ∈ relativeCommutant (T 0) (T (k + 2)) :=
    down_mem_relativeCommutant h le_rfl (k + 1) (Nat.add_comm 1 (k + 1)).le
  have hs : shift T e tr x ∈ relativeCommutant (T 0) (T (k + 2)) :=
    mem_relativeCommutant_of_le (h.mono_le (Nat.zero_le 2)) le_rfl (shift_mem h hx)
  have hx' : x ∈ relativeCommutant (T 0) (T (k + 2)) :=
    mem_relativeCommutant_of_le le_rfl (h.mono_le (Nat.le_add_right k 2)) hx
  have key := congrArg (shiftBy T e tr p) (down_mul_shift h hx)
  rwa [shiftBy_mul h p hd hs, shiftBy_mul h p hx' hd, shiftBy_down h hp le_rfl,
    ← shiftBy_two_add, Nat.add_comm 1 p] at key

end Tower

end Subfactor
