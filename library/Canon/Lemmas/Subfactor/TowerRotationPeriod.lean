import Canon.Lemmas.Subfactor.TowerRotation

/-!
# The rotation of `(T 0)' ∩ T k` has period `k`

The level `T k` of a Jones tower is spanned by the products
`θ (y 1, …, y k) = y 1 * v 1 * y 2 * v 2 * ⋯ * v (k - 1) * y k` with `y i` in `T 1` and
`v j = e j * ⋯ * e 1`. The rotation `rot` of `(T 0)' ∩ T k` by two strings satisfies
`tr (rot x * θ (y 1, …, y k)) = tr (x * θ (y 2, …, y k, y 1))`, so its `k`-th power is the
identity.

## Main results

* `Subfactor.Tower.rot_iterate`: `rot^[k] x = x` for `x` in `(T 0)' ∩ T k`.
-/

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The product `y 1 * v 1 * y 2 * v 2 * ⋯ * v (k - 1) * y k` with `v j = e j * ⋯ * e 1`, for
the list `[y 1, …, y k]`; the factor `v j` follows the `j`-th element. -/
def theta (e : ℕ → B) : ℕ → List B → B
  | _, [] => 1
  | _, [y] => y
  | j, y :: ys => y * down e 1 j * theta e (j + 1) ys

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- `θ` of a list with one element is that element. -/
theorem theta_singleton (e : ℕ → B) (j : ℕ) (y : B) : theta e j [y] = y := rfl

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- `θ` of a list with at least two elements: the first element, the word `v j`, and `θ` of
the rest with words starting one place higher. -/
theorem theta_cons_cons (e : ℕ → B) (j : ℕ) (y y' : B) (ys : List B) :
    theta e j (y :: y' :: ys) = y * down e 1 j * theta e (j + 1) (y' :: ys) := rfl

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- Appending an element `y` to a list multiplies `θ` by the word `v` of the last place and by
`y`. -/
theorem theta_append_singleton (e : ℕ → B) (y : B) :
    ∀ (ys : List B) (j : ℕ) (y₀ : B),
      theta e j (y₀ :: ys ++ [y]) = theta e j (y₀ :: ys) * down e 1 (j + ys.length) * y
  | [], j, y₀ => by
    simp [theta_cons_cons, theta_singleton]
  | y₁ :: ys, j, y₀ => by
    rw [List.cons_append, List.cons_append, theta_cons_cons, ← List.cons_append,
      theta_append_singleton e y ys (j + 1) y₁, theta_cons_cons, List.length_cons]
    simp only [mul_assoc, Nat.add_right_comm j 1, Nat.add_assoc]

/-- `θ` of a list of `n + 1` elements of `T 1`, with words starting at `v j`, lies in
`T (j + n)`. -/
theorem theta_cons_mem (h : IsAlgebraicJonesTower T e tr) :
    ∀ (ys : List B) {j : ℕ} (_ : 1 ≤ j) (y₀ : B), (∀ z ∈ y₀ :: ys, z ∈ T 1) →
      theta e j (y₀ :: ys) ∈ T (j + ys.length)
  | [], j, hj, y₀, hy => by
    rw [theta_singleton]
    exact h.mono_le (by simp; omega) (hy y₀ (List.mem_cons_self ..))
  | y₁ :: ys, j, hj, y₀, hy => by
    rw [theta_cons_cons]
    have h1 : y₀ ∈ T (j + (y₁ :: ys).length) :=
      h.mono_le (by simp; omega) (hy y₀ (List.mem_cons_self ..))
    have h2 : down e 1 j ∈ T (j + (y₁ :: ys).length) :=
      h.mono_le (by simp; omega) (down_mem h le_rfl j)
    have h3 : theta e (j + 1) (y₁ :: ys) ∈ T (j + (y₁ :: ys).length) :=
      h.mono_le (by simp; omega)
        (theta_cons_mem h ys (j := j + 1) (by omega) y₁ fun z hz =>
          hy z (List.mem_cons_of_mem _ hz))
    exact mul_mem (mul_mem h1 h2) h3

/-- The word `v M = e M * ⋯ * e 1` passes an element `z` of `T 1` followed by the shorter word
`v (i + 2)` at the cost of the Markov constant:
`v M * z * v (i + 2) = τ • v i * z * v M`. -/
theorem down_mul_mul_down (h : IsAlgebraicJonesTower T e tr) {i M : ℕ} (hM : i + 2 ≤ M) {z : B}
    (hz : z ∈ T 1) :
    down e 1 M * z * down e 1 (i + 2) = tr (e 1) • (down e 1 i * z * down e 1 M) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hM
  have hw : down e 1 i * z ∈ T (i + 1) :=
    mul_mem (h.mono_le (by omega) (down_mem h le_rfl i)) (h.mono_le (by omega) hz)
  have hc : cexp T tr (i + 1) (down e 1 (i + 1) * z) = tr (e 1) • (down e 1 i * z) := by
    have := cexp_mul_e_mul h (k := i) (one_mem (T (i + 1))) hw
    rw [one_mul, one_mul, ← mul_assoc] at this
    rw [down_succ_right, Nat.add_comm 1 i]
    exact this
  have hcomm : down e (1 + (i + 2)) n * (down e 1 i * z) =
      down e 1 i * z * down e (1 + (i + 2)) n :=
    down_mul_comm_of_mem h (j := i + 2) (by omega) n (h.mono_le (by omega) hw)
  have hmid : e (i + 2) * (down e 1 (i + 1) * z) * e (i + 2) =
      tr (e 1) • (down e 1 i * z * e (i + 2)) := by
    rw [e_mul_mul_e_eq_cexp h (k := i + 1)
      (mul_mem (h.mono_le (by omega) (down_mem h le_rfl (i + 1))) (h.mono_le (by omega) hz)),
      hc, smul_mul_assoc]
  have hd : down e 1 (i + 2) = e (i + 2) * down e 1 (i + 1) := by
    rw [down_succ_right, Nat.add_comm 1 (i + 1)]
  calc down e 1 (i + 2 + n) * z * down e 1 (i + 2)
      = down e (1 + (i + 2)) n *
          (e (i + 2) * (down e 1 (i + 1) * z) * e (i + 2)) * down e 1 (i + 1) := by
        rw [down_add, hd]; simp only [mul_assoc]
    _ = tr (e 1) • (down e (1 + (i + 2)) n * (down e 1 i * z) * down e 1 (i + 2)) := by
        rw [hmid, hd]; simp only [mul_assoc, mul_smul_comm, smul_mul_assoc]
    _ = tr (e 1) • (down e 1 i * z * down e 1 (i + 2 + n)) := by
        rw [hcomm, down_add e 1 (i + 2) n]; simp only [mul_assoc]

/-- The word `v M` on both sides of `θ` with words starting at `v (i + 2)` lowers the words of
`θ` by one place, at the cost of a power of the Markov constant. -/
theorem down_mul_theta_mul_down (h : IsAlgebraicJonesTower T e tr) :
    ∀ (zs : List B) (i : ℕ) (z₀ : B), (∀ z ∈ z₀ :: zs, z ∈ T 1) →
      down e 1 (i + 2 + zs.length) * theta e (i + 2) (z₀ :: zs) * down e 1 (i + 2 + zs.length) =
        tr (e 1) ^ (zs.length + 1) •
          (down e 1 i * theta e (i + 1) (z₀ :: zs) * down e 1 (i + 2 + zs.length))
  | [], i, z₀, hz => by
    simpa [theta_singleton] using
      down_mul_mul_down h (i := i) (M := i + 2) le_rfl (hz z₀ (List.mem_cons_self ..))
  | z₁ :: zs, i, z₀, hz => by
    have ih := down_mul_theta_mul_down h zs (i + 1) z₁ fun z hz' =>
      hz z (List.mem_cons_of_mem _ hz')
    have hM : i + 1 + 2 + zs.length = i + 2 + (z₁ :: zs).length := by
      rw [List.length_cons]; omega
    rw [hM] at ih
    have h2 := down_mul_mul_down h (i := i) (M := i + 2 + (z₁ :: zs).length) (by omega)
      (hz z₀ (List.mem_cons_self ..))
    calc down e 1 (i + 2 + (z₁ :: zs).length) * theta e (i + 2) (z₀ :: z₁ :: zs) *
          down e 1 (i + 2 + (z₁ :: zs).length)
        = down e 1 (i + 2 + (z₁ :: zs).length) * z₀ * down e 1 (i + 2) *
            theta e (i + 1 + 2) (z₁ :: zs) * down e 1 (i + 2 + (z₁ :: zs).length) := by
          rw [theta_cons_cons]; simp only [mul_assoc]
      _ = tr (e 1) • (down e 1 i * z₀ * (down e 1 (i + 2 + (z₁ :: zs).length) *
            theta e (i + 1 + 2) (z₁ :: zs) * down e 1 (i + 2 + (z₁ :: zs).length))) := by
          rw [h2]; simp only [mul_assoc, smul_mul_assoc]
      _ = tr (e 1) ^ ((z₁ :: zs).length + 1) •
            (down e 1 i * theta e (i + 1) (z₀ :: z₁ :: zs) *
              down e 1 (i + 2 + (z₁ :: zs).length)) := by
          rw [ih, theta_cons_cons, List.length_cons, pow_succ' _ (zs.length + 1), mul_smul]
          simp only [mul_assoc, mul_smul_comm]

/-- For `k ≥ 1` the level `T (k + 1)` is spanned by the products `t * v k * w` with `t` in `T k`
and `w` in `T 1`, where `v k = e k * ⋯ * e 1`. -/
theorem span_mul_down_mul (h : IsAlgebraicJonesTower T e tr) {k : ℕ} (hk : 1 ≤ k) :
    Submodule.span ℂ {z : B | ∃ t ∈ T k, ∃ w ∈ T 1, z = t * down e 1 k * w} =
      (T (k + 1)).toSubalgebra.toSubmodule := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hd : down e 1 1 = e 1 := by simp [down]
    rw [hd]
    exact h.span_eq 0
  | succ k hk ih =>
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨t, ht, w, hw, rfl⟩
      change t * down e 1 (k + 1) * w ∈ T (k + 1 + 1)
      exact mul_mem (mul_mem (h.mono_le (by omega) ht)
        (h.mono_le (by omega) (down_mem h le_rfl (k + 1)))) (h.mono_le (by omega) hw)
    · rw [← h.span_eq k, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hy' : y ∈ Submodule.span ℂ {z : B | ∃ t ∈ T k, ∃ w ∈ T 1, z = t * down e 1 k * w} := by
        rw [ih]
        exact hy
      have hle : Submodule.span ℂ {z : B | ∃ t ∈ T k, ∃ w ∈ T 1, z = t * down e 1 k * w} ≤
          (Submodule.span ℂ {z : B | ∃ t ∈ T (k + 1), ∃ w ∈ T 1,
            z = t * down e 1 (k + 1) * w}).comap (LinearMap.mulLeft ℂ (x * e (k + 1))) := by
        rw [Submodule.span_le]
        rintro _ ⟨t, ht, w, hw, rfl⟩
        refine Submodule.subset_span ⟨x * t, mul_mem hx (h.mono k ht), w, hw, ?_⟩
        rw [LinearMap.mulLeft_apply, down_succ_right, Nat.add_comm 1 k]
        simp only [mul_assoc]
        rw [← mul_assoc (e (k + 1)) t, h.e_commute k ht]
        simp only [mul_assoc]
      exact hle hy'

/-- The level `T k` is spanned by the products `θ (y 1, …, y k)` with `y i` in `T 1`. -/
theorem span_theta (h : IsAlgebraicJonesTower T e tr) {k : ℕ} (hk : 1 ≤ k) :
    Submodule.span ℂ {z : B | ∃ ys : List B, ys.length = k ∧ (∀ y ∈ ys, y ∈ T 1) ∧
      z = theta e 1 ys} = (T k).toSubalgebra.toSubmodule := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨ys, hlen, hys, rfl⟩
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hlen
      exact hys y (List.mem_singleton_self y)
    · intro y hy
      exact Submodule.subset_span ⟨[y], rfl, fun z hz => by rwa [List.mem_singleton.1 hz], rfl⟩
  | succ k hk ih =>
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨ys, hlen, hys, rfl⟩
      obtain ⟨y₀, ys, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      have hmem := theta_cons_mem h ys (j := 1) le_rfl y₀ hys
      have hl : ys.length = k := by simpa using hlen
      rw [hl, Nat.add_comm 1 k] at hmem
      exact hmem
    · rw [← span_mul_down_mul h hk, Submodule.span_le]
      rintro _ ⟨t, ht, w, hw, rfl⟩
      have ht' : t ∈ Submodule.span ℂ {z : B | ∃ ys : List B, ys.length = k ∧
          (∀ y ∈ ys, y ∈ T 1) ∧ z = theta e 1 ys} := by
        rw [ih]
        exact ht
      have hle : Submodule.span ℂ {z : B | ∃ ys : List B, ys.length = k ∧
          (∀ y ∈ ys, y ∈ T 1) ∧ z = theta e 1 ys} ≤
          (Submodule.span ℂ {z : B | ∃ ys : List B, ys.length = k + 1 ∧
            (∀ y ∈ ys, y ∈ T 1) ∧ z = theta e 1 ys}).comap
              (LinearMap.mulRight ℂ (down e 1 k * w)) := by
        rw [Submodule.span_le]
        rintro _ ⟨ys, hlen, hys, rfl⟩
        obtain ⟨y₀, ys, rfl⟩ := List.exists_cons_of_length_eq_add_one
          (show ys.length = (k - 1) + 1 by omega)
        have hl : ys.length = k - 1 := by
          rw [List.length_cons] at hlen
          omega
        refine Submodule.subset_span ⟨y₀ :: ys ++ [w], by simp [hl]; omega, ?_, ?_⟩
        · intro z hz
          rcases List.mem_append.1 hz with hz | hz
          · exact hys z hz
          · rwa [List.mem_singleton.1 hz]
        · rw [LinearMap.mulRight_apply, theta_append_singleton, hl,
            show 1 + (k - 1) = k by omega, mul_assoc]
      have := hle ht'
      rwa [Submodule.mem_comap, LinearMap.mulRight_apply, ← mul_assoc] at this

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- The word with one letter. -/
theorem down_one (e : ℕ → B) (i : ℕ) : down e i 1 = e i := by
  simp [down]

/-- The trace of the rotation of `x` against an element `Y` of `T K`, in terms of dual bases:
`tr (rot x * Y) = τ⁻ᴷ * ∑ j, tr (a j * x * v * b j * Y * v)` with `v = e K * ⋯ * e 1`. -/
theorem tr_rot_mul (h : IsAlgebraicJonesTower T e tr) {n : ℕ} {a b : Fin n → B}
    (hab : IsBasisPair T e a b) {K : ℕ} (hK : 1 ≤ K) {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T K)) {Y : B} (hY : Y ∈ T K) :
    tr (rot T e tr K x * Y) =
      (tr (e 1))⁻¹ ^ K * ∑ j, tr (a j * x * down e 1 K * b j * Y * down e 1 K) := by
  have hxK : x ∈ T (K + 1) := h.mono K (mem_of_mem_relativeCommutant hx)
  have hv : down e 1 K ∈ T (K + 1) := by
    have := down_mem h (le_refl 1) K
    rwa [Nat.add_comm] at this
  rw [rot_eq_sum h hab hK hx, smul_mul_assoc, map_smul, smul_eq_mul, Finset.sum_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have ha : a j ∈ T (K + 1) := h.mono_le (by omega) (hab.1 j)
  have hb : b j ∈ T K := h.mono_le hK (hab.2.1 j)
  have hW : a j * x * down e 1 K * b j * Y ∈ T (K + 1) :=
    mul_mem (mul_mem (mul_mem (mul_mem ha hxK) hv) (h.mono K hb)) (h.mono K hY)
  rw [mul_assoc (cexp T tr K _) (b j) Y,
    tr_cexp_mul h (mul_mem (mul_mem (mul_mem hv ha) hxK) hv) (mul_mem hb hY)]
  have := h.tr_mul_comm (K + 1) (down e 1 K) hv (a j * x * down e 1 K * b j * Y) hW
  simpa only [mul_assoc] using this

/-- The sum over dual bases in `tr_rot_mul` against `θ (y, z₀, …)`: the first factor `y` moves
to the last place, at the cost of a power of the Markov constant. -/
theorem sum_tr_mul_theta (h : IsAlgebraicJonesTower T e tr) {n : ℕ} {a b : Fin n → B}
    (hab : IsBasisPair T e a b) {y z₀ : B} {zs : List B} (hy : y ∈ T 1)
    (hz : ∀ z ∈ z₀ :: zs, z ∈ T 1) {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T (zs.length + 2))) :
    ∑ j, tr (a j * x * down e 1 (zs.length + 2) * b j * theta e 1 (y :: z₀ :: zs) *
        down e 1 (zs.length + 2)) =
      tr (e 1) ^ (zs.length + 2) * tr (x * theta e 1 (z₀ :: zs ++ [y])) := by
  have hxm : x ∈ T (zs.length + 2) := mem_of_mem_relativeCommutant hx
  have hx0 : ∀ c ∈ T 0, c * x = x * c := fun c hc => mul_comm_of_mem_relativeCommutant hx hc
  have hv0 : ∀ c ∈ T 0, down e 1 (zs.length + 2) * c = c * down e 1 (zs.length + 2) :=
    fun c hc => down_mul_comm_of_mem h (j := 0) le_rfl (zs.length + 2) hc
  have hRm : theta e 2 (z₀ :: zs) ∈ T (zs.length + 2) := by
    have := theta_cons_mem h zs (j := 2) (by norm_num) z₀ hz
    rwa [Nat.add_comm] at this
  have hWm : theta e 1 (z₀ :: zs) ∈ T (zs.length + 1) := by
    have := theta_cons_mem h zs (j := 1) le_rfl z₀ hz
    rwa [Nat.add_comm] at this
  have hum : down e 1 (zs.length + 1) ∈ T (zs.length + 2) := by
    have := down_mem h (le_refl 1) (zs.length + 1)
    rwa [Nat.add_comm] at this
  -- the sum over the dual bases commutes with `y`
  have hA : (∑ j, a j * (x * down e 1 (zs.length + 2)) * b j) * y =
      y * ∑ j, a j * (x * down e 1 (zs.length + 2)) * b j :=
    hab.sum_mul_mul_comm h (fun c hc => by
      rw [mul_assoc, hv0 c hc, ← mul_assoc, ← hx0 c hc, mul_assoc]) hy
  -- the word `v` turns `b j * e 1` into the conditional expectation of `b j`
  have hB : ∀ j, down e 1 (zs.length + 2) * b j * e 1 =
      cexp T tr 0 (b j) * down e 1 (zs.length + 2) := by
    intro j
    have hc : cexp T tr 0 (b j) ∈ T 0 := cexp_mem T tr 0 (b j)
    have hd : down e 1 (zs.length + 2) = down e 2 (zs.length + 1) * e 1 := by
      rw [show zs.length + 2 = 1 + (zs.length + 1) by omega, down_add, down_one]
    have he : e 1 * b j * e 1 = cexp T tr 0 (b j) * e 1 :=
      e_mul_mul_e_eq_cexp h (k := 0) (hab.2.1 j)
    rw [← hv0 _ hc]
    nth_rewrite 1 [hd]
    rw [mul_assoc, mul_assoc, ← mul_assoc (e 1), he, ← h.e_commute 0 hc, ← mul_assoc, ← hd]
  -- the word `v` on both sides of `θ`
  have hC : down e 1 (zs.length + 2) * theta e 2 (z₀ :: zs) * down e 1 (zs.length + 2) =
      tr (e 1) ^ (zs.length + 1) • (theta e 1 (z₀ :: zs) * down e 1 (zs.length + 2)) := by
    have := down_mul_theta_mul_down h zs 0 z₀ hz
    simp only [Nat.zero_add] at this
    rw [Nat.add_comm 2 zs.length] at this
    rw [this]
    simp [down]
  have h1 : ∑ j, a j * x * down e 1 (zs.length + 2) * b j * theta e 1 (y :: z₀ :: zs) *
      down e 1 (zs.length + 2) =
      tr (e 1) ^ (zs.length + 1) •
        (y * x * theta e 1 (z₀ :: zs) * down e 1 (zs.length + 2)) := by
    calc ∑ j, a j * x * down e 1 (zs.length + 2) * b j * theta e 1 (y :: z₀ :: zs) *
          down e 1 (zs.length + 2)
        = (∑ j, a j * (x * down e 1 (zs.length + 2)) * b j) * y *
            (e 1 * theta e 2 (z₀ :: zs) * down e 1 (zs.length + 2)) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [theta_cons_cons, down_one]
          simp only [mul_assoc]
      _ = ∑ j, y * (a j * (x * (down e 1 (zs.length + 2) * b j * e 1))) *
            (theta e 2 (z₀ :: zs) * down e 1 (zs.length + 2)) := by
          rw [hA, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [mul_assoc]
      _ = y * ((∑ j, a j * cexp T tr 0 (b j * 1)) * x) *
            (down e 1 (zs.length + 2) * theta e 2 (z₀ :: zs) * down e 1 (zs.length + 2)) := by
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hB j, mul_one, ← mul_assoc x, ← hx0 _ (cexp_mem T tr 0 (b j))]
          simp only [mul_assoc]
      _ = tr (e 1) ^ (zs.length + 1) •
            (y * x * theta e 1 (z₀ :: zs) * down e 1 (zs.length + 2)) := by
          rw [hab.sum_mul_cexp h (one_mem (T 1)), one_mul, hC]
          simp only [mul_assoc, mul_smul_comm]
  have hyxW : y * x * theta e 1 (z₀ :: zs) ∈ T (zs.length + 2) :=
    mul_mem (mul_mem (h.mono_le (by omega) hy) hxm) (h.mono _ hWm)
  have hd2 : down e 1 (zs.length + 2) = e (zs.length + 1 + 1) * down e 1 (zs.length + 1) := by
    rw [show zs.length + 2 = zs.length + 1 + 1 from rfl, down_succ_right, Nat.add_comm 1]
  rw [← map_sum, h1, map_smul, smul_eq_mul, pow_succ (tr (e 1)) (zs.length + 1),
    mul_assoc (tr (e 1) ^ (zs.length + 1))]
  congr 1
  calc tr (y * x * theta e 1 (z₀ :: zs) * down e 1 (zs.length + 2))
      = tr (y * x * theta e 1 (z₀ :: zs) * e (zs.length + 1 + 1) * down e 1 (zs.length + 1)) := by
        rw [hd2]; simp only [mul_assoc]
    _ = tr (down e 1 (zs.length + 1) * (y * x * theta e 1 (z₀ :: zs)) *
          e (zs.length + 1 + 1)) := by
        rw [h.tr_mul_comm (zs.length + 3) _
          (mul_mem (h.mono _ hyxW) (h.e_mem (zs.length + 1))) _ (h.mono _ hum)]
        simp only [mul_assoc]
    _ = tr (e 1) * tr (down e 1 (zs.length + 1) * y * (x * theta e 1 (z₀ :: zs))) := by
        rw [h.markov (zs.length + 1) _ (mul_mem hum hyxW)]
        simp only [mul_assoc]
    _ = tr (e 1) * tr (x * theta e 1 (z₀ :: zs ++ [y])) := by
        rw [h.tr_mul_comm (zs.length + 2) _ (mul_mem hum (h.mono_le (by omega) hy)) _
          (mul_mem hxm (h.mono _ hWm)), theta_append_singleton, Nat.add_comm 1 zs.length]
        simp only [mul_assoc]

/-- The rotation moves the first factor of `θ` to the last place. -/
theorem tr_rot_mul_theta (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T (k + 1))) {y : B} (hy : y ∈ T 1) {ys : List B}
    (hys : ys.length = k) (hys1 : ∀ z ∈ ys, z ∈ T 1) :
    tr (rot T e tr (k + 1) x * theta e 1 (y :: ys)) = tr (x * theta e 1 (ys ++ [y])) := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPair h
  subst hys
  cases ys with
  | nil =>
    have hxm : x ∈ T 1 := mem_of_mem_relativeCommutant hx
    have hsum : ∑ j, a j * x * e 1 * b j * y * e 1 = y * x * e 1 := by
      calc ∑ j, a j * x * e 1 * b j * y * e 1
          = ∑ j, a j * cexp T tr 0 (b j * y) * (x * e 1) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have he := e_mul_mul_e_eq_cexp h (k := 0) (mul_mem (hab.2.1 j) hy)
            have hc := cexp_mem T tr 0 (b j * y)
            calc a j * x * e 1 * b j * y * e 1
                = a j * x * (e (0 + 1) * (b j * y) * e (0 + 1)) := by simp only [mul_assoc]
              _ = a j * cexp T tr 0 (b j * y) * (x * e 1) := by
                rw [he, mul_assoc (a j), ← mul_assoc x,
                  ← mul_comm_of_mem_relativeCommutant hx hc]
                simp only [mul_assoc]
        _ = y * x * e 1 := by
            rw [← Finset.sum_mul, hab.sum_mul_cexp h hy, mul_assoc]
    simp only [List.length_nil, Nat.zero_add, List.nil_append] at hx ⊢
    rw [tr_rot_mul h hab le_rfl hx (show theta e 1 [y] ∈ T 1 from hy)]
    simp only [pow_one, theta_singleton, down_one]
    rw [← map_sum, hsum, h.markov 0 _ (mul_mem hy hxm), h.tr_mul_comm 1 y hy x hxm, ← mul_assoc,
      inv_mul_cancel₀ h.tau_ne_zero, one_mul]
  | cons z₀ zs =>
    have hY : theta e 1 (y :: z₀ :: zs) ∈ T ((z₀ :: zs).length + 1) := by
      have := theta_cons_mem h (z₀ :: zs) (j := 1) le_rfl y (by
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hy
        · exact hys1 z hz)
      rwa [Nat.add_comm] at this
    rw [tr_rot_mul h hab (by omega) hx hY]
    have hsum := sum_tr_mul_theta h hab hy hys1 (x := x) hx
    rw [List.length_cons, hsum, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h.tau_ne_zero, one_pow,
      one_mul]

/-- The rotation of `(T 0)' ∩ T k` by two strings has period `k`. -/
theorem rot_iterate (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) : (rot T e tr k)^[k] x = x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rfl
  have hmem : ∀ m, (rot T e tr k)^[m] x ∈ relativeCommutant (T 0) (T k) := by
    intro m
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact rot_mem h ih
  -- `m` rotations turn the list of factors of `θ` by `m` places
  have key : ∀ m, ∀ l : List B, l.length = k → (∀ z ∈ l, z ∈ T 1) →
      tr ((rot T e tr k)^[m] x * theta e 1 l) = tr (x * theta e 1 (l.rotate m)) := by
    intro m
    induction m with
    | zero =>
      intro l _ _
      rw [Function.iterate_zero_apply, List.rotate_zero]
    | succ m ih =>
      intro l hl hl1
      obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_length_eq_add_one
        (show l.length = (k - 1) + 1 by omega)
      have hys : ys.length = k - 1 := by
        rw [List.length_cons] at hl
        omega
      have hxm : (rot T e tr k)^[m] x ∈ relativeCommutant (T 0) (T (k - 1 + 1)) := by
        rw [Nat.sub_add_cancel hk]
        exact hmem m
      have hstep := tr_rot_mul_theta h hxm (hl1 y (List.mem_cons_self ..)) hys
        fun z hz => hl1 z (List.mem_cons_of_mem _ hz)
      rw [Nat.sub_add_cancel hk] at hstep
      rw [Function.iterate_succ_apply', hstep, List.rotate_cons_succ]
      refine ih (ys ++ [y]) (by rw [List.length_append, hys, List.length_singleton]; omega) ?_
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hl1 z (List.mem_cons_of_mem _ hz)
      · rw [List.mem_singleton.1 hz]
        exact hl1 y (List.mem_cons_self ..)
  have hall : ∀ z ∈ T k, tr ((rot T e tr k)^[k] x * z) = tr (x * z) := by
    intro z hz
    have hz' : z ∈ Submodule.span ℂ {z : B | ∃ ys : List B, ys.length = k ∧
        (∀ y ∈ ys, y ∈ T 1) ∧ z = theta e 1 ys} := by
      rw [span_theta h hk]
      exact hz
    have hle : Submodule.span ℂ {z : B | ∃ ys : List B, ys.length = k ∧
        (∀ y ∈ ys, y ∈ T 1) ∧ z = theta e 1 ys} ≤
        LinearMap.ker (tr ∘ₗ LinearMap.mulLeft ℂ ((rot T e tr k)^[k] x) -
          tr ∘ₗ LinearMap.mulLeft ℂ x) := by
      rw [Submodule.span_le]
      rintro _ ⟨l, hl, hl1, rfl⟩
      have hrot : l.rotate k = l := by rw [← hl, List.rotate_length]
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, key k l hl hl1,
        hrot, sub_self]
    have h0 := hle hz'
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, sub_eq_zero] at h0
    exact h0
  exact h.eq_of_tr_mul_eq (mem_of_mem_relativeCommutant (hmem k))
    (mem_of_mem_relativeCommutant hx) hall

end Tower

end Subfactor
