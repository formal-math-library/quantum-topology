import Canon.Lemmas.Subfactor.TowerFormulas

/-!
# The conditional expectation onto the commutant of `T 1`, and extremality

For dual bases `a`, `b` of `T 1` over `T 0` in a Jones tower, the map
`x ↦ τ • ∑ j, a j * x * b j` sends `(T 0)' ∩ T k` into `(T 1)' ∩ T k`. In the presentation of
the relative commutants it is, up to the factor `δ`, the tangle that closes the first string of
a box around the left behind a new first string. When the tower is extremal at the bottom, that
is `∑ j, a j * y * b j = τ⁻¹ * tr y` for `y` in `(T 0)' ∩ T 1`, this map is the conditional
expectation that preserves the trace.
-/

open PlanarAlgebraB

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {δ : ℝ}
  {incl : ∀ k, Label T k →ₐ[ℂ] Label T (k + 1)} {Φ : Presentation ℂ (Label T) (Label T) incl}

/-- An idempotent-like factor `P` that commutes with `s` and `u` and is absorbed by `Q` drops
out of the product `d * P * (s * P * (u * P * Q))`. -/
private theorem mul_pad_mul_pad_mul_pad {R : Type*} [Monoid R] {d s u P Q : R}
    (hs : P * s = s * P) (hu : P * u = u * P) (hPQ : P * Q = Q) :
    d * P * (s * P * (u * P * Q)) = d * s * u * Q := by
  rw [mul_assoc u P Q, hPQ, mul_assoc s P, ← mul_assoc P u Q, hu, mul_assoc u P Q, hPQ,
    mul_assoc d P, ← mul_assoc P s, hs, mul_assoc s P, ← mul_assoc P u Q, hu, mul_assoc u P Q,
    hPQ]
  simp only [mul_assoc]

/-- The shift of an element `x` of `(T 0)' ∩ T (k + 1)`, between the descending and the
ascending word in `e 2, …, e (k + 2)`, is `τ ^ (k + 1) • (∑ j, a j * x * b j) * e (k + 2)`. -/
private theorem down_mul_shift_mul_up (h : IsAlgebraicJonesTower T e tr) {n : ℕ}
    {a b : Fin n → B} (hab : IsBasisPair T e a b) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T (k + 1))) :
    down e 2 (k + 1) * shift T e tr x * up e 2 (k + 1) =
      tr (e 1) ^ (k + 1) • ((∑ j, a j * x * b j) * e (k + 2)) := by
  have hx1 : x ∈ T (k + 1) := mem_of_mem_relativeCommutant hx
  have d1 : down e 2 (k + 1) * up e 1 (k + 1 + 1) = tr (e 1) ^ (k + 1) • e (k + 2) := by
    have := down_succ_mul_up h (i := 1) le_rfl (k + 1)
    rwa [show 1 + (k + 1) = k + 2 by omega] at this
  have d2 : down e 1 (k + 1 + 1) * up e 2 (k + 1) = tr (e 1) ^ (k + 1) • e (k + 2) := by
    have := down_mul_up_succ h (i := 1) le_rfl (k + 1)
    rwa [show 1 + (k + 1) = k + 2 by omega] at this
  have c3 : e (k + 2) * x = x * e (k + 2) := h.e_commute (k + 1) hx1
  have ee : e (k + 2) * e (k + 2) = e (k + 2) := h.e_mul_self (k + 1)
  have h1 : ∀ j, down e 2 (k + 1) *
      (a j * (up e 1 (k + 1 + 1) * x * down e 1 (k + 1 + 1)) * b j) * up e 2 (k + 1) =
      (tr (e 1) ^ (k + 1) * tr (e 1) ^ (k + 1)) • (a j * x * b j * e (k + 2)) := fun j => by
    have c1 : down e 2 (k + 1) * a j = a j * down e 2 (k + 1) :=
      down_mul_comm_of_mem h (j := 1) le_rfl (k + 1) (hab.1 j)
    have c2 : b j * up e 2 (k + 1) = up e 2 (k + 1) * b j :=
      (up_mul_comm_of_mem h (j := 1) le_rfl (k + 1) (hab.2.1 j)).symm
    have c4 : e (k + 2) * b j = b j * e (k + 2) :=
      h.e_commute (k + 1) (h.mono_le (Nat.le_add_left 1 k) (hab.2.1 j))
    calc down e 2 (k + 1) * (a j * (up e 1 (k + 1 + 1) * x * down e 1 (k + 1 + 1)) * b j) *
          up e 2 (k + 1)
        = down e 2 (k + 1) * a j * up e 1 (k + 1 + 1) * x * down e 1 (k + 1 + 1) *
            (b j * up e 2 (k + 1)) := by simp only [mul_assoc]
      _ = a j * (down e 2 (k + 1) * up e 1 (k + 1 + 1)) * x *
            (down e 1 (k + 1 + 1) * up e 2 (k + 1)) * b j := by
          rw [c1, c2]
          simp only [mul_assoc]
      _ = (tr (e 1) ^ (k + 1) * tr (e 1) ^ (k + 1)) •
            (a j * (e (k + 2) * x * e (k + 2)) * b j) := by
          rw [d1, d2]
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      _ = (tr (e 1) ^ (k + 1) * tr (e 1) ^ (k + 1)) • (a j * x * b j * e (k + 2)) := by
          rw [c3, mul_assoc x, ee, mul_assoc (a j), mul_assoc x, c4]
          simp only [mul_assoc]
  rw [shift_eq_sum h hab hx, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_congr rfl fun j _ => h1 j, ← Finset.smul_sum, smul_smul, ← Finset.sum_mul]
  congr 1
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h.tau_ne_zero, one_pow, one_mul]

/-- Closing the first string around the left behind a new first string is `δ` times
`x ↦ τ • ∑ j, a j * x * b j`. -/
theorem IsTowerPresentation.toFun_capLeft (hΦ : IsTowerPresentation T e tr δ Φ)
    (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ) (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {n : ℕ}
    {a b : Fin n → B} (hab : IsBasisPair T e a b) {k : ℕ}
    (S : TangleB (Label T) false (k + 1) (k + 1)) :
    (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S.capLeft) : B) =
      (δ : ℂ) • (tr (e 1) •
        ∑ j, a j * (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S) : B) * b j) := by
  rcases S with ⟨w, hw⟩
  have hcup : Valid false (k + 3) [(Slice.cup 1 : Slice (Label T))] (k + 1) :=
    ⟨Nat.le_add_left 3 k, rfl⟩
  have hcap : Valid false (k + 1)
      (Slice.cap 1 :: (w.map (Slice.shift 2) ++ [Slice.cup 1])) (k + 1) :=
    ⟨Nat.le_add_left 1 k, (valid_shift_two hw).append hcup⟩
  have e1 : (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (Quot.mk _ ⟨w, hw⟩))) : B) =
      value T e tr δ (k + 1) (Slice.cap 1 :: (w.map (Slice.shift 2) ++ [Slice.cup 1])) :=
    hΦ (k + 1) _ hcap
  have e2 : (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (Quot.mk _ ⟨w, hw⟩)) : B) =
      value T e tr δ (k + 1) w := hΦ (k + 1) w hw
  rw [e1, e2]
  have hy : value T e tr δ (k + 1) w ∈ relativeCommutant (T 0) (T (k + 1)) :=
    value_mem T e tr δ (k + 1) w
  have hy1 : value T e tr δ (k + 1) w ∈ T (k + 1) := mem_of_mem_relativeCommutant hy
  have ha : ∀ j, a j ∈ T (k + 1) := fun j => h.mono_le (Nat.le_add_left 1 k) (hab.1 j)
  have hb : ∀ j, b j ∈ T (k + 1) := fun j => h.mono_le (Nat.le_add_left 1 k) (hab.2.1 j)
  have hlen : (Slice.cap 1 :: (w.map (Slice.shift 2) ++
      [(Slice.cup 1 : Slice (Label T))])).length = w.length + 2 := by simp
  have hN1 : Even (k + 1 + 2 * (w.length + 2) + (k + 1)) := by
    rw [add_right_comm]
    exact (Even.add_self (k + 1)).add (even_two_mul _)
  have hN3 : Even (k + 1 + 2 * (w.length + 2) + (k + 3)) := by
    rw [add_right_comm]
    exact ((Even.add_self (k + 1)).add even_two).add (even_two_mul _)
  refine value_eq h hcap hN1 (by rw [hlen]) ((T (k + 1)).smul_mem ((T (k + 1)).smul_mem
    (sum_mem fun j _ => mul_mem (mul_mem (ha j) hy1) (hb j)) _) _) ?_
  -- the three parts of the list: the cap, the shifted tangle, the cup
  have hev : eval T e tr δ (k + 1 + 2 * (w.length + 2)) (k + 1)
      (Slice.cap 1 :: (w.map (Slice.shift 2) ++ [Slice.cup 1])) =
      ((δ : ℂ) ^ (k + 1) • (down e 2 (k + 1) * padTo e (k + 3) (k + 1 + 2 * (w.length + 2)))) *
        (eval T e tr δ (k + 1 + 2 * (w.length + 2)) (k + 3) (w.map (Slice.shift 2)) *
          eval T e tr δ (k + 1 + 2 * (w.length + 2)) (k + 3) [Slice.cup 1]) := by
    rw [← eval_append h (valid_shift_two hw) hcup hN3 (by simp; omega)]
    rfl
  have hcupev : eval T e tr δ (k + 1 + 2 * (w.length + 2)) (k + 3)
      [(Slice.cup 1 : Slice (Label T))] =
      ((δ : ℂ) ^ k • (up e 2 (k + 1) * padTo e (k + 3) (k + 1 + 2 * (w.length + 2)))) *
        padTo e (k + 1) (k + 1 + 2 * (w.length + 2)) := rfl
  have hshift : eval T e tr δ (k + 1 + 2 * (w.length + 2)) (k + 3) (w.map (Slice.shift 2)) =
      shift T e tr (value T e tr δ (k + 1) w) *
        padTo e (k + 3) (k + 1 + 2 * (w.length + 2)) :=
    eval_map_shift_eq_value h hδ hτ even_two hw (by omega) hN3 (by omega)
  have hNle : k + 3 ≤ k + 1 + 2 * (w.length + 2) := by omega
  rw [hev, hcupev, hshift]
  generalize value T e tr δ (k + 1) w = y at hy hy1 ⊢
  generalize k + 1 + 2 * (w.length + 2) = N at hN1 hN3 hNle ⊢
  -- the idempotent of the row of `k + 3` strings is absorbed
  have hs3 : shift T e tr y ∈ T (k + 3) := (mem_relativeCommutant_iff.1 (shift_mem h hy)).1
  have hu3 : up e 2 (k + 1) ∈ T (k + 3) :=
    h.mono_le (by omega) (up_mem h (i := 2) (by omega) (k + 1))
  have cPs := padTo_mul_comm_of_mem h (k + 3) N hs3
  have cPu := padTo_mul_comm_of_mem h (k + 3) N hu3
  have PQ : padTo e (k + 3) N * padTo e (k + 1) N = padTo e (k + 1) N :=
    padTo_mul_padTo' h (by omega) hNle
      (by rw [show k + 1 + (k + 3) = 2 * (k + 2) by ring]; exact even_two_mul _) hN1
  have Qe : padTo e (k + 1) N = e (k + 2) * padTo e (k + 3) N :=
    padTo_eq_e_mul e (c := k + 1) (by omega)
  have eQ : e (k + 2) * padTo e (k + 1) N = padTo e (k + 1) N := by
    rw [Qe, ← mul_assoc, h.e_mul_self (k + 1)]
  have hL : ((δ : ℂ) ^ (k + 1) • (down e 2 (k + 1) * padTo e (k + 3) N)) *
      (shift T e tr y * padTo e (k + 3) N *
        (((δ : ℂ) ^ k • (up e 2 (k + 1) * padTo e (k + 3) N)) * padTo e (k + 1) N)) =
      ((δ : ℂ) ^ (k + 1) * (δ : ℂ) ^ k) •
        (down e 2 (k + 1) * shift T e tr y * up e 2 (k + 1) * padTo e (k + 1) N) := by
    rw [← mul_pad_mul_pad_mul_pad cPs cPu PQ (d := down e 2 (k + 1)), smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul]
  rw [hL, down_mul_shift_mul_up h hab hy, smul_mul_assoc, smul_smul, mul_assoc _ (e (k + 2)),
    eQ, smul_mul_assoc, smul_mul_assoc, smul_smul]
  congr 1
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hδ2 : (δ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hδ0
  rw [hτ, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_eq_div_iff (pow_ne_zero _ hδ2) hδ2]
  ring

/-- In a tower that is extremal at the bottom, the trace of `∑ j, a j * u * b j` is `τ⁻¹` times
the trace of `u`, for `u` in `(T 0)' ∩ T (k + 1)`: the conditional expectations onto the lower
levels reduce this to the level `T 1`. -/
private theorem tr_sum_mul_mul (h : IsAlgebraicJonesTower T e tr) {n : ℕ}
    {a b : Fin n → B} (hab : IsBasisPair T e a b)
    (hext : ∀ y ∈ relativeCommutant (T 0) (T 1),
      ∑ j, a j * y * b j = ((tr (e 1))⁻¹ * tr y) • (1 : B)) (k : ℕ) {u : B}
    (hu : u ∈ relativeCommutant (T 0) (T (k + 1))) :
    tr (∑ j, a j * u * b j) = (tr (e 1))⁻¹ * tr u := by
  induction k generalizing u with
  | zero => rw [hext u hu, map_smul, h.tr_one, smul_eq_mul, mul_one]
  | succ k ih =>
    have hu1 : u ∈ T (k + 1 + 1) := mem_of_mem_relativeCommutant hu
    have ha : ∀ j, a j ∈ T (k + 1) := fun j => h.mono_le (Nat.le_add_left 1 k) (hab.1 j)
    have hb : ∀ j, b j ∈ T (k + 1) := fun j => h.mono_le (Nat.le_add_left 1 k) (hab.2.1 j)
    have h1 : ∀ j, tr (a j * u * b j) = tr (a j * cexp T tr (k + 1) u * b j) := fun j => by
      rw [← cexp_mul_left h (ha j) hu1,
        ← cexp_mul_right h (hb j) (mul_mem (h.mono (k + 1) (ha j)) hu1),
        tr_cexp h (mul_mem (mul_mem (h.mono (k + 1) (ha j)) hu1) (h.mono (k + 1) (hb j)))]
    rw [map_sum, Finset.sum_congr rfl fun j _ => h1 j, ← map_sum,
      ih (cexp_mem_relativeCommutant h (Nat.zero_le (k + 1)) hu), tr_cexp h hu1]

/-- In a tower that is extremal at the bottom, `x ↦ τ • ∑ j, a j * x * b j` is the conditional
expectation of `(T 0)' ∩ T k` onto `(T 1)' ∩ T k` that preserves the trace. -/
theorem isTraceExpectation_sum_mul_mul (h : IsAlgebraicJonesTower T e tr) {n : ℕ}
    {a b : Fin n → B} (hab : IsBasisPair T e a b)
    (hext : ∀ y ∈ relativeCommutant (T 0) (T 1),
      ∑ j, a j * y * b j = ((tr (e 1))⁻¹ * tr y) • (1 : B))
    (hc0 : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B)) (k : ℕ) :
    IsTraceExpectation tr (relativeCommutant (T 1) (T k)) (relativeCommutant (T 0) (T k))
      (fun x => tr (e 1) • ∑ j, a j * x * b j) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_,
    fun a ha b hb => h.tr_mul_comm k a (mem_relativeCommutant_iff.1 ha).1 b
      (mem_relativeCommutant_iff.1 hb).1,
    fun y hy hne => h.tr_star_mul_self_pos k y (mem_relativeCommutant_iff.1 hy).1 hne⟩
  · rw [mem_relativeCommutant_iff] at hx ⊢
    exact ⟨hx.1, fun s hs => hx.2 s (h.mono 0 hs)⟩
  rw [mem_relativeCommutant_iff] at hx
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- the centre of `T 0` consists of scalars, which the map fixes
    obtain ⟨c, rfl⟩ := hc0 x (mem_relativeCommutant_iff.2 hx)
    have hfix : tr (e 1) • ∑ j, a j * (c • (1 : B)) * b j = c • (1 : B) := by
      have h1 : ∀ j, a j * (c • (1 : B)) * b j = c • (a j * b j) := fun j => by
        rw [mul_smul_comm, mul_one, smul_mul_assoc]
      rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.smul_sum, smul_comm,
        hab.smul_sum_mul h]
    show tr (e 1) • ∑ j, a j * (c • (1 : B)) * b j ∈ _ ∧ ∀ z ∈ _,
      tr (z * tr (e 1) • ∑ j, a j * (c • (1 : B)) * b j) = _
    rw [hfix]
    refine ⟨mem_relativeCommutant_iff.2 ⟨hx.1, fun s _ => ?_⟩, fun z _ => rfl⟩
    rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have ha : ∀ j, a j ∈ T (k + 1) := fun j => h.mono_le (Nat.le_add_left 1 k) (hab.1 j)
    have hb : ∀ j, b j ∈ T (k + 1) := fun j => h.mono_le (Nat.le_add_left 1 k) (hab.2.1 j)
    have hx0 : ∀ s ∈ T 0, x * s = s * x := fun s hs => (hx.2 s hs).symm
    refine ⟨mem_relativeCommutant_iff.2 ⟨?_, fun s hs => ?_⟩, fun z hz => ?_⟩
    · exact (T (k + 1)).smul_mem
        (sum_mem fun j _ => mul_mem (mul_mem (ha j) hx.1) (hb j)) _
    · rw [mul_smul_comm, smul_mul_assoc, hab.sum_mul_mul_comm h hx0 hs]
    · rw [mem_relativeCommutant_iff] at hz
      have hzx : z * x ∈ relativeCommutant (T 0) (T (k + 1)) :=
        mem_relativeCommutant_iff.2 ⟨mul_mem hz.1 hx.1, fun s hs => by
          rw [← mul_assoc, hz.2 s (h.mono 0 hs), mul_assoc, hx.2 s hs, mul_assoc]⟩
      have h1 : z * ∑ j, a j * x * b j = ∑ j, a j * (z * x) * b j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← hz.2 (a j) (hab.1 j), mul_assoc (a j) z x]
      show tr (z * tr (e 1) • ∑ j, a j * x * b j) = tr (z * x)
      rw [mul_smul_comm, map_smul, h1, tr_sum_mul_mul h hab hext k hzx, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ h.tau_ne_zero, one_mul]

end Tower

end Subfactor
