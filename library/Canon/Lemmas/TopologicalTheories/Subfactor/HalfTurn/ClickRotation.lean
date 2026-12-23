import Canon.Lemmas.SmallIndexSubfactors.Duality.Click

/-!
# A half turn by clicks

At an even level `n = 2 * m` of a standard λ-lattice the clicks `a ↦ click L 1 n (shift a)` and
`click L 0 n`, taken in turn `n` times, make `λ ^ (n choose 2)` times the rotation. Each of them
carries the adjoint of the image back to a multiple of the adjoint. So if a self-adjoint element is
fixed by the rotation then its `m` first turns, half of the rotation, give a self-adjoint element.

## Main definitions

* `FarTopology.Subfactor.turns`: the clicks taken in turn.

## Main results

* `FarTopology.Subfactor.turns_two_mul`: `n` turns of level `n` are the rotation.
* `FarTopology.Subfactor.star_turns_half`: the half turn of a fixed self-adjoint element.
-/

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

variable (L) in
/-- The first `j` of the clicks of level `n` taken in turn, that of the shifted level first. -/
def turns (n : ℕ) (a : 𝔄) : ℕ → 𝔄
  | 0 => a
  | j + 1 => if j % 2 = 0 then click L 1 n (L.shift (turns n a j)) else click L 0 n (turns n a j)

/-- The turns alternate between `A 0 n` and `A 1 (n + 1)`. -/
theorem turns_mem {n : ℕ} {a : 𝔄} (ha : a ∈ L.alg 0 n) :
    ∀ j, turns L n a j ∈ L.alg (j % 2) (j % 2 + n)
  | 0 => by simpa [turns] using ha
  | j + 1 => by
    rw [turns]
    split_ifs with h
    · rw [show (j + 1) % 2 = 1 by omega]
      exact click_mem 1 n _
    · rw [show (j + 1) % 2 = 0 by omega]
      exact click_mem 0 n _

/-- The click commutes with the iterated shift. -/
theorem click_iterate_shift {i k : ℕ} (hk : 1 ≤ k) {y : 𝔄}
    (hy : y ∈ L.alg (i + 1) (i + k + 1)) :
    ∀ j, click L (i + 2 * j) k (L.shift^[j] y) = L.shift^[j] (click L i k y)
  | 0 => rfl
  | j + 1 => by
    have h : L.shift^[j] y ∈ L.alg (i + 2 * j + 1) (i + 2 * j + k + 1) :=
      L.alg_mono _ _ _ _ (by omega) (by omega) ((iterate_shift_mem_iff j).2 hy)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show i + 2 * (j + 1) = i + 2 * j + 2 by omega, click_shift hk h, click_iterate_shift hk hy j]

/-- A word followed by a longer one turned back. -/
theorem asc_succ_eq_smul_mul_star (i s r : ℕ) :
    L.asc i (s + 1) =
      ((L.modulus : ℂ) ^ 2) ^ r • (L.asc i (s + (r + 1)) * star (L.asc (i + s) r)) := by
  have h1 : L.asc (i + s) (r + 1) * star (L.asc (i + s) r) =
      L.asc (i + s) (r + 1) * star (L.asc (i + s) (r + 1)) := by
    rw [asc_succ, star_mul, (L.e_isStarProjection _ (by omega)).isSelfAdjoint.star_eq,
      mul_assoc _ (L.e _) (L.e _ * _), ← mul_assoc (L.e _) (L.e _),
      (L.e_isStarProjection _ (by omega)).isIdempotentElem.eq, mul_assoc]
  rw [asc_add L i s (r + 1), mul_assoc, h1, L.asc_mul_star_asc, mul_smul_comm, smul_smul,
    ← mul_pow, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')), one_pow,
    one_smul, asc_succ]

/-- A family of clicks from `A n (2 n)` down carries the half word along. -/
private theorem mul_halfWord_eq (hst : L.IsStandard) {n : ℕ} {y : ℕ → 𝔄}
    (hmem : y n ∈ L.alg n (2 * n)) (hstep : ∀ i, i < n → y i = click L i n (y (i + 1))) :
    ∀ k i, i + k = n → ∃ X ∈ L.alg (2 * i) (2 * n),
      star (prefixWord L n i) * X = halfWord L 0 n ∧
        y n * halfWord L 0 n =
          ((L.modulus : ℂ) ^ 2) ^ k.choose 2 • (y i * X * halfWord L 0 i) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    obtain rfl : i = n := by omega
    exact ⟨1, one_mem _, by rw [mul_one, prefixWord_self, star_star],
      by rw [Nat.choose_zero_succ, pow_zero, one_smul, mul_one]⟩
  | succ k ih =>
    intro i hi
    obtain ⟨X, hX, hP, hH⟩ := ih (i + 1) (by omega)
    have hy : y (i + 1) ∈ L.alg (i + 1) (i + n + 1) := by
      rcases Nat.lt_or_ge (i + 1) n with h | h
      · rw [hstep _ h]
        exact L.alg_mono _ _ _ _ le_rfl (by omega) (click_mem _ _ _)
      · rw [show i + 1 = n by omega]
        exact L.alg_mono _ _ _ _ le_rfl (by omega) hmem
    have hclick : y (i + 1) * L.asc i n = y i * L.e (i + n) := by
      rw [hstep i (by omega), click_mul_e (by omega) hy]
    have hback : y (i + 1) * L.asc i (i + 1) =
        ((L.modulus : ℂ) ^ 2) ^ k • (y i * star (L.asc (2 * i) (n - i))) := by
      rw [asc_succ_eq_smul_mul_star i i k, show i + (k + 1) = n by omega, mul_smul_comm,
        ← mul_assoc, hclick, show i + i = 2 * i by omega, show n - i = k + 1 by omega,
        asc_succ, star_mul, (L.e_isStarProjection _ (by omega)).isSelfAdjoint.star_eq,
        show 2 * i + k + 1 = i + n by omega, mul_assoc]
    have hcomm : X * L.asc i (i + 1) = L.asc i (i + 1) * X :=
      (hst i (2 * (i + 1)) (2 * (i + 1)) (2 * n) le_rfl (by omega) (by omega)
        (L.asc i (i + 1)) (L.alg_mono _ _ _ _ le_rfl (by omega) (L.asc_mem i (i + 1))) X hX).symm
    refine ⟨star (L.asc (2 * i) (n - i)) * X, mul_mem
      (star_mem (L.alg_mono _ _ _ _ le_rfl (by omega) (L.asc_mem _ _)))
      (L.alg_mono _ _ _ _ (by omega) le_rfl hX), ?_, ?_⟩
    · rw [← mul_assoc, ← star_mul]
      exact hP
    · rw [hH, halfWord, Nat.zero_add, ← mul_assoc, mul_assoc (y (i + 1)), hcomm, ← mul_assoc,
        hback, smul_mul_assoc, smul_mul_assoc, smul_smul, ← pow_add,
        show k.choose 2 + k = (k + 1).choose 2 by
          rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]]
      simp only [mul_assoc]

/-- **The clicks of level `2 * m` taken `2 * m` times in turn are the rotation.** -/
theorem turns_two_mul (hst : L.IsStandard) {m : ℕ} {a : 𝔄} (ha : a ∈ L.alg 0 (2 * m)) :
    turns L (2 * m) a (2 * m) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ (2 * m).choose 2 • rotation L (2 * m) a := by
  set n := 2 * m with hn
  set y : ℕ → 𝔄 := fun i => L.shift^[i / 2] (turns L n a (n - i)) with hy
  have hyn : y n = L.shift^[m] a := by
    rw [hy]
    simp only [Nat.sub_self, turns, show n / 2 = m by omega]
  have hmem : y n ∈ L.alg n (2 * n) := by
    rw [hyn]
    exact L.alg_mono _ _ _ _ (by omega) (by omega) ((iterate_shift_mem_iff m).2 ha)
  have hstep : ∀ i, i < n → y i = click L i n (y (i + 1)) := by
    intro i hi
    obtain ⟨j, hj | hj⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
    · have ht : turns L n a (n - i) = click L 0 n (turns L n a (n - (i + 1))) := by
        rw [show n - i = (n - (i + 1)) + 1 by omega, turns, if_neg (by omega)]
      have hm := turns_mem ha (n - (i + 1))
      rw [show (n - (i + 1)) % 2 = 1 by omega] at hm
      rw [hy]
      simp only [ht, show i / 2 = j by omega, show (i + 1) / 2 = j by omega]
      generalize turns L n a (n - (i + 1)) = z at hm ⊢
      rw [hj, show 2 * j = 0 + 2 * j by omega, click_iterate_shift (by omega)
        (L.alg_mono _ _ _ _ le_rfl (by omega) hm)]
    · have ht : turns L n a (n - i) = click L 1 n (L.shift (turns L n a (n - (i + 1)))) := by
        rw [show n - i = (n - (i + 1)) + 1 by omega, turns, if_pos (by omega)]
      have hm := turns_mem ha (n - (i + 1))
      rw [show (n - (i + 1)) % 2 = 0 by omega] at hm
      rw [hy]
      simp only [ht, show i / 2 = j by omega, show (i + 1) / 2 = j + 1 by omega]
      generalize turns L n a (n - (i + 1)) = z at hm ⊢
      rw [Function.iterate_succ_apply, hj, show 2 * j + 1 = 1 + 2 * j by omega,
        click_iterate_shift (by omega) (L.alg_mono _ _ _ _ le_rfl (by omega) (shift_mem hm))]
  obtain ⟨X, -, hP, hH⟩ := mul_halfWord_eq hst hmem hstep n 0 (Nat.zero_add n)
  rw [show prefixWord L n 0 = 1 from rfl, star_one, one_mul] at hP
  rw [hP, show halfWord L 0 0 = 1 from rfl, mul_one] at hH
  obtain ⟨c, hc⟩ := exists_multiJones_eq_smul_halfWord L n
  have hy0 : y 0 = turns L n a n := rfl
  have hm0 : turns L n a n ∈ L.alg 0 n := by
    have h := turns_mem ha n
    rwa [show n % 2 = 0 by omega, Nat.zero_add] at h
  set N := n.choose 2 with hN
  have hrefl : reflect L n (turns L n a n) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ N • L.shift^[m] a := by
    rw [← hyn]
    refine reflect_eq_of_mul_multiJones_eq ((L.alg n (2 * n)).smul_mem hmem _) ?_
    rw [← hy0, hc, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, smul_mul_assoc, hH,
      smul_smul, ← mul_pow, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')), one_pow,
      one_smul]
  have hrot : rotation L n (turns L n a n) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ N • a := rotation_eq (by
    rw [hrefl, iterate_shift_smul, show n / 2 = m by omega])
  rw [← rotation_rotation hst (even_two_mul m) hm0, hrot, rotation_smul]

/-- The click carries the adjoint of an image of the click of the shifted level back. -/
theorem click_star_click_shift {k : ℕ} (hk : 1 ≤ k) {a : 𝔄} (ha : a ∈ L.alg 0 k) :
    click L 0 k (star (click L 1 k (L.shift a))) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ (k - 1) • star a := by
  have hG : ∀ x : 𝔄, click L 1 k (L.shift x) ∈ L.alg 1 (k + 1) :=
    fun x => L.alg_mono _ _ _ _ le_rfl (by omega) (click_mem 1 k _)
  have hs : ∀ x ∈ L.alg 0 k, L.shift x ∈ L.alg (1 + 1) (1 + k + 1) := fun x hx =>
    L.alg_mono _ _ _ _ le_rfl (by omega) (shift_mem hx)
  refine L.eq_of_tr_mul_eq (L.alg_mono _ _ _ _ le_rfl (by omega) (click_mem 0 k _))
    ((L.alg 0 k).smul_mem (star_mem ha) _) fun z hz => ?_
  rw [← tr_click_shift_mul hz (star_mem (hG a)), L.tr_mul_comm,
    tr_star_click_mul_click hk (hs a ha) (hs z hz), ← shift_star, ← shift_mul, L.tr_shift,
    smul_mul_assoc, map_smul, smul_eq_mul]

/-- The click of the shifted level carries the adjoint of an image of the click back. -/
theorem click_shift_star_click {k : ℕ} (hk : 1 ≤ k) {y : 𝔄} (hy : y ∈ L.alg 1 (k + 1)) :
    click L 1 k (L.shift (star (click L 0 k y))) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ (k - 1) • star y := by
  have hF : click L 0 k y ∈ L.alg 0 k := L.alg_mono _ _ _ _ le_rfl (by omega) (click_mem 0 k y)
  have hy' : ∀ x ∈ L.alg 1 (k + 1), x ∈ L.alg (0 + 1) (0 + k + 1) := fun x hx => by
    simpa using hx
  refine L.eq_of_tr_mul_eq (L.alg_mono _ _ _ _ le_rfl (by omega) (click_mem 1 k _))
    ((L.alg 1 (k + 1)).smul_mem (star_mem hy) _) fun z hz => ?_
  rw [tr_click_shift_mul (star_mem hF) hz, L.tr_mul_comm,
    tr_star_click_mul_click hk (hy' y hy) (hy' z hz), smul_mul_assoc, map_smul, smul_eq_mul]

/-- **The half turn of a self-adjoint fixed point of the rotation is self-adjoint.** -/
theorem star_turns_half (hst : L.IsStandard) {m : ℕ} {a : 𝔄} (ha : a ∈ L.alg 0 (2 * m))
    (hsa : star a = a) (hrot : rotation L (2 * m) a = a) :
    star (turns L (2 * m) a m) = turns L (2 * m) a m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact hsa
  set n := 2 * m with hn
  set q : ℂ := ((L.modulus : ℂ)⁻¹ ^ 2) with hq
  have key : ∀ j ≤ n, (q ^ (n - 1)) ^ j • star (turns L n a (n - j)) =
      q ^ n.choose 2 • turns L n a j := by
    intro j hj
    induction j with
    | zero =>
      have hr : star (q ^ n.choose 2) = q ^ n.choose 2 := by
        simp [hq, Complex.conj_ofReal]
      rw [pow_zero, one_smul, Nat.sub_zero, turns_two_mul hst ha, hrot, star_smul, hsa, hr]
      rfl
    | succ j ih =>
      have h := ih (by omega)
      have hm1 := turns_mem ha (n - (j + 1))
      rw [show n - j = n - (j + 1) + 1 by omega] at h
      rw [pow_succ, mul_smul]
      rcases Nat.even_or_odd j with he | ho
      · have he' := Nat.even_iff.1 he
        rw [turns, if_neg (by omega)] at h
        rw [show (n - (j + 1)) % 2 = 1 by omega, Nat.add_comm 1 n] at hm1
        rw [← click_shift_star_click (by omega) hm1, turns, if_pos he', ← map_smul,
          ← shift_smul, h, shift_smul, map_smul]
      · have ho' := Nat.odd_iff.1 ho
        rw [turns, if_pos (by omega)] at h
        rw [show (n - (j + 1)) % 2 = 0 by omega, Nat.zero_add] at hm1
        rw [← click_star_click_shift (by omega) hm1, turns, if_neg (by omega), ← map_smul, h,
          map_smul]
  have h := key m (by omega)
  have hc : (q ^ (n - 1)) ^ m = q ^ n.choose 2 := by
    rw [← pow_mul, Nat.choose_two_right, hn, show 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) by
      ring, Nat.mul_div_cancel_left _ (by omega), mul_comm m]
  rw [hc, show n - m = m by omega] at h
  exact smul_right_injective _ (pow_ne_zero _ L.inv_modulus_sq_ne_zero) h

end FarTopology.Subfactor

end
