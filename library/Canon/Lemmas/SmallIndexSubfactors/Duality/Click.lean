import Canon.Lemmas.SmallIndexSubfactors.Duality.Rotation

/-!
# The one-string click of a level of a λ-lattice

For `y` in `A (i + 1) (i + k + 1)` there is exactly one `η` in `A i (i + k)` with
`η * e (i + k) = y * (e (i + 1) ⋯ e (i + k))`: the click, the rotation of a `k`-box by one string.
It multiplies the trace norm squared by `λ ^ (k - 1)` and commutes with the shift, and the click
of the shifted row is its transpose for the pairing of the trace. Four clicks of level `4` make
the rotation by half a turn.

## Main results

* `SmallIndexSubfactors.click`, `click_mul_e`, `click_eq`: the click and its defining property.
* `SmallIndexSubfactors.tr_star_click_mul_click`: it is an isometry up to `λ ^ (k - 1)`.
* `SmallIndexSubfactors.tr_click_shift_mul`: the transpose.
* `SmallIndexSubfactors.click_click_shift_twice`: four clicks of level `4`.
-/

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

variable (L) in
/-- The click: `d²` times the expectation onto `A i (i + k)` of the product with the ascending
word `e (i + 1) ⋯ e (i + k)`. -/
noncomputable def click (i k : ℕ) : 𝔄 →ₗ[ℂ] 𝔄 :=
  (L.modulus : ℂ) ^ 2 • (L.cond i (i + k)).comp (LinearMap.mulRight ℂ (L.asc i k))

/-- The click, spelled out. -/
theorem click_apply (i k : ℕ) (y : 𝔄) :
    click L i k y = (L.modulus : ℂ) ^ 2 • L.cond i (i + k) (y * L.asc i k) :=
  rfl

/-- The click lands in `A i (i + k)`. -/
theorem click_mem (i k : ℕ) (y : 𝔄) : click L i k y ∈ L.alg i (i + k) :=
  (L.alg i (i + k)).smul_mem (L.cond_mem _ _ _) _

/-- The defining property determines the click. -/
theorem click_eq {i k : ℕ} (hk : 1 ≤ k) {y η : 𝔄} (hη : η ∈ L.alg i (i + k))
    (h : η * L.e (i + k) = y * L.asc i k) : click L i k y = η := by
  rw [click_apply, ← h, L.cond_mul_of_mem_left hη, L.cond_e i (i + k) (by omega), mul_smul_comm,
    mul_one, smul_smul, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')), one_smul]

/-- The click of an element of `A (i + 1) (i + k + 1)`: `click y * e (i + k)` is `y` times the
ascending word. -/
theorem click_mul_e {i k : ℕ} (hk : 1 ≤ k) {y : 𝔄} (hy : y ∈ L.alg (i + 1) (i + k + 1)) :
    click L i k y * L.e (i + k) = y * L.asc i k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hz : y * L.asc i m ∈ L.alg i (i + m + 1 + 1) :=
    mul_mem (L.alg_mono _ _ _ _ (by omega) (by omega) hy)
      (L.alg_mono _ _ _ _ le_rfl (by omega) (L.asc_mem i m))
  obtain ⟨η, hη, h⟩ := L.exists_mem_mul_e_eq (by omega) hz
  rw [L.asc_succ, ← mul_assoc, ← h, show i + (m + 1) = i + m + 1 by omega,
    click_eq (by omega) hη (by rw [L.asc_succ, ← mul_assoc, ← h]; rfl)]

/-- The click commutes with the shift. -/
theorem click_shift {i k : ℕ} (hk : 1 ≤ k) {y : 𝔄} (hy : y ∈ L.alg (i + 1) (i + k + 1)) :
    click L (i + 2) k (L.shift y) = L.shift (click L i k y) := by
  refine click_eq hk ?_ ?_
  · exact L.alg_mono _ _ _ _ le_rfl (by omega) (shift_mem (click_mem i k y))
  · rw [show i + 2 + k = i + k + 2 by omega, ← shift_e (by omega), ← shift_mul,
      click_mul_e hk hy, shift_mul, shift_asc]

/-- The click pairs with `x` as `d²` times the word between the two elements. -/
theorem tr_click_mul {i k : ℕ} (y : 𝔄) {x : 𝔄} (hx : x ∈ L.alg i (i + k)) :
    L.tr (click L i k y * x) = (L.modulus : ℂ) ^ 2 * L.tr (y * L.asc i k * x) := by
  rw [click_apply, smul_mul_assoc, map_smul, smul_eq_mul, L.tr_cond_mul _ _ _ _ hx]

/-- **The click is an isometry up to `λ ^ (k - 1)`.** -/
theorem tr_star_click_mul_click {i k : ℕ} (hk : 1 ≤ k) {y y' : 𝔄}
    (hy : y ∈ L.alg (i + 1) (i + k + 1)) (hy' : y' ∈ L.alg (i + 1) (i + k + 1)) :
    L.tr (star (click L i k y) * click L i k y') =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ (k - 1) * L.tr (star y * y') := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set η := click L i (m + 1) y with hη
  set η' := click L i (m + 1) y' with hη'
  have he := L.e_isStarProjection (i + (m + 1)) (by omega)
  have h1 : star (η * L.e (i + (m + 1))) * (η' * L.e (i + (m + 1))) =
      star (L.asc i (m + 1)) * (star y * y' * L.asc i (m + 1)) := by
    rw [hη, hη', click_mul_e hk hy, click_mul_e hk hy', star_mul]
    simp only [mul_assoc]
  have h2 : L.tr (star (η * L.e (i + (m + 1))) * (η' * L.e (i + (m + 1)))) =
      (L.modulus : ℂ)⁻¹ ^ 2 * L.tr (star η * η') := by
    rw [star_mul, he.isSelfAdjoint.star_eq, mul_assoc, L.tr_mul_comm, ← mul_assoc, mul_assoc,
      he.isIdempotentElem.eq, L.tr_mul_e (by omega) (L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl
        (mul_mem (star_mem (click_mem _ _ _)) (click_mem _ _ _)))]
  have h3 : L.tr (star (L.asc i (m + 1)) * (star y * y' * L.asc i (m + 1))) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ m * ((L.modulus : ℂ)⁻¹ ^ 2 * L.tr (star y * y')) := by
    rw [L.tr_mul_comm, mul_assoc, L.asc_mul_star_asc, mul_smul_comm, map_smul, smul_eq_mul]
    congr 1
    rw [← L.tr_cond (i + 1) (i + (m + 1) + 1), L.cond_mul_of_mem_left (mul_mem (star_mem hy) hy'),
      L.cond_e' (i + 1) _ (by omega) (by omega), mul_smul_comm, mul_one, map_smul, smul_eq_mul]
  rw [h1, h3] at h2
  rw [Nat.add_sub_cancel]
  exact mul_left_cancel₀ L.inv_modulus_sq_ne_zero (by linear_combination -h2)

/-- **The transpose.** The click of the shifted row is the transpose of the click. -/
theorem tr_click_shift_mul {k : ℕ} {a x : 𝔄} (ha : a ∈ L.alg 0 k) (hx : x ∈ L.alg 1 (k + 1)) :
    L.tr (click L 1 k (L.shift a) * x) = L.tr (click L 0 k x * a) := by
  rw [tr_click_mul _ (L.alg_mono _ _ _ _ le_rfl (by omega) hx),
    tr_click_mul _ (L.alg_mono _ _ _ _ le_rfl (by omega) ha)]
  congr 1
  have hs : L.shift a ∈ L.alg 2 (k + 2) := shift_mem ha
  have hX : L.shift a * L.asc 1 k * x ∈ L.alg 1 (k + 2) :=
    mul_mem (mul_mem (L.alg_mono _ _ _ _ (by omega) le_rfl hs)
      (L.alg_mono _ _ _ _ le_rfl (by omega) (L.asc_mem 1 k)))
      (L.alg_mono _ _ _ _ le_rfl (by omega) hx)
  have hY : x * L.asc 0 k * a ∈ L.alg 0 (k + 1) :=
    mul_mem (mul_mem (L.alg_mono _ _ _ _ (by omega) le_rfl hx)
      (L.alg_mono _ _ _ _ le_rfl (by omega) (L.asc_mem 0 k))) (L.mem_alg_zero_of_le (by omega) ha)
  refine mul_left_cancel₀ L.inv_modulus_sq_ne_zero ?_
  rw [← L.tr_mul_e_one (by omega) hX, ← L.tr_mul_e (by omega) hY, L.tr_mul_comm]
  have h1 : L.e 1 * (L.shift a * L.asc 1 k * x) = L.asc 0 (k + 1) * a * x := by
    rw [← mul_assoc, ← mul_assoc, L.e_mul_comm_of_mem' le_rfl le_rfl hs, mul_assoc (L.shift a),
      show L.e 1 * L.asc 1 k = L.asc 0 (k + 1) from (L.asc_succ' 0 k).symm,
      (isShift_shift ha).2]
  rw [h1, L.asc_succ, Nat.zero_add, mul_assoc (L.asc 0 k), L.e_mul_comm_of_mem le_rfl ha,
    ← mul_assoc, L.tr_mul_comm, ← mul_assoc, ← mul_assoc]

/-- A word of two letters is `d²` times the same word lengthened by one letter and turned back:
`e (n + 1) e (n + 2) = d² • (e (n + 1) e (n + 2) e (n + 3) e (n + 2))`. -/
theorem e_mul_e_succ_eq_smul (n : ℕ) :
    L.e (n + 1) * L.e (n + 2) =
      (L.modulus : ℂ) ^ 2 • (L.e (n + 1) * L.e (n + 2) * L.e (n + 3) * L.e (n + 2)) := by
  rw [mul_assoc (L.e (n + 1)), mul_assoc (L.e (n + 1)),
    show L.e (n + 2) * L.e (n + 3) * L.e (n + 2) = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e (n + 2) from
      L.e_mul_e_succ_mul_e (n + 2) (by omega), mul_smul_comm, smul_smul, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')), one_smul]

/-- **Four clicks.** At level `4` the click and the click of the shifted row, applied twice, make
`λ ^ 6` times the rotation. -/
theorem click_click_shift_twice (hst : L.IsStandard) {a : 𝔄} (ha : a ∈ L.alg 0 4) :
    click L 0 4 (click L 1 4 (L.shift (click L 0 4 (click L 1 4 (L.shift a))))) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ 6 • rotation L 4 a := by
  set u := L.shift^[2] a with hu
  set y₃ := click L 3 4 u with hy₃
  set y₂ := click L 2 4 y₃ with hy₂
  set y₁ := click L 1 4 y₂ with hy₁
  set y₀ := click L 0 4 y₁ with hy₀
  have hum : u ∈ L.alg 4 8 := shift_mem (shift_mem ha)
  -- the four defining equations
  have c₃ : u * L.asc 3 4 = y₃ * L.e 7 := (click_mul_e (by omega) hum).symm
  have c₂ : y₃ * L.asc 2 4 = y₂ * L.e 6 := (click_mul_e (by omega) (click_mem 3 4 u)).symm
  have c₁ : y₂ * L.asc 1 4 = y₁ * L.e 5 := (click_mul_e (by omega) (click_mem 2 4 y₃)).symm
  have c₀ : y₁ * L.asc 0 4 = y₀ * L.e 4 := (click_mul_e (by omega) (click_mem 1 4 y₂)).symm
  have hy : y₀ = click L 0 4 (click L 1 4 (L.shift (click L 0 4 (click L 1 4 (L.shift a))))) := by
    rw [hy₀, hy₁, hy₂, hy₃, hu, show L.shift^[2] a = L.shift (L.shift a) from rfl,
      show click L 3 4 (L.shift (L.shift a)) = L.shift (click L 1 4 (L.shift a)) from
        click_shift (by omega) (shift_mem_of_le (by omega) ha),
      show click L 2 4 (L.shift (click L 1 4 (L.shift a))) =
        L.shift (click L 0 4 (click L 1 4 (L.shift a))) from
        click_shift (by omega) (click_mem 1 4 _)]
  rw [← hy]
  have hA : L.asc 3 4 = L.e 4 * L.e 5 * L.e 6 * L.e 7 := by simp [asc_succ]
  have hB : L.asc 2 4 = L.e 3 * L.e 4 * L.e 5 * L.e 6 := by simp [asc_succ]
  have hC : L.asc 1 4 = L.e 2 * L.e 3 * L.e 4 * L.e 5 := by simp [asc_succ]
  have hD : L.asc 0 4 = L.e 1 * L.e 2 * L.e 3 * L.e 4 := by simp [asc_succ]
  rw [hA] at c₃
  rw [hB] at c₂
  rw [hC] at c₁
  rw [hD] at c₀
  have cm : ∀ s t : ℕ, 1 ≤ s → s + 2 ≤ t → L.e s * L.e t = L.e t * L.e s := fun s t hs hst =>
    L.e_mul_comm s t hs hst
  -- the triangle of words, written from either side
  set A := halfWord L 0 4 with hA'
  have hAw : A = L.e 4 * L.e 5 * L.e 6 * L.e 7 * (L.e 3 * L.e 4 * L.e 5) *
      (L.e 2 * L.e 3) * L.e 1 := by
    simp [hA', halfWord, asc_succ, mul_assoc]
  -- the first two steps
  set D : ℂ := (L.modulus : ℂ) ^ 2 with hDdef
  have d₂ : y₃ * (L.e 3 * L.e 4 * L.e 5) = D • (y₂ * L.e 6 * L.e 5) := by
    rw [mul_assoc (L.e 3), show L.e 4 * L.e 5 = D • (L.e 4 * L.e 5 * L.e 6 * L.e 5) from
      e_mul_e_succ_eq_smul 3, mul_smul_comm, mul_smul_comm, ← c₂]
    simp only [mul_assoc]
  have d₁ : y₂ * (L.e 2 * L.e 3) = (D * D) • (y₁ * L.e 5 * L.e 4 * L.e 3) := by
    have s : L.e 2 * L.e 3 = (D * D) • (L.e 2 * L.e 3 * L.e 4 * L.e 5 * L.e 4 * L.e 3) := by
      have h1 : L.e 4 * L.e 5 * L.e 4 = D⁻¹ • L.e 4 := by
        rw [hDdef, ← inv_pow]
        exact L.e_mul_e_succ_mul_e 4 (by omega)
      have hD0 : D ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')
      conv_lhs => rw [e_mul_e_succ_eq_smul 1]
      rw [show L.e 2 * L.e 3 * L.e 4 * L.e 5 * L.e 4 * L.e 3 =
        L.e 2 * L.e 3 * (L.e 4 * L.e 5 * L.e 4) * L.e 3 by simp only [mul_assoc], h1,
        mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc D D, mul_inv_cancel₀ hD0, mul_one]
    rw [s, mul_smul_comm, ← c₁]
    simp only [mul_assoc]
  have d₀ : y₁ * L.e 1 = (D * D * D) • (y₀ * L.e 4 * L.e 3 * L.e 2 * L.e 1) := by
    have hD0 : D ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')
    have h1 := L.asc_mul_star_asc 0 3
    rw [hD, star_mul, star_mul, star_mul, (L.e_isStarProjection 1 le_rfl).isSelfAdjoint.star_eq,
      (L.e_isStarProjection 2 (by omega)).isSelfAdjoint.star_eq,
      (L.e_isStarProjection 3 (by omega)).isSelfAdjoint.star_eq,
      (L.e_isStarProjection 4 (by omega)).isSelfAdjoint.star_eq, inv_pow, ← hDdef] at h1
    have h2 : y₀ * L.e 4 * L.e 3 * L.e 2 * L.e 1 = D⁻¹ ^ 3 • (y₁ * L.e 1) := by
      rw [← mul_smul_comm, ← h1, ← c₀]
      simp only [← mul_assoc]
      rw [mul_assoc _ (L.e 4) (L.e 4), (L.e_isStarProjection 4 (by omega)).isIdempotentElem.eq]
    rw [h2, smul_smul, show D * D * D * D⁻¹ ^ 3 = 1 by field_simp, one_smul]
  -- the triangle carries `u` to `y₀`
  have hAu : u * A = D ^ 6 • (y₀ * A) := by
    have c62 : L.e 6 * L.e 5 * L.e 7 * (L.e 2 * L.e 3) =
        L.e 2 * L.e 3 * (L.e 6 * L.e 5 * L.e 7) := by
      have k2 : ∀ t, 4 ≤ t → Commute (L.e t) (L.e 2) := fun t ht => (cm 2 t (by omega) ht).symm
      have k3 : ∀ t, 5 ≤ t → Commute (L.e t) (L.e 3) := fun t ht => (cm 3 t (by omega) ht).symm
      exact ((((k2 6 (by omega)).mul_left (k2 5 (by omega))).mul_left (k2 7 (by omega))).mul_right
        (((k3 6 (by omega)).mul_left (k3 5 (by omega))).mul_left (k3 7 (by omega)))).eq
    have c71 : Commute (L.e 5 * L.e 4 * L.e 3 * (L.e 6 * L.e 5 * L.e 7)) (L.e 1) := by
      have k1 : ∀ t, 3 ≤ t → Commute (L.e t) (L.e 1) := fun t ht => (cm 1 t le_rfl ht).symm
      exact (((k1 5 (by omega)).mul_left (k1 4 (by omega))).mul_left (k1 3 le_rfl)).mul_left
        (((k1 6 (by omega)).mul_left (k1 5 (by omega))).mul_left (k1 7 (by omega)))
    have c7 : L.e 7 * (L.e 3 * L.e 4 * L.e 5) = L.e 3 * L.e 4 * L.e 5 * L.e 7 := by
      have k7 : ∀ t, 1 ≤ t → t + 2 ≤ 7 → Commute (L.e 7) (L.e t) := fun t h h' =>
        (cm t 7 h h').symm
      exact (((k7 3 (by omega) (by omega)).mul_right (k7 4 (by omega) (by omega))).mul_right
        (k7 5 (by omega) (by omega))).eq
    have hflip : A = L.e 4 * L.e 3 * L.e 2 * L.e 1 *
        (L.e 5 * L.e 4 * L.e 3 * (L.e 6 * L.e 5 * L.e 7)) := by
      rw [hAw, mul_assoc (L.e 4 * L.e 3 * L.e 2), ← c71.eq]
      have k : ∀ {s t : ℕ} (x : 𝔄), 1 ≤ s → s + 2 ≤ t →
          L.e t * (L.e s * x) = L.e s * (L.e t * x) := fun x hs hst => by
        rw [← mul_assoc, ← cm _ _ hs hst, mul_assoc]
      simp (disch := omega) only [mul_assoc, k]
    calc u * A
        = u * (L.e 4 * L.e 5 * L.e 6 * L.e 7) * (L.e 3 * L.e 4 * L.e 5) *
            (L.e 2 * L.e 3) * L.e 1 := by rw [hAw]; simp only [mul_assoc]
      _ = y₃ * (L.e 3 * L.e 4 * L.e 5) * L.e 7 * (L.e 2 * L.e 3) * L.e 1 := by
          rw [c₃, mul_assoc y₃, c7]
          simp only [mul_assoc]
      _ = D • (y₂ * (L.e 6 * L.e 5 * L.e 7 * (L.e 2 * L.e 3)) * L.e 1) := by
          rw [d₂]
          simp only [smul_mul_assoc, mul_assoc]
      _ = (D * (D * D)) • (y₁ * (L.e 5 * L.e 4 * L.e 3 * (L.e 6 * L.e 5 * L.e 7) * L.e 1)) := by
          rw [c62, ← mul_assoc y₂, d₁]
          simp only [smul_mul_assoc, smul_smul, mul_assoc]
      _ = (D * (D * D) * (D * D * D)) • (y₀ * A) := by
          rw [c71.eq, ← mul_assoc y₁, d₀, hflip]
          simp only [smul_mul_assoc, smul_smul, mul_assoc]
      _ = D ^ 6 • (y₀ * A) := by ring_nf
  -- so the reflection of `y₀` is a multiple of `u`
  obtain ⟨c, hc⟩ := exists_multiJones_eq_smul_halfWord L 4
  have hy₀m : y₀ ∈ L.alg 0 4 := click_mem 0 4 y₁
  have hrefl : reflect L 4 y₀ = ((L.modulus : ℂ)⁻¹ ^ 2) ^ 6 • u := by
    refine reflect_eq_of_mul_multiJones_eq ((L.alg 4 (2 * 4)).smul_mem hum _) ?_
    rw [hc, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← hA', smul_mul_assoc, hAu,
      smul_smul, hDdef, ← mul_pow, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')), one_pow,
      one_smul]
  have hrot : rotation L 4 y₀ = ((L.modulus : ℂ)⁻¹ ^ 2) ^ 6 • a := rotation_eq (by
    rw [hrefl, iterate_shift_smul])
  rw [← rotation_rotation hst (by decide) hy₀m, hrot, rotation_smul]

end SmallIndexSubfactors
