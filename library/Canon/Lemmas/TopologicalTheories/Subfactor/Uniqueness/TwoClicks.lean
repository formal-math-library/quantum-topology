import Canon.Lemmas.TopologicalTheories.Subfactor.HalfTurn.ClickRotation
import Canon.Lemmas.LambdaLattice.JonesProjections

/-!
# Two clicks of a level of the dual lattice and their positivity

The click of `A 1 5` followed by the click of the shifted level is a map of `A 1 5` to itself, the
rotation of a `4`-box by two strings. It is its own transpose for the trace and the adjoint turns
it into its inverse. In a standard λ-lattice it satisfies the positivity of the convolution: for
projections `a`, `c` and a projection `T b` the pairing of `T (star (T a) * b)` with `c` is a
non-negative real, the square of the norm of `T b` times the shift of `a` times a word of Jones
projections times `c`.

## Main definitions

* `FarTopology.Subfactor.twoClick`: the map.

## Main results

* `FarTopology.Subfactor.tr_twoClick_mul`, `twoClick_star_twoClick`: transpose and adjoint.
* `FarTopology.Subfactor.exists_tr_twoClick_eq_nonneg`: the positivity.
-/

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

variable (L) in
/-- The click of `A 1 5` followed by the click of the shifted level. -/
def twoClick : 𝔄 →ₗ[ℂ] 𝔄 :=
  ((click L 1 4).comp L.shiftHom.toAlgHom.toLinearMap).comp (click L 0 4)

/-- Two clicks, spelled out. -/
theorem twoClick_apply (y : 𝔄) : twoClick L y = click L 1 4 (L.shift (click L 0 4 y)) :=
  rfl

/-- Two clicks land in `A 1 5`. -/
theorem twoClick_mem (y : 𝔄) : twoClick L y ∈ L.alg 1 5 :=
  click_mem 1 4 _

/-- Two clicks are their own transpose. -/
theorem tr_twoClick_mul {y z : 𝔄} (hy : y ∈ L.alg 1 5) (hz : z ∈ L.alg 1 5) :
    L.tr (twoClick L y * z) = L.tr (twoClick L z * y) := by
  rw [twoClick_apply, twoClick_apply, tr_click_shift_mul (click_mem 0 4 y) hz,
    tr_click_shift_mul (click_mem 0 4 z) hy, L.tr_mul_comm]

/-- The adjoint turns two clicks into their inverse. -/
theorem twoClick_star_twoClick {y : 𝔄} (hy : y ∈ L.alg 1 5) :
    twoClick L (star (twoClick L y)) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ 6 • star y := by
  rw [twoClick_apply, twoClick_apply, click_star_click_shift (by omega) (click_mem 0 4 y),
    shift_smul, map_smul, click_shift_star_click (k := 4) (by omega) hy, smul_smul, ← pow_add]

/-- Two clicks are an isometry up to `λ ^ 6`. -/
theorem tr_star_twoClick_mul_twoClick {y z : 𝔄} (hy : y ∈ L.alg 1 5) (hz : z ∈ L.alg 1 5) :
    L.tr (star (twoClick L y) * twoClick L z) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ 6 * L.tr (star y * z) := by
  have hs : ∀ x : 𝔄, L.shift (click L 0 4 x) ∈ L.alg (1 + 1) (1 + 4 + 1) := fun x =>
    shift_mem (click_mem 0 4 x)
  rw [twoClick_apply, twoClick_apply, tr_star_click_mul_click (by omega) (hs y) (hs z),
    ← shift_star, ← shift_mul, L.tr_shift,
    tr_star_click_mul_click (i := 0) (k := 4) (by omega) hy hz]
  ring

/-- **Positivity.** For projections `a`, `c` of `A 1 5` and a projection that is two clicks of
`b`, the pairing of two clicks of `star (T a) * b` with `c` is a non-negative real. -/
theorem exists_tr_twoClick_eq_nonneg (hst : L.IsStandard) {a b c : 𝔄} (ha : a ∈ L.alg 1 5)
    (hap : IsStarProjection a) (hb : b ∈ L.alg 1 5) (hbp : IsStarProjection (twoClick L b))
    (hc : c ∈ L.alg 1 5) (hcp : IsStarProjection c) :
    ∃ r : ℝ, 0 ≤ r ∧ L.tr (twoClick L (star (twoClick L a) * b) * c) = r := by
  set D : ℂ := (L.modulus : ℂ) ^ 2 with hD
  set q : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hq
  have hD0 : D ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')
  have hDq : D * q = 1 := by rw [hD, hq, inv_pow, mul_inv_cancel₀ hD0]
  set x := twoClick L b with hxdef
  set u := L.shift (L.shift a) with hudef
  have hxm : x ∈ L.alg 1 5 := twoClick_mem b
  have hum : u ∈ L.alg 5 9 := shift_mem (shift_mem ha)
  have hup : IsStarProjection u :=
    ⟨by rw [IsIdempotentElem, hudef, ← shift_mul, ← shift_mul, hap.isIdempotentElem.eq],
      by rw [IsSelfAdjoint, hudef, ← shift_star, ← shift_star, hap.isSelfAdjoint.star_eq]⟩
  have hxu : x * u = u * x := hst 1 5 5 9 le_rfl (by omega) (by omega) x hxm u hum
  have es : ∀ j, 1 ≤ j → star (L.e j) = L.e j := fun j hj =>
    (L.e_isStarProjection j hj).isSelfAdjoint.star_eq
  have ei : ∀ j, 1 ≤ j → L.e j * L.e j = L.e j := fun j hj =>
    (L.e_isStarProjection j hj).isIdempotentElem.eq
  have cm : ∀ s t : ℕ, 1 ≤ s → s + 2 ≤ t → L.e s * L.e t = L.e t * L.e s := fun s t hs hst' =>
    L.e_mul_comm s t hs hst'
  -- `u` moved through its word
  set η := L.shift (twoClick L a) with hη
  have hηm : η ∈ L.alg 3 7 := shift_mem (twoClick_mem a)
  set W := L.e 5 * L.e 6 * L.e 7 * L.e 8 * (L.e 4 * L.e 5 * L.e 6) with hW
  have huW : u * W = D • (η * (L.e 7 * L.e 6 * L.e 8)) := by
    set y₃ := L.shift (L.shift (click L 0 4 a)) with hy₃
    have c₃ : u * (L.e 5 * L.e 6 * L.e 7 * L.e 8) = y₃ * L.e 8 := by
      have h := congrArg (fun z => L.shift (L.shift z))
        (click_mul_e (L := L) (i := 0) (k := 4) (by omega) ha)
      simp only [shift_mul, asc_succ, show L.asc 0 0 = 1 from rfl, one_mul] at h
      simp (disch := omega) only [shift_e, Nat.reduceAdd] at h
      rw [hudef, hy₃, h]
    have c₂ : y₃ * (L.e 4 * L.e 5 * L.e 6 * L.e 7) = η * L.e 7 := by
      have h := congrArg (fun z => L.shift z)
        (click_mul_e (L := L) (i := 1) (k := 4) (by omega) (shift_mem (click_mem 0 4 a)))
      simp only [shift_mul, asc_succ, show L.asc 1 0 = 1 from rfl, one_mul] at h
      simp (disch := omega) only [shift_e, Nat.reduceAdd] at h
      rw [hη, twoClick_apply, hy₃, h]
    have h56 : L.e 5 * L.e 6 = D • (L.e 5 * L.e 6 * L.e 7 * L.e 6) := e_mul_e_succ_eq_smul 4
    have h8 : L.e 8 * (L.e 4 * L.e 5 * L.e 6) = L.e 4 * L.e 5 * L.e 6 * L.e 8 := by
      rw [← mul_assoc, ← mul_assoc, ← cm 4 8 (by omega) (by omega), mul_assoc (L.e 4),
        ← cm 5 8 (by omega) (by omega), ← mul_assoc (L.e 4), mul_assoc (L.e 4 * L.e 5),
        ← cm 6 8 (by omega) (by omega)]
      simp only [mul_assoc]
    calc u * W = y₃ * (L.e 8 * (L.e 4 * L.e 5 * L.e 6)) := by
          rw [hW, ← mul_assoc, c₃, mul_assoc]
      _ = D • (y₃ * (L.e 4 * L.e 5 * L.e 6 * L.e 7) * (L.e 6 * L.e 8)) := by
          rw [h8]
          conv_lhs => rw [mul_assoc (L.e 4), h56]
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = _ := by rw [c₂]; simp only [mul_assoc]
  -- the pairing is the square of a norm
  set M := x * u * W * c
  have hpair : star M * M = c * star W * (x * u) * W * c := by
    have h1 : star (x * u) * (x * u) = x * u := by
      rw [star_mul, hup.isSelfAdjoint.star_eq, hbp.isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc x x u, hbp.isIdempotentElem.eq, hxu, ← mul_assoc, hup.isIdempotentElem.eq]
    rw [show star M = c * star W * star (x * u) by
      simp only [M, star_mul, hcp.isSelfAdjoint.star_eq, mul_assoc]]
    calc _ = c * star W * (star (x * u) * (x * u)) * W * c := by simp only [M, mul_assoc]
      _ = _ := by rw [h1]
  obtain ⟨r, hr, hMr⟩ : ∃ r : ℝ, 0 ≤ r ∧ L.tr (star M * M) = r := by
    by_cases hM : M = 0
    · exact ⟨0, le_rfl, by simp [hM]⟩
    · obtain ⟨r, h, h'⟩ := L.tr_star_mul_self_pos M hM
      exact ⟨r, h.le, h'⟩
  refine ⟨r / (L.modulus⁻¹ ^ 2) ^ 5, div_nonneg hr (by positivity), ?_⟩
  -- the word in the middle
  set P := L.e 5 * L.e 4 * L.e 6 * L.e 5 with hP
  have hxη : x * η * c ∈ L.alg 0 7 :=
    mul_mem (mul_mem (L.alg_mono _ _ _ _ (by omega) (by omega) hxm)
      (L.alg_mono _ _ _ _ (by omega) le_rfl hηm)) (L.alg_mono _ _ _ _ (by omega) (by omega) hc)
  have eA : ∀ {j : ℕ}, 1 ≤ j → ∀ {n : ℕ}, j + 1 ≤ n → L.e j ∈ L.alg 0 n := fun hj n hn =>
    L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega) (L.e_mem _ hj)
  have step1 : L.tr (star M * M) = D * q ^ 3 * L.tr (P * x * η * c) := by
    have hc68 : ∀ j, 6 ≤ j → L.e j * c = c * L.e j := fun j hj =>
      L.e_mul_comm_of_mem (by omega) hc
    have hW' : L.e 7 * L.e 6 * L.e 8 * c = c * (L.e 7 * L.e 6 * L.e 8) := by
      rw [mul_assoc, hc68 8 (by omega), ← mul_assoc, mul_assoc (L.e 7), hc68 6 le_rfl,
        ← mul_assoc, hc68 7 (by omega)]
      simp only [mul_assoc]
    have k1 : L.tr (star M * M) =
        D * L.tr (L.e 7 * L.e 6 * L.e 8 * star W * (x * η * c)) := by
      rw [hpair]
      calc L.tr (c * star W * (x * u) * W * c) = L.tr (star W * x * (u * W) * (c * c)) := by
            rw [show c * star W * (x * u) * W * c = c * (star W * x * (u * W) * c) by
              simp only [mul_assoc], L.tr_mul_comm]
            simp only [mul_assoc]
        _ = D * L.tr (star W * x * η * c * (L.e 7 * L.e 6 * L.e 8)) := by
            rw [hcp.isIdempotentElem.eq, huW, mul_smul_comm, smul_mul_assoc, map_smul,
              smul_eq_mul, mul_assoc _ (η * _) c, mul_assoc η, hW']
            simp only [mul_assoc]
        _ = _ := by
            rw [L.tr_mul_comm]
            simp only [mul_assoc]
    have hsW : L.e 7 * L.e 6 * L.e 8 * star W =
        L.e 7 * L.e 6 * L.e 5 * L.e 4 * L.e 8 * (L.e 7 * L.e 6 * L.e 5) := by
      rw [hW]
      simp only [star_mul, es 4 (by omega), es 5 (by omega), es 6 (by omega), es 7 (by omega),
        es 8 (by omega), mul_assoc]
      rw [← mul_assoc (L.e 8) (L.e 6), ← cm 6 8 (by omega) (by omega), mul_assoc (L.e 6),
        ← mul_assoc (L.e 6) (L.e 6), ei 6 (by omega), ← mul_assoc (L.e 8) (L.e 5),
        ← cm 5 8 (by omega) (by omega), mul_assoc (L.e 5), ← mul_assoc (L.e 8) (L.e 4),
        ← cm 4 8 (by omega) (by omega), mul_assoc (L.e 4), ← mul_assoc (L.e 8) (L.e 8),
        ei 8 (by omega)]
    have k2 : L.tr (L.e 7 * L.e 6 * L.e 8 * star W * (x * η * c)) =
        q * (q * L.tr (L.e 7 * (L.e 5 * L.e 4 * L.e 6 * L.e 5 * (x * η * c)))) := by
      have hA : L.e 7 * L.e 6 * L.e 5 * L.e 4 ∈ L.alg 0 8 :=
        mul_mem (mul_mem (mul_mem (eA (by omega) le_rfl) (eA (by omega) (by omega)))
          (eA (by omega) (by omega))) (eA (by omega) (by omega))
      have hB : L.e 7 * L.e 6 * L.e 5 * (x * η * c) ∈ L.alg 0 8 :=
        mul_mem (mul_mem (mul_mem (eA (by omega) le_rfl) (eA (by omega) (by omega)))
          (eA (by omega) (by omega))) (L.alg_mono _ _ _ _ le_rfl (by omega) hxη)
      rw [hsW, mul_assoc, mul_assoc, L.tr_mul_comm, mul_assoc (L.e 8), L.tr_mul_comm (L.e 8),
        L.tr_mul_e (by omega) (mul_mem hB hA), L.tr_mul_comm]
      have h767 : L.e 7 * L.e 6 * L.e 5 * L.e 4 * L.e 7 =
          q • (L.e 7 * L.e 5 * L.e 4) := by
        rw [mul_assoc, cm 4 7 (by omega) (by omega), ← mul_assoc, mul_assoc (L.e 7 * L.e 6),
          cm 5 7 (by omega) (by omega), ← mul_assoc,
          show L.e 7 * L.e 6 * L.e 7 = q • L.e 7 from L.e_succ_mul_e_mul_e_succ 6 (by omega),
          smul_mul_assoc, smul_mul_assoc]
      congr 1
      rw [show L.e 7 * L.e 6 * L.e 5 * L.e 4 * (L.e 7 * L.e 6 * L.e 5 * (x * η * c)) =
          L.e 7 * L.e 6 * L.e 5 * L.e 4 * L.e 7 * (L.e 6 * L.e 5 * (x * η * c)) by
        simp only [mul_assoc], h767, smul_mul_assoc, map_smul, smul_eq_mul]
      simp only [mul_assoc]
    rw [k1, k2, L.tr_mul_comm, L.tr_mul_e (by omega) (mul_mem (mul_mem (mul_mem (mul_mem
      (eA (by omega) (by omega)) (eA (by omega) (by omega))) (eA (by omega) (by omega)))
      (eA (by omega) (by omega))) hxη), hP]
    simp only [mul_assoc]
    ring
  -- `x` moved to the other side
  set y₁ := L.shift (click L 0 4 b) with hy₁
  have hy₁m : y₁ ∈ L.alg 2 6 := shift_mem (click_mem 0 4 b)
  have hxe : L.e 5 * x = L.e 5 * L.e 4 * L.e 3 * L.e 2 * star y₁ := by
    have h := congrArg star (click_mul_e (i := 1) (k := 4) (by omega) hy₁m)
    rw [show click L 1 4 y₁ = x from rfl, star_mul, star_mul, hbp.isSelfAdjoint.star_eq,
      es _ (by omega)] at h
    rw [h]
    simp only [asc_succ, show L.asc 1 0 = 1 from rfl, one_mul, star_mul, es 2 (by omega),
      es 3 (by omega), es 4 (by omega), es 5 (by omega), mul_assoc]
  have hye : L.e 6 * star y₁ = L.e 6 * L.e 5 * L.e 4 * L.e 3 * L.shift (star b) := by
    have h := congrArg (fun z => star (L.shift z))
      (click_mul_e (i := 0) (k := 4) (by omega) hb)
    simp only [shift_mul, star_mul, asc_succ, show L.asc 0 0 = 1 from rfl, one_mul] at h
    simp (disch := omega) only [shift_e, es, Nat.reduceAdd] at h
    rw [hy₁, shift_star, h]
    simp only [mul_assoc]
  have hPx : P * x = q • (L.e 5 * L.e 4 * L.e 3 * L.e 2 *
      (L.e 6 * L.e 5 * L.e 4 * L.e 3 * L.shift (star b))) := by
    have h1 : P * x = L.e 5 * L.e 6 * (L.e 4 * L.e 5 * L.e 4) * (L.e 3 * L.e 2 * star y₁) := by
      rw [hP, mul_assoc _ (L.e 5) x, hxe, mul_assoc (L.e 5) (L.e 4) (L.e 6),
        cm 4 6 (by omega) (by omega)]
      simp only [mul_assoc]
    have h2 : L.e 6 * (L.e 4 * (L.e 3 * L.e 2)) = L.e 4 * (L.e 3 * L.e 2) * L.e 6 := by
      rw [← mul_assoc, ← cm 4 6 (by omega) (by omega), mul_assoc, ← mul_assoc (L.e 6),
        ← cm 3 6 (by omega) (by omega), mul_assoc (L.e 3), ← cm 2 6 (by omega) (by omega)]
      simp only [mul_assoc]
    rw [h1, show L.e 4 * L.e 5 * L.e 4 = q • L.e 4 from L.e_mul_e_succ_mul_e 4 (by omega),
      mul_smul_comm, smul_mul_assoc, ← hye]
    congr 1
    simp only [mul_assoc]
    rw [← mul_assoc (L.e 4), ← mul_assoc (L.e 4 * L.e 3), ← mul_assoc (L.e 6),
      show L.e 6 * (L.e 4 * L.e 3 * L.e 2) = L.e 4 * L.e 3 * L.e 2 * L.e 6 by
        simpa only [mul_assoc] using h2]
    simp only [mul_assoc]
  -- the last click
  set z := star b * twoClick L a with hz
  have hzm : z ∈ L.alg 1 5 := mul_mem (star_mem hb) (twoClick_mem a)
  set h₁ := L.shift (click L 0 4 (star z)) with hh₁
  have hh₁m : h₁ ∈ L.alg 2 6 := shift_mem (click_mem 0 4 _)
  have hze : L.e 6 * L.e 5 * L.e 4 * L.e 3 * L.shift z = L.e 6 * star h₁ := by
    have h := congrArg (fun w => star (L.shift w))
      (click_mul_e (i := 0) (k := 4) (by omega) (star_mem hzm))
    simp only [shift_mul, shift_star, star_mul, asc_succ, show L.asc 0 0 = 1 from rfl, one_mul,
      star_star] at h
    simp (disch := omega) only [shift_e, es, Nat.reduceAdd] at h
    rw [hh₁, h]
    simp only [mul_assoc]
  have step2 : L.tr (P * x * η * c) =
      q ^ 2 * L.tr (star (L.asc 1 4) * star h₁ * c) := by
    have hA : L.e 5 * L.e 4 * L.e 3 * L.e 2 ∈ L.alg 0 6 :=
      mul_mem (mul_mem (mul_mem (eA (by omega) le_rfl) (eA (by omega) (by omega)))
        (eA (by omega) (by omega))) (eA (by omega) (by omega))
    have hB : star h₁ * c ∈ L.alg 0 6 :=
      mul_mem (L.alg_mono _ _ _ _ (by omega) le_rfl (star_mem hh₁m))
        (L.alg_mono _ _ _ _ (by omega) (by omega) hc)
    rw [hPx, smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul,
      show L.e 5 * L.e 4 * L.e 3 * L.e 2 * (L.e 6 * L.e 5 * L.e 4 * L.e 3 * L.shift (star b)) *
          η * c = L.e 5 * L.e 4 * L.e 3 * L.e 2 *
            (L.e 6 * L.e 5 * L.e 4 * L.e 3 * L.shift z * c) by
        rw [hz, hη, shift_mul]; simp only [mul_assoc],
      hze, mul_assoc (L.e 6), L.tr_mul_comm, mul_assoc (L.e 6), L.tr_mul_comm (L.e 6),
      L.tr_mul_e (by omega) (mul_mem hB hA), L.tr_mul_comm]
    simp only [asc_succ, show L.asc 1 0 = 1 from rfl, one_mul, star_mul, es 2 (by omega),
      es 3 (by omega), es 4 (by omega), es 5 (by omega), mul_assoc]
    ring
  have hlast : D * L.tr (star (L.asc 1 4) * star h₁ * c) =
      (starRingEnd ℂ) (L.tr (twoClick L (star z) * c)) := by
    rw [twoClick_apply, tr_click_mul _ hc, ← hh₁, (starRingEnd ℂ).map_mul, ← LambdaLattice.tr_star,
      star_mul,
      star_mul, hcp.isSelfAdjoint.star_eq, L.tr_mul_comm c, hD, map_pow, Complex.conj_ofReal]
  have htotal : L.tr (star M * M) = q ^ 5 * (starRingEnd ℂ) (L.tr (twoClick L (star z) * c)) := by
    rw [step1, step2, ← hlast]
    ring
  rw [hMr] at htotal
  have hz' : star z = star (twoClick L a) * b := by rw [hz, star_mul, star_star]
  rw [hz'] at htotal
  have hqr : q = ((L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := L.inv_modulus_sq_eq_ofReal
  have hq0 : q ≠ 0 := L.inv_modulus_sq_ne_zero
  refine RingHom.injective (starRingEnd ℂ) ?_
  rw [Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_pow, ← hqr,
    eq_div_iff (pow_ne_zero 5 hq0), mul_comm]
  exact htotal.symm

end FarTopology.Subfactor

end
