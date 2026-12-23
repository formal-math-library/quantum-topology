import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.FlipQuotientFolds

/-!
# The phase of the quotient with `k = 2` is real

Two clicks multiply the difference of the two branches of the row `1` by the square of the
conjugate of the phase and, being an isometry, carry their sum to a combination of two folds. The
positivity of two clicks at the first branch then makes the square of the phase a real number
above `-1`, so one.

## Main results

* `FarTopology.Subfactor.FlipQuotient.twoClick_branchSum`: two clicks of the sum.
* `FarTopology.Subfactor.flipQuotientPhase_sq`: the square of the phase is one.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {F : RowFrame L 0 flipQuotientGraded.topShape}
  {E : RowFrame L 1 flipQuotientGraded.bottomShape}
  (V : VertFrame F E flipQuotientGraded.sideShape) (hd : L.modulus = q4442Modulus)
include V hd

namespace FlipQuotient

/-- **Two clicks of the sum** of the branches of the row `1`. -/
theorem twoClick_branchSum (hst : L.IsStandard) :
    twoClick L (E.proj (.inl 4) 4 + E.proj (.inl 5) 4) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ 3 • ((1 + (twoDTwoInv : ℂ)) • fold E 0 - fold E 1) := by
  obtain ⟨-, -, -, -, g4⟩ := unique_bottom E
  obtain ⟨hphi, -, -, -⟩ := golden_relations
  have h4 := g4 4 (.inr (.inl rfl))
  have h5 := g4 5 (.inr (.inr (.inl rfl)))
  set q : ℂ := (L.modulus : ℂ)⁻¹ ^ 2
  set Q := E.proj (.inl 4) 4 + E.proj (.inl 5) 4 with hQ
  have hQm : Q ∈ L.alg 1 5 := add_mem (E.proj_mem _ 4 h4.1) (E.proj_mem _ 4 h5.1)
  have hQs : star Q = Q := by rw [hQ, star_add, E.star_proj h4.1, E.star_proj h5.1]
  have hQQ : Q * Q = Q := by
    have o45 := E.ortho (.inl 4) (.inl 5) 4 (by decide) h4.1 h5.1 1 (one_mem _)
    have o54 := E.ortho (.inl 5) (.inl 4) 4 (by decide) h5.1 h4.1 1 (one_mem _)
    rw [mul_one] at o45 o54
    rw [hQ, add_mul, mul_add, mul_add, o45, o54, E.proj_mul_proj h4.1, E.proj_mul_proj h5.1,
      add_zero, zero_add]
  set x := twoClick L Q
  set φ : ℂ := 1 + (twoDTwoInv : ℂ) with hφ
  set Y := φ • fold E 0 - fold E 1 with hY
  have hr0 : fold E 0 ∈ L.alg 1 5 := fold_mem E (.inl rfl)
  have hr1 : fold E 1 ∈ L.alg 1 5 := fold_mem E (.inr (.inl rfl))
  have hxY : L.tr (x * Y) = φ ^ 3 * q ^ 5 := by
    rw [hY, mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul, tr_twoClick_mul hQm hr0,
      tr_twoClick_mul hQm hr1, tr_twoClick_fold hd V hst (.inl rfl),
      tr_twoClick_fold hd V hst (.inr rfl)]
    simp only [if_true, if_neg (show (1 : Fin 8) ≠ 0 by decide)]
    linear_combination -(φ * q ^ 5) * hphi
  have hYs : star Y = Y := by
    rw [hY, star_sub, star_smul, star_fold E (.inl rfl), star_fold E (.inr (.inl rfl))]
    simp [hφ]
  have hYY : L.tr (Y * Y) = φ ^ 3 * q ^ 2 := by
    simp only [hY, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      fold_mul_fold E hd (k := 0) (l := 0) (.inl rfl) (.inl rfl),
      fold_mul_fold E hd (k := 0) (l := 1) (.inl rfl) (.inr (.inl rfl)),
      fold_mul_fold E hd (k := 1) (l := 0) (.inr (.inl rfl)) (.inl rfl),
      fold_mul_fold E hd (k := 1) (l := 1) (.inr (.inl rfl)) (.inr (.inl rfl)),
      if_true, if_neg (show (1 : Fin 8) ≠ 0 by decide), if_neg (show (0 : Fin 8) ≠ 1 by decide),
      smul_zero, sub_zero, zero_sub, map_sub, map_neg, map_smul, smul_eq_mul,
      tr_fold E hd (k := 0) (.inl rfl), tr_fold E hd (k := 1) (.inr (.inl rfl)), ← hφ]
    linear_combination -(φ * q ^ 2) * hphi
  have hxx : L.tr (star x * x) = q ^ 6 * (φ ^ 3 * q ^ 2) := by
    rw [tr_star_twoClick_mul_twoClick hQm hQm, hQs, hQQ, hQ, map_add,
      tr_proj_four E (b := 4) (by tauto), tr_proj_four E (b := 5) (by tauto)]
    simp only [if_true, if_neg (show (4 : Fin 8) ≠ 5 by decide), ← hφ]
    linear_combination -(φ * q ^ 8) * hphi
  have hqc : conj q = q := by simp [q]
  have hφc : conj φ = φ := by simp [hφ]
  have hYx : L.tr (star x * Y) = φ ^ 3 * q ^ 5 := by
    rw [show star x * Y = star (Y * x) by rw [star_mul, hYs], LambdaLattice.tr_star,
      L.tr_mul_comm, hxY, map_mul, map_pow, map_pow, hqc, hφc]
  refine sub_eq_zero.1 (L.eq_zero_of_tr_star_mul_self ?_)
  rw [star_sub, star_smul, hYs, Complex.star_def, map_pow, hqc, sub_mul, mul_sub, mul_sub,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
  simp only [map_sub, map_smul, smul_eq_mul, smul_smul, hxx, hYx, hYY, L.tr_mul_comm Y x, hxY]
  ring

end FlipQuotient

open FlipQuotient in
/-- **The phase is real**: for frames in a standard λ-lattice its square is one. -/
theorem flipQuotientPhase_sq (hst : L.IsStandard) :
    flipQuotientPhase (flipQuotientGraded.values V) ^ 2 = 1 := by
  obtain ⟨-, -, -, -, g4⟩ := unique_bottom E
  obtain ⟨hphi, -, hphi0, -⟩ := golden_relations
  obtain ⟨hi, -⟩ := twoDTwo_relations
  obtain ⟨N, -, -, hunit, -⟩ :=
    exists_flipQuotient_normal (flipQuotientGraded.isBiunitary_values V)
  set p := flipQuotientPhase (flipQuotientGraded.values V) with hp
  set q : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hq
  set φ : ℂ := 1 + (twoDTwoInv : ℂ) with hφ
  have hq0 : q ≠ 0 := L.inv_modulus_sq_ne_zero
  have hqc : conj q = q := by simp [q]
  have hφc : conj φ = φ := by simp [hφ]
  have h4 := g4 4 (.inr (.inl rfl))
  have h5 := g4 5 (.inr (.inr (.inl rfl)))
  obtain ⟨hS, hSm⟩ := star_bottomDiff E
  set Q := E.proj (.inl 4) 4 with hQ
  set R := E.proj (.inl 5) 4 with hR
  set S := bottomDiff E with hSdef
  set Y := φ • fold E 0 - fold E 1 with hY
  have hQm : Q ∈ L.alg 1 5 := E.proj_mem _ 4 h4.1
  have hYm : Y ∈ L.alg 1 5 := sub_mem ((L.alg 1 5).smul_mem (fold_mem E (.inl rfl)) _)
    (fold_mem E (.inr (.inl rfl)))
  have hYs : star Y = Y := by
    rw [hY, star_sub, star_smul, star_fold E (.inl rfl), star_fold E (.inr (.inl rfl))]
    simp [hφc]
  have hYS : Y * S = 0 := by
    simp only [hY, hSdef, bottomDiff, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      fold_mul_dualBranch E hd (k := 0) (b := 4) (.inl rfl),
      fold_mul_dualBranch E hd (k := 0) (b := 5) (.inr rfl),
      fold_mul_dualBranch E hd (k := 1) (b := 4) (.inl rfl),
      fold_mul_dualBranch E hd (k := 1) (b := 5) (.inr rfl), smul_zero, sub_zero]
  have hSY : S * Y = 0 := by
    have h := congrArg star hYS
    rwa [star_mul, hS, hYs, star_zero] at h
  have hSY' : ∀ z, S * (Y * z) = 0 := fun z => by rw [← mul_assoc, hSY, zero_mul]
  have hYS' : ∀ z, Y * (S * z) = 0 := fun z => by rw [← mul_assoc, hYS, zero_mul]
  -- two clicks of the first branch
  have hQeq : Q = (φ ^ 2)⁻¹ • ((Q + R) + S) := by
    rw [hSdef, bottomDiff, ← hQ, ← hR, ← hφ,
      show Q + R + (φ • Q - R) = (φ + 1) • Q by
        rw [add_add_sub_cancel, add_comm, add_smul φ 1, one_smul], ← hphi, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hphi0), one_smul]
  have hTQ : twoClick L Q = ((φ ^ 2)⁻¹ * q ^ 3) • (Y + conj p ^ 2 • S) := by
    conv_lhs => rw [hQeq]
    rw [map_smul, map_add, twoClick_branchSum V hd hst, twoClick_branchDiff hd V, ← hY, ← hp,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    rw [← hq, ← hSdef, mul_assoc]
  have hTQs : star (twoClick L Q) = ((φ ^ 2)⁻¹ * q ^ 3) • (Y + p ^ 2 • S) := by
    rw [hTQ, star_smul, star_add, star_smul, hYs, hS]
    simp [q, hφc]
  set b := (q ^ 6)⁻¹ • star (twoClick L Q) with hb
  have hbm : b ∈ L.alg 1 5 := (L.alg 1 5).smul_mem (star_mem (twoClick_mem Q)) _
  have hTb : twoClick L b = Q := by
    rw [hb, map_smul, twoClick_star_twoClick hQm, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 6 hq0), one_smul, hQ, E.star_proj h4.1]
  obtain ⟨r, hr, htr⟩ := exists_tr_twoClick_eq_nonneg hst hQm (E.isStarProjection_proj _ 4 h4.1)
    hbm (by rw [hTb]; exact E.isStarProjection_proj _ 4 h4.1) hQm
    (E.isStarProjection_proj _ 4 h4.1)
  rw [tr_twoClick_mul (mul_mem (star_mem (twoClick_mem Q)) hbm) hQm] at htr
  -- the cubes
  have hY3 : L.tr (Y * (Y * Y)) = φ ^ 2 * q ^ 2 := by
    simp only [hY, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      fold_mul_fold E hd (k := 0) (l := 0) (.inl rfl) (.inl rfl),
      fold_mul_fold E hd (k := 0) (l := 1) (.inl rfl) (.inr (.inl rfl)),
      fold_mul_fold E hd (k := 1) (l := 0) (.inr (.inl rfl)) (.inl rfl),
      fold_mul_fold E hd (k := 1) (l := 1) (.inr (.inl rfl)) (.inr (.inl rfl)),
      if_true, if_neg (show (1 : Fin 8) ≠ 0 by decide), if_neg (show (0 : Fin 8) ≠ 1 by decide),
      smul_zero, sub_zero, zero_sub, mul_neg, map_sub,
      map_neg, map_smul, smul_eq_mul, tr_fold E hd (k := 0) (.inl rfl),
      tr_fold E hd (k := 1) (.inr (.inl rfl)), ← hφ]
    linear_combination (φ * q ^ 2) * hphi
  have hS3 : L.tr (S * (S * S)) = φ ^ 3 * q ^ 2 := by
    have o45 := E.ortho (.inl 4) (.inl 5) 4 (by decide) h4.1 h5.1 1 (one_mem _)
    have o54 := E.ortho (.inl 5) (.inl 4) 4 (by decide) h5.1 h4.1 1 (one_mem _)
    rw [mul_one] at o45 o54
    simp only [hSdef, bottomDiff, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      o45, o54, E.proj_mul_proj h4.1, E.proj_mul_proj h5.1, smul_zero, sub_zero, zero_sub,
      mul_neg, map_sub, map_neg, map_smul, smul_eq_mul,
      tr_proj_four E (b := 4) (by tauto), tr_proj_four E (b := 5) (by tauto), if_true,
      if_neg (show (4 : Fin 8) ≠ 5 by decide), ← hφ]
    linear_combination (φ ^ 2 * q ^ 2) * hphi
  -- the pairing
  have hprod : L.tr (twoClick L Q * (star (twoClick L Q) * b)) =
      (q ^ 6)⁻¹ * ((φ ^ 2)⁻¹ * q ^ 3) ^ 3 * (φ ^ 2 * q ^ 2 + p ^ 2 * (φ ^ 3 * q ^ 2)) := by
    rw [hb, mul_smul_comm, mul_smul_comm, map_smul, smul_eq_mul, hTQs, hTQ]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_eq_mul, map_smul, add_mul, mul_add,
      hYS, hSY, hSY', hYS', smul_zero, add_zero, zero_add, map_add, hY3, hS3]
    linear_combination ((q ^ 6)⁻¹ * ((φ ^ 2)⁻¹ * q ^ 3) ^ 3 * p ^ 2 * φ ^ 3 * q ^ 2 *
      (p * conj p + 1)) * hunit
  rw [hprod] at htr
  -- a real number above `-1` of absolute value one
  set C : ℝ := (L.modulus⁻¹ ^ 2) ^ 5 / (1 + twoDTwoInv) ^ 6 with hC
  have hC0 : 0 < C := by
    have := L.modulus_pos
    positivity
  have hCc : (C : ℂ) = (q ^ 6)⁻¹ * ((φ ^ 2)⁻¹ * q ^ 3) ^ 3 * q ^ 2 := by
    simp only [hC, hφ, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_inv, ← hq]
    field_simp
  set a : ℝ := (r / C - (1 + twoDTwoInv) ^ 2) / (1 + twoDTwoInv) ^ 3 with ha
  have hC' : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC0.ne'
  have hpa : p ^ 2 = a := by
    simp only [ha, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one, ← hφ, ← htr]
    rw [eq_div_iff (pow_ne_zero 3 hphi0), eq_sub_iff_add_eq, eq_div_iff hC', hCc]
    ring
  have ha2 : a ^ 2 = 1 := by
    have h : (a : ℂ) * conj (a : ℂ) = 1 := by
      rw [← hpa, map_pow, ← mul_pow, hunit, one_pow]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul] at h
    rw [sq]
    exact_mod_cast h
  rcases mul_self_eq_one_iff.1 ((sq a).symm.trans ha2) with h | h
  · rw [hpa, h, Complex.ofReal_one]
  · rw [ha, div_eq_iff (by positivity), sub_eq_iff_eq_add, div_eq_iff hC0.ne'] at h
    nlinarith [mul_pos (mul_pos hC0 hi) (pow_pos (show (0 : ℝ) < 1 + twoDTwoInv by linarith) 2)]

end FarTopology.Subfactor

end
