import Canon.Lemmas.SmallIndexSubfactors.Duality.Rotation
import Canon.Lemmas.Subfactor.Chirality.CupVectors

/-!
# The half turn of a three-box through its single clicks

If `y` in `A 1 4` is the click of `x` in `A 0 3`, in the sense `y e 1 = d² x e 3 e 2 e 1`, and
`e 1 y = d² e 1 e 2 e 3 z` defines `z`, then the click of `z` is the rotation of `x` by half a
turn. No standard condition is used.

## Main results

* `SmallIndexSubfactors.rotation_three_eq`: the statement.
-/

open LambdaLattice

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {x y z t : 𝔄}

/-- The second click of `x`, multiplied by the Jones projection it reflects. -/
theorem mul_e_four (hy : y ∈ L.alg 1 4) (hz : z ∈ L.alg 0 3)
    (h : L.e 1 * y = ((L.modulus : ℂ) ^ 2) • (L.e 1 * L.e 2 * L.e 3 * z)) :
    y * L.e 4 = ((L.modulus : ℂ) ^ 2) • (L.shift z * L.e 2 * L.e 3 * L.e 4) := by
  have hs := (isShift_shift (L := L) hz).2
  rw [L.asc_succ, L.asc_succ, L.asc_succ, L.asc_succ, L.asc_zero, one_mul] at hs
  have hsm : L.shift z ∈ L.alg 2 5 := shift_mem hz
  have hc : L.e 1 * L.shift z = L.shift z * L.e 1 := L.e_mul_comm_of_mem' le_rfl le_rfl hsm
  have hcz : L.e 4 * z = z * L.e 4 := L.e_mul_comm_of_mem le_rfl hz
  set D := y * L.e 4 - ((L.modulus : ℂ) ^ 2) • (L.shift z * L.e 2 * L.e 3 * L.e 4) with hD
  have hem : ∀ k, 2 ≤ k → k ≤ 4 → L.e k ∈ L.alg 1 5 := fun k hk hk' =>
    L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem k (by omega))
  have hDm : D ∈ L.alg 1 5 :=
    sub_mem (mul_mem (L.alg_mono _ _ _ _ le_rfl (by omega) hy) (hem 4 (by omega) le_rfl))
      (StarSubalgebra.smul_mem _ (mul_mem (mul_mem (mul_mem
        (L.alg_mono _ _ _ _ (by omega) le_rfl hsm) (hem 2 le_rfl (by omega)))
        (hem 3 (by omega) (by omega))) (hem 4 (by omega) le_rfl)) _)
  have h0 : L.e 1 * D = 0 := by
    rw [hD, mul_sub, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc,
      show L.e 1 * (L.shift z * L.e 2 * L.e 3 * L.e 4) =
        L.shift z * (L.e 1 * L.e 2 * L.e 3 * L.e 4) by simp only [← mul_assoc, hc],
      hs, mul_assoc _ z, ← hcz, ← mul_assoc, sub_self]
  have h1 : star D * L.e 1 = 0 := by
    simpa [star_mul, (L.e_isStarProjection 1 le_rfl).isSelfAdjoint.star_eq] using congrArg star h0
  exact sub_eq_zero.1
    (star_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero' le_rfl (star_mem hDm) h1))

/-- The descending word from the fifth Jones projection before three alternate ones. -/
theorem descWord_five :
    L.e 5 * L.e 4 * L.e 3 * (L.e 2 * L.e 4 * (L.e 1 * L.e 3 * L.e 5)) =
      (((L.modulus : ℂ)⁻¹ ^ 2) * ((L.modulus : ℂ)⁻¹ ^ 2)) •
        (L.e 2 * (L.e 1 * L.e 3 * L.e 5)) := by
  set l : ℂ := (L.modulus : ℂ)⁻¹ ^ 2
  have e' : ∀ a b, 1 ≤ a → a + 2 ≤ b → L.e b * L.e a = L.e a * L.e b := fun a b ha hb =>
    L.e_mul_comm_of_mem (show a + 1 + 1 ≤ b by omega) (L.e_mem a ha)
  calc _ = L.e 5 * (L.e 4 * L.e 3 * L.e 4) * L.e 2 * (L.e 1 * L.e 3 * L.e 5) := by
        rw [← e' 2 4 (by omega) le_rfl]; simp only [mul_assoc]
    _ = l • (L.e 5 * L.e 4 * L.e 2 * (L.e 1 * L.e 3 * L.e 5)) := by
        rw [show L.e 4 * L.e 3 * L.e 4 = l • L.e 4 from L.e_succ_mul_e_mul_e_succ 3 (by omega)]
        simp only [mul_smul_comm, smul_mul_assoc]
    _ = l • (L.e 2 * L.e 1 * L.e 5 * L.e 4 * (L.e 3 * L.e 5)) := by
        congr 1
        simp only [mul_assoc]
        simp only [← mul_assoc]
        rw [mul_assoc (L.e 5), e' 2 4 (by omega) le_rfl, ← mul_assoc, e' 2 5 (by omega)
          (by omega),
          mul_assoc _ (L.e 4) (L.e 1), e' 1 4 le_rfl (by omega), ← mul_assoc,
          mul_assoc (L.e 2) (L.e 5), e' 1 5 le_rfl (by omega), ← mul_assoc]
    _ = l • (L.e 2 * L.e 1 * (L.e 5 * L.e 4 * L.e 5) * L.e 3) := by
        rw [← e' 3 5 (by omega) le_rfl]; simp only [mul_assoc]
    _ = (l * l) • (L.e 2 * (L.e 1 * L.e 3 * L.e 5)) := by
        rw [show L.e 5 * L.e 4 * L.e 5 = l • L.e 5 from L.e_succ_mul_e_mul_e_succ 4 (by omega),
          mul_smul_comm, smul_mul_assoc, smul_smul]
        congr 1
        rw [mul_assoc _ (L.e 5), e' 3 5 (by omega) le_rfl]
        simp only [mul_assoc]

/-- The descending word from the fourth Jones projection before three alternate ones. -/
theorem descWord_four :
    L.e 4 * L.e 3 * L.e 2 * (L.e 1 * L.e 3 * L.e 5) =
      ((L.modulus : ℂ)⁻¹ ^ 2) • (L.e 1 * (L.e 4 * L.e 3 * L.e 5)) := by
  set l : ℂ := (L.modulus : ℂ)⁻¹ ^ 2
  have e' : ∀ a b, 1 ≤ a → a + 2 ≤ b → L.e b * L.e a = L.e a * L.e b := fun a b ha hb =>
    L.e_mul_comm_of_mem (show a + 1 + 1 ≤ b by omega) (L.e_mem a ha)
  calc _ = L.e 4 * (L.e 3 * L.e 2 * L.e 3) * L.e 1 * L.e 5 := by
        rw [← e' 1 3 le_rfl le_rfl]; simp only [mul_assoc]
    _ = l • (L.e 4 * (L.e 3 * L.e 1) * L.e 5) := by
        rw [show L.e 3 * L.e 2 * L.e 3 = l • L.e 3 from L.e_succ_mul_e_mul_e_succ 2 (by omega),
          mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_assoc (L.e 4) (L.e 3)]
    _ = _ := by
        rw [e' 1 3 le_rfl le_rfl, ← mul_assoc (L.e 4), e' 1 4 le_rfl (by omega)]
        simp only [mul_assoc]

/-- The word below the three-step Jones projection. -/
theorem shift_mul_word (hy : y * L.e 1 = ((L.modulus : ℂ) ^ 2) • (x * L.e 3 * L.e 2 * L.e 1))
    (hz : y * L.e 4 = ((L.modulus : ℂ) ^ 2) • (L.shift z * L.e 2 * L.e 3 * L.e 4))
    (ht : t * L.e 1 = ((L.modulus : ℂ) ^ 2) • (z * L.e 3 * L.e 2 * L.e 1)) :
    L.shift t * L.e 3 * (L.e 2 * L.e 4 * (L.e 1 * L.e 3 * L.e 5)) =
      x * L.e 3 * (L.e 2 * L.e 4 * (L.e 1 * L.e 3 * L.e 5)) := by
  set l : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hl
  set c : ℂ := (L.modulus : ℂ) ^ 2
  have hcl : c * l = 1 := modulus_sq_mul_inv_sq (L := L)
  have e' : ∀ a b, 1 ≤ a → a + 2 ≤ b → L.e b * L.e a = L.e a * L.e b := fun a b ha hb =>
    L.e_mul_comm_of_mem (show a + 1 + 1 ≤ b by omega)
      (L.e_mem a ha)
  have t3 : L.shift t * L.e 3 = c • (L.shift z * L.e 5 * L.e 4 * L.e 3) := by
    have := congrArg L.shift ht
    simpa only [shift_mul, shift_smul, shift_e (k := 1) le_rfl, shift_e (k := 2) one_le_two,
      shift_e (k := 3) (by omega : 1 ≤ 3)] using this
  have w1 := descWord_five (L := L)
  rw [← hl] at w1
  have w2 : L.shift z * L.e 2 = c • (y * L.e 4 * L.e 3 * L.e 2) := by
    have hw : L.e 2 * L.e 3 * L.e 4 * L.e 3 * L.e 2 = (l * l) • L.e 2 := by
      rw [mul_assoc _ (L.e 4) (L.e 3), mul_assoc (L.e 2) (L.e 3),
        show L.e 3 * (L.e 4 * L.e 3) = l • L.e 3 by
          rw [← mul_assoc]; exact L.e_mul_e_succ_mul_e 3 (by omega),
        mul_smul_comm, smul_mul_assoc,
        show L.e 2 * L.e 3 * L.e 2 = l • L.e 2 from L.e_mul_e_succ_mul_e 2 (by omega), smul_smul]
    rw [hz, smul_mul_assoc, smul_mul_assoc, smul_smul,
      show L.shift z * L.e 2 * L.e 3 * L.e 4 * L.e 3 * L.e 2 =
        L.shift z * (L.e 2 * L.e 3 * L.e 4 * L.e 3 * L.e 2) by simp only [mul_assoc],
      hw, mul_smul_comm, smul_smul, show c * c * (l * l) = 1 by
        linear_combination (c * l + 1) * hcl,
      one_smul]
  have w3 := descWord_four (L := L)
  rw [← hl] at w3
  have w4 : L.e 3 * L.e 2 * L.e 1 * (L.e 4 * L.e 3 * L.e 5) =
      L.e 3 * (L.e 2 * L.e 4 * (L.e 1 * L.e 3 * L.e 5)) := by
    rw [mul_assoc (L.e 4), ← mul_assoc _ (L.e 4), mul_assoc _ (L.e 1) (L.e 4),
      ← e' 1 4 le_rfl (by omega)]
    simp only [mul_assoc]
  calc L.shift t * L.e 3 * (L.e 2 * L.e 4 * (L.e 1 * L.e 3 * L.e 5))
      = c • (L.shift z * (L.e 5 * L.e 4 * L.e 3 *
          (L.e 2 * L.e 4 * (L.e 1 * L.e 3 * L.e 5)))) := by
        rw [t3]; simp only [smul_mul_assoc, mul_assoc]
    _ = (c * (l * l) * c) • (y * (L.e 4 * L.e 3 * L.e 2 * (L.e 1 * L.e 3 * L.e 5))) := by
        rw [w1, mul_smul_comm, ← mul_assoc, w2, smul_mul_assoc, smul_smul, smul_smul]
        simp only [mul_assoc]
    _ = l • (y * L.e 1 * (L.e 4 * L.e 3 * L.e 5)) := by
        rw [w3, show c * (l * l) * c = 1 by linear_combination (c * l + 1) * hcl, one_smul,
          mul_smul_comm, ← mul_assoc]
    _ = _ := by
        rw [hy, smul_mul_assoc, smul_smul, mul_comm l, hcl, one_smul,
          show x * L.e 3 * L.e 2 * L.e 1 * (L.e 4 * L.e 3 * L.e 5) =
            x * (L.e 3 * L.e 2 * L.e 1 * (L.e 4 * L.e 3 * L.e 5)) by simp only [mul_assoc],
          w4]
        simp only [mul_assoc]

/-- **The half turn is two clicks after one.** -/
theorem rotation_three_eq (hyA : y ∈ L.alg 1 4) (hzA : z ∈ L.alg 0 3) (htA : t ∈ L.alg 1 4)
    (hy : y * L.e 1 = ((L.modulus : ℂ) ^ 2) • (x * L.e 3 * L.e 2 * L.e 1))
    (hz : L.e 1 * y = ((L.modulus : ℂ) ^ 2) • (L.e 1 * L.e 2 * L.e 3 * z))
    (ht : t * L.e 1 = ((L.modulus : ℂ) ^ 2) • (z * L.e 3 * L.e 2 * L.e 1)) :
    rotation L 3 x = t := by
  refine rotation_eq ?_
  rw [show 3 / 2 = 1 from rfl, Function.iterate_one]
  refine (reflect_eq_of_mul_multiJones_eq (shift_mem htA) ?_).symm
  have key := shift_mul_word hy (mul_e_four hyA hzA hz) ht
  have e' : ∀ a b, 1 ≤ a → a + 2 ≤ b → L.e b * L.e a = L.e a * L.e b := fun a b ha hb =>
    L.e_mul_comm_of_mem (show a + 1 + 1 ≤ b by omega)
      (L.e_mem a ha)
  obtain ⟨r, hr⟩ : ∃ r, L.multiJones 3 =
      L.e 3 * (L.e 2 * L.e 4 * (L.e 1 * L.e 3 * L.e 5)) * r := by
    have h1 : L.multiJones 1 = L.e 1 := by
      rw [L.multiJones_succ, L.multiJones_zero, L.asc_succ, L.asc_zero, one_mul, pow_zero,
        one_smul, mul_one, (L.e_isStarProjection 1 le_rfl).isSelfAdjoint.star_eq,
        (L.e_isStarProjection 1 le_rfl).isIdempotentElem.eq]
    refine ⟨(((L.modulus : ℂ) ^ 2) ^ 2 * ((L.modulus : ℂ) ^ 2) ^ 1) •
      (star (L.asc 1 2) * star (L.asc 2 3)), ?_⟩
    rw [L.multiJones_succ, L.multiJones_succ, h1, mul_smul_comm, smul_mul_assoc, smul_smul,
      mul_smul_comm]
    congr 1
    simp only [L.asc_succ, L.asc_zero, one_mul, show 1 + 1 + 1 = 3 from rfl,
      show 2 + 1 + 1 = 4 from rfl, show 2 + 2 + 1 = 5 from rfl, show 1 + 0 + 1 = 2 from rfl]
    simp only [← mul_assoc]
    congr 2
    rw [mul_assoc _ (L.e 5) (L.e 2), e' 2 5 (by omega) (by omega), ← mul_assoc,
      mul_assoc _ (L.e 4) (L.e 2), e' 2 4 (by omega) le_rfl, ← mul_assoc,
      mul_assoc _ (L.e 5) (L.e 3), e' 3 5 (by omega) le_rfl, ← mul_assoc,
      mul_assoc _ (L.e 5) (L.e 1), e' 1 5 le_rfl (by omega), ← mul_assoc,
      mul_assoc _ (L.e 3) (L.e 1), e' 1 3 le_rfl le_rfl, ← mul_assoc]
  rw [hr, ← mul_assoc, ← mul_assoc, key]
  simp only [mul_assoc]

end SmallIndexSubfactors
