import Canon.NumberTheory.DirichletCharacter.GaloisOrbit
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace DirichletCharacter.GaloisOrbitSanity

open DirichletCharacter Complex IntermediateField

/-- `χ₄` as a Dirichlet character modulo `4` with values in `ℂ`. -/
noncomputable def chi4C : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- The discrete logarithm to base `2` in `(ℤ/5ℤ)ˣ` (`2⁰ = 1`, `2¹ = 2`, `2² = 4`, `2³ = 3`),
and `0` at `0`. -/
def log5 (a : ZMod 5) : ℕ :=
  if a = 2 then 1 else if a = 3 then 3 else if a = 4 then 2 else 0

/-- `log5` turns products of units of `ZMod 5` into sums modulo `4`. -/
lemma log5_mul : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 →
    a * b ≠ 0 ∧ log5 (a * b) % 4 = (log5 a + log5 b) % 4 := by
  decide

/-- `log₂ 1 = 0` in `(ℤ/5ℤ)ˣ`. -/
lemma log5_one : log5 1 = 0 := by decide

/-- `log₂ 2 = 1` in `(ℤ/5ℤ)ˣ`. -/
lemma log5_two : log5 2 = 1 := by decide

/-- The character of order `4` modulo `5` over `ℂ` with `χ₅(2) = i`, that is,
`χ₅(a) = i ^ log₂ a` on units. -/
noncomputable def chi5 : DirichletCharacter ℂ 5 where
  toFun a := if a = 0 then 0 else I ^ log5 a
  map_one' := by
    change (if (1 : ZMod 5) = 0 then 0 else I ^ log5 1) = 1
    rw [if_neg (by decide), log5_one, pow_zero]
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    obtain ⟨hab, hlog⟩ := log5_mul a b ha hb
    simp only [if_neg ha, if_neg hb, if_neg hab, ← pow_add]
    rw [I_pow_eq_pow_mod, hlog, ← I_pow_eq_pow_mod]
  map_nonunit' a ha := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have h0 : a = 0 := by
      by_contra h
      exact ha (Ne.isUnit h)
    simp [h0]

/-- The defining formula of `χ₅`. -/
lemma chi5_apply (a : ZMod 5) : chi5 a = if a = 0 then 0 else I ^ log5 a := rfl

/-- The Teichmüller character `ω(a) = a` modulo `5` with values in `𝔽₅ = ZMod 5`. -/
def teich5 : DirichletCharacter (ZMod 5) 5 where
  toFun a := a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_nonunit' a ha := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    by_contra h
    exact ha (Ne.isUnit h)

/-- Complex conjugation as an automorphism of `ℂ` over `ℚ`. -/
noncomputable def conjQ : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ

/-- Complex conjugation sends `i` to `-i`. -/
lemma conjQ_I : conjQ I = -I := by
  simp [conjQ, AlgEquiv.restrictScalars_apply, Complex.conjAe_coe, Complex.conj_I]

/-- Every automorphism of `ℂ` over `ℚ` sends `i` to `±i`. -/
lemma aut_I (σ : ℂ ≃ₐ[ℚ] ℂ) : σ I = I ∨ σ I = -I := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, I_sq, map_neg, map_one]

/-- An automorphism fixing `i` fixes `χ₅`. -/
lemma smul_chi5_of_eq (σ : ℂ ≃ₐ[ℚ] ℂ) (h : σ I = I) : σ • chi5 = chi5 := by
  refine MulChar.ext' fun a => ?_
  change σ (chi5 a) = chi5 a
  rw [chi5_apply]
  split_ifs
  · exact map_zero σ
  · rw [map_pow, h]

/-- An automorphism sending `i` to `-i` sends `χ₅` to `χ₅³`. -/
lemma smul_chi5_of_eq_neg (σ : ℂ ≃ₐ[ℚ] ℂ) (h : σ I = -I) : σ • chi5 = chi5 ^ 3 := by
  refine MulChar.ext' fun a => ?_
  change σ (chi5 a) = (chi5 ^ 3) a
  rw [MulChar.pow_apply' _ (by norm_num), chi5_apply]
  split_ifs
  · simp
  · rw [map_pow, h, ← I_pow_three, ← pow_mul, ← pow_mul, mul_comm]

/-- A quadratic character has field of values `ℚ`. Here `χ₄` takes the values `0, ±1`,
so `ℚ(χ₄) = ℚ`.
Catalogue: nt-def-field-of-values-of-a-dirichlet-character. -/
theorem valueField_chi4C : valueField ℚ chi4C = ⊥ := by
  rw [valueField, adjoin_eq_bot_iff]
  rintro _ ⟨a, rfl⟩
  simp only [chi4C, MulChar.ringHomComp_apply, eq_intCast]
  rcases ZMod.isQuadratic_χ₄ a with h | h | h <;> rw [h] <;> simp

/-- A character of order `4` has field of values `ℚ(i)`. Here `χ₅` takes the values
`0, 1, i, -1, -i`, so `ℚ(χ₅) = ℚ(i)`.
Catalogue: nt-def-field-of-values-of-a-dirichlet-character. -/
theorem valueField_chi5 : valueField ℚ chi5 = ℚ⟮I⟯ := by
  apply le_antisymm
  · rw [valueField, adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    rw [chi5_apply]
    split_ifs
    · exact zero_mem _
    · exact pow_mem (mem_adjoin_simple_self ℚ I) _
  · rw [adjoin_simple_le_iff]
    exact subset_adjoin ℚ _ ⟨2, by rw [chi5_apply, if_neg (by decide), log5_two, pow_one]⟩

/-- Complex conjugation sends `χ₅` to the character with `(σχ₅)(2) = σ(i) = -i`. Under the trivial
action, or with `σ` applied to the argument rather than to the value, this would be `i`.
Catalogue: nt-def-galois-action-on-dirichlet-characters. -/
theorem conjQ_smul_chi5_two : (conjQ • chi5) 2 = -I := by
  change conjQ (chi5 2) = -I
  rw [chi5_apply, if_neg (by decide), log5_two, pow_one, conjQ_I]

/-- Complex conjugation sends `χ₅` to `χ₅³ = χ₅⁻¹`. This is the case `σ(ζ₄) = ζ₄³` of the Galois
action through the values of a character, for the order-`4` character `χ₅`. Under the trivial
action the left side would be `χ₅ ≠ χ₅³`.
Catalogue: nt-def-galois-action-on-dirichlet-characters. -/
theorem conjQ_smul_chi5 : conjQ • chi5 = chi5 ^ 3 :=
  smul_chi5_of_eq_neg conjQ conjQ_I

/-- Degenerate case: every automorphism of `ℂ` over `ℚ` fixes the rational-valued character `χ₄`,
whose values `0, ±1` lie in `ℚ`. An action that moved `χ₄` would not act through the values.
Catalogue: nt-def-galois-action-on-dirichlet-characters. -/
theorem smul_chi4C (σ : ℂ ≃ₐ[ℚ] ℂ) : σ • chi4C = chi4C := by
  refine MulChar.ext' fun a => ?_
  change σ (chi4C a) = chi4C a
  simp only [chi4C, MulChar.ringHomComp_apply, eq_intCast, map_intCast]

/-- `i` has order `4` as a unit of `ℂ`. -/
lemma orderOf_unit_I : orderOf (Units.mk0 I I_ne_zero) = 4 := by
  rw [← orderOf_units, Units.val_mk0, ← Complex.isPrimitiveRoot_I.eq_orderOf]

open scoped Classical in
/-- Correctness instance of Algorithm 4.30 in characteristic `0`. For `χ₅ ∈ D(5, ℂ)` with
`ζ = i` (order `4`), the algorithm's output `{χ₅, χ₅³}` is exactly the orbit of `χ₅` under
`Aut(ℂ/ℚ)`.
Catalogue: nt-con-algorithm-to-compute-the-galois-orbit-of-a-dirichlet-charact. -/
theorem galoisOrbitByPowers_chi5 :
    (galoisOrbitByPowers (Units.mk0 I I_ne_zero) chi5 : Set (DirichletCharacter ℂ 5)) =
      MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) chi5 := by
  have hA : (Finset.Ico 2 4).filter (fun a => a.Coprime 4) = {3} := by decide
  rw [galoisOrbitByPowers, orderOf_unit_I, if_pos ringChar.eq_zero, hA,
    Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton]
  ext ψ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨conjQ, smul_chi5_of_eq_neg conjQ conjQ_I⟩
  · rintro ⟨σ, rfl⟩
    rcases aut_I σ with h | h
    · exact Or.inl (smul_chi5_of_eq σ h)
    · exact Or.inr (smul_chi5_of_eq_neg σ h)

open scoped Classical in
/-- Algorithm 4.30 in characteristic `p = 5`: for the Teichmüller character `ω ∈ D(5, 𝔽₅)` with
`ζ = 2` (order `4`), `5 ≡ 1 (mod 4)`, so `r = 1` and the output is `{ω}`. This is the orbit,
since Frobenius fixes `𝔽₅`. The characteristic-`0` recipe would add `ω³ ≠ ω`.
Catalogue: nt-con-algorithm-to-compute-the-galois-orbit-of-a-dirichlet-charact. -/
theorem galoisOrbitByPowers_teich5 :
    galoisOrbitByPowers (⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ) teich5 = {teich5} := by
  have hζ : orderOf (⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ) = 4 :=
    (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, by decide⟩
  rw [galoisOrbitByPowers, ZMod.ringChar_zmod_n, if_neg (by norm_num), hζ,
    show ((5 : ℕ) : ZMod 4) = 1 by decide, orderOf_one, Finset.Ico_self, Finset.image_empty]
  rfl

/-- For `χ` primitive modulo `m`, `|g(χ)| = √m`. `χ₄` is primitive modulo `4`, and
`g(χ₄) = χ₄(1) i + χ₄(3) i³ = 2i` has absolute value `2 = √4`.
Catalogue: nt-def-gauss-sum-2. -/
theorem norm_stdGaussSum_chi4C : ‖stdGaussSum chi4C‖ = Real.sqrt 4 := by
  have h1 : ZMod.stdAddChar (1 : ZMod 4) = I := by
    have := ZMod.stdAddChar_coe (N := 4) 1
    simp only [Int.cast_one] at this
    rw [this]
    convert exp_pi_div_two_mul_I using 2
    push_cast
    ring
  have h3 : ZMod.stdAddChar (3 : ZMod 4) = -I := by
    rw [show (3 : ZMod 4) = 1 + 1 + 1 by decide, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul, h1, ← I_pow_three]
    ring
  have hτ : stdGaussSum chi4C = 2 * I := by
    rw [stdGaussSum, gaussSum, show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, h1, h3]
    simp only [chi4C, MulChar.ringHomComp_apply, eq_intCast]
    rw [show ZMod.χ₄ (0 : ZMod 4) = 0 by decide, show ZMod.χ₄ (1 : ZMod 4) = 1 by decide,
      show ZMod.χ₄ (2 : ZMod 4) = 0 by decide, show ZMod.χ₄ (3 : ZMod 4) = -1 by decide]
    push_cast
    ring
  rw [hτ, norm_mul, Complex.norm_I, mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  simp

end DirichletCharacter.GaloisOrbitSanity
