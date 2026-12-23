import Canon.NumberTheory.ClassFieldTheory.SecondInequality
import Mathlib.Analysis.Real.Sqrt

open IsDedekindDomain HeightOneSpectrum NumberField

/-- The finite primes of `ℚ` above `2` (helper: the finite part of `S = S_∞ ∪ {2}`). -/
noncomputable def primesAboveTwo : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
  (Ideal.finite_factors (I := Ideal.span {(2 : 𝓞 ℚ)}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    intro h
    have := congrArg (algebraMap (𝓞 ℚ) ℚ) h
    simp at this)).toFinset

/-- The idèle of `ℚ` equal to `-1` at the real place and to `1` at every finite prime. -/
noncomputable def minusOneAtInfinity : IdeleGroup ℚ := (fun _ => -1, 1)

/-- Degenerate exponent: `K(B^{1/0}) = K`.
Original citation: Milne (2020), Class Field Theory, §6.
See more: Kedlaya, Notes on class field theory, §7.4, 'An algebraic approach to the Second
Inequality'; Cohen and Stevenhagen, Computational class field theory, arXiv:0802.3843; Baril
Boudreau and Perucca, Kummer theory for function fields, arXiv:2407.10783.
Catalogue: nt-con-the-kummer-extension-m-k-u-s-1-p. -/
theorem radicalAdjoin_zero (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] (B : Subgroup Kˣ) :
    IntermediateField.radicalAdjoin K Ω 0 B = ⊥ := by
  simp [IntermediateField.radicalAdjoin]

/-- For `K = ℚ`, `p = 2` and `S = S_∞`, the `S`-unit `-1` has the square root `i`, so
`i ∈ M = ℚ[U(S_∞)^{1/2}] = ℚ(i) ⊆ ℂ`.
Original citation: Milne (2020), Class Field Theory, §6.
See more: Kedlaya, Notes on class field theory, §7.4, 'An algebraic approach to the Second
Inequality'; Cohen and Stevenhagen, Computational class field theory, arXiv:0802.3843.
Catalogue: nt-con-the-kummer-extension-m-k-u-s-1-p. -/
theorem I_mem_sUnitKummerExtension_rat :
    Complex.I ∈ sUnitKummerExtension ℚ ℂ 2 ∅ := by
  unfold sUnitKummerExtension IntermediateField.radicalAdjoin
  refine IntermediateField.subset_adjoin _ _ ⟨two_ne_zero, -1, fun v _ => ?_, by simp⟩
  simp

/-- For `K = ℚ`, `p = 2` and `S = S_∞ ∪ {2}`, `2` is an `S`-unit, so `√2 ∈ M`.
Original citation: Milne (2020), Class Field Theory, §6.
See more: Kedlaya, Notes on class field theory, §7.4, 'An algebraic approach to the Second
Inequality'; Cohen and Stevenhagen, Computational class field theory, arXiv:0802.3843.
Catalogue: nt-con-the-kummer-extension-m-k-u-s-1-p. -/
theorem sqrt_two_mem_sUnitKummerExtension_rat :
    ((Real.sqrt 2 : ℝ) : ℂ) ∈ sUnitKummerExtension ℚ ℂ 2 primesAboveTwo := by
  unfold sUnitKummerExtension IntermediateField.radicalAdjoin
  refine IntermediateField.subset_adjoin _ _
    ⟨two_ne_zero, Units.mk0 2 two_ne_zero, fun v hv => ?_, ?_⟩
  · have h2 : (2 : 𝓞 ℚ) ∉ v.asIdeal := fun h => hv <| by
      simp only [primesAboveTwo, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
      exact Ideal.dvd_span_singleton.2 h
    rw [Units.val_mk0, ← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 2, valuation_of_algebraMap,
      intValuation_eq_one_iff]
    exact h2
  · rw [Units.val_mk0, map_ofNat, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two,
      Complex.ofReal_ofNat]

open scoped Classical in
/-- For `p = 1` every component is a `p`-th power, and `E = I_{S ∪ T}`.
Original citation: Milne (2020), Class Field Theory, Lemma 6.4.
See more: Sharifi, Algebraic Number Theory, §13.8, display before Lemma 13.8.1; Sutherland, 18.785
Number Theory I (Fall 2021), Lecture 28.
Catalogue: nt-con-the-subgroup-e-i-k-of-local-power-full-unit-conditions-at-s. -/
theorem localConditionSubgroup_one (K : Type*) [Field K] [NumberField K]
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    IdeleGroup.localConditionSubgroup K 1 S T = IdeleGroup.supportedOn K (S ∪ T) := by
  ext a
  constructor
  · rintro ⟨-, -, h⟩ v hv
    exact h v (fun hS => hv (Finset.mem_union_left _ hS))
      (fun hT => hv (Finset.mem_union_right _ hT))
  · intro h
    exact ⟨fun w => MonoidHom.mem_range.2 ⟨_, pow_one _⟩,
      fun v _ => MonoidHom.mem_range.2 ⟨_, pow_one _⟩, fun v hS hT => h v (by simp [hS, hT])⟩

/-- The infinite places lie in `S`: for `K = ℚ`, `p = 2`, the idèle that is `-1` at the real
place (not a square in `ℝ`) and `1` elsewhere is not in `E`, even with `S_fin = T = ∅`.
Original citation: Milne (2020), Class Field Theory, Lemma 6.4.
See more: Sharifi, Algebraic Number Theory, §13.8.
Catalogue: nt-con-the-subgroup-e-i-k-of-local-power-full-unit-conditions-at-s. -/
theorem minusOneAtInfinity_not_mem_localConditionSubgroup :
    minusOneAtInfinity ∉ IdeleGroup.localConditionSubgroup ℚ 2 ∅ ∅ := by
  rintro ⟨h, -, -⟩
  obtain ⟨y, hy⟩ := MonoidHom.mem_range.1 (h Rat.infinitePlace)
  have h' : ((y : Rat.infinitePlace.Completion)) ^ 2 = -1 := by
    simpa [minusOneAtInfinity] using congrArg Units.val hy
  have h'' := congrArg
    (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) h'
  rw [map_pow, map_neg, map_one] at h''
  nlinarith [sq_nonneg
    (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace (y : _))]

open scoped Classical in
/-- Imposing the `p`-th power condition at the primes of `T` as well shrinks `E`:
`E(S ∪ T, ∅) ≤ E(S, T)`.
Original citation: Milne (2020), Class Field Theory, Lemma 6.4.
See more: Sharifi, Algebraic Number Theory, §13.8, display before Lemma 13.8.1; Sutherland, 18.785
Number Theory I (Fall 2021), Lecture 28.
Catalogue: nt-con-the-subgroup-e-i-k-of-local-power-full-unit-conditions-at-s. -/
theorem localConditionSubgroup_union_le (K : Type*) [Field K] [NumberField K] (p : ℕ)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    IdeleGroup.localConditionSubgroup K p (S ∪ T) ∅ ≤
      IdeleGroup.localConditionSubgroup K p S T := by
  rintro a ⟨hinf, hST, hout⟩
  exact ⟨hinf, fun v hv => hST v (Finset.mem_union_left _ hv),
    fun v hS hT => hout v (by simp [hS, hT]) (by simp)⟩
