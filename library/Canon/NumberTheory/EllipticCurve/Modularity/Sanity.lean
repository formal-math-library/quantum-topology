import Canon.NumberTheory.EllipticCurve.Modularity

open Complex

noncomputable section

namespace WeierstrassCurve

/-- The curve `y² = x³ + x` over `ℝ`. -/
def curveXCubedPlusX : WeierstrassCurve ℝ := ⟨0, 0, 0, 1, 0⟩

/-- The curve `y² = x³ + 2` over `ℚ`. -/
def curveXCubedPlusTwo : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 2⟩

/-- `(i, 0)` is a nonsingular point of `y² = x³ + x` over `ℂ`. -/
theorem curveXCubedPlusX_nonsingular_I :
    (curveXCubedPlusX.toAffine.baseChange ℂ).Nonsingular I 0 := by
  rw [Affine.nonsingular_iff']
  simp only [Affine.equation_iff', Affine.baseChange, baseChange, toAffine, map_a₁, map_a₂,
    map_a₃, map_a₄, map_a₆, curveXCubedPlusX, map_zero, map_one]
  exact ⟨by linear_combination (-I) * I_sq,
    Or.inl fun h => (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination h + 3 * I_sq)⟩

/-- `(-i, 0)` is a nonsingular point of `y² = x³ + x` over `ℂ`. -/
theorem curveXCubedPlusX_nonsingular_neg_I :
    (curveXCubedPlusX.toAffine.baseChange ℂ).Nonsingular (-I) 0 := by
  rw [Affine.nonsingular_iff']
  simp only [Affine.equation_iff', Affine.baseChange, baseChange, toAffine, map_a₁, map_a₂,
    map_a₃, map_a₄, map_a₆, curveXCubedPlusX, map_zero, map_one]
  exact ⟨by linear_combination I * I_sq,
    Or.inl fun h => (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination h + 3 * I_sq)⟩

/-- `(i, 0)` is a `2`-torsion point of `y² = x³ + x` over `ℂ`
(Mathlib's `AddSubgroup.torsionBy`). -/
theorem some_I_mem_torsionBy_two :
    Affine.Point.some I 0 curveXCubedPlusX_nonsingular_I ∈
      AddSubgroup.torsionBy (curveXCubedPlusX.toAffine.baseChange ℂ).Point (2 : ℕ) := by
  refine AddSubgroup.torsionBy.nsmul_iff.2 ?_
  rw [two_nsmul]
  exact Affine.Point.add_self_of_Y_eq
    (by simp [Affine.negY, Affine.baseChange, baseChange, curveXCubedPlusX])

/-- `(0, √2)` is a nonsingular point of `y² = x³ + 2` over `ℂ`. -/
theorem curveXCubedPlusTwo_nonsingular :
    (curveXCubedPlusTwo.toAffine.baseChange ℂ).Nonsingular 0 (Real.sqrt 2 : ℂ) := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [Affine.nonsingular_iff']
  simp only [Affine.equation_iff', Affine.baseChange, baseChange, toAffine, map_a₁, map_a₂,
    map_a₃, map_a₄, map_a₆, curveXCubedPlusTwo, map_zero, map_ofNat]
  exact ⟨by linear_combination hs2, Or.inr fun h => hs0 (by linear_combination h / 2)⟩

/-- The flex `(0, √2)` of `y² = x³ + 2` is a `3`-torsion point over `ℂ`: the tangent there is
horizontal, so `2P = (0, -√2) = -P`. -/
theorem curveXCubedPlusTwo_mem_torsionBy_three :
    Affine.Point.some 0 _ curveXCubedPlusTwo_nonsingular ∈
      AddSubgroup.torsionBy (curveXCubedPlusTwo.toAffine.baseChange ℂ).Point (3 : ℕ) := by
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hy : ((Real.sqrt 2 : ℝ) : ℂ) ≠
      (curveXCubedPlusTwo.toAffine.baseChange ℂ).negY 0 (Real.sqrt 2 : ℂ) := by
    intro h
    simp only [Affine.negY, Affine.baseChange, baseChange, toAffine, map_a₁, map_a₃,
      curveXCubedPlusTwo, map_zero] at h
    exact hs0 (by linear_combination h / 2)
  have h2 : Affine.Point.some _ _ curveXCubedPlusTwo_nonsingular +
      Affine.Point.some _ _ curveXCubedPlusTwo_nonsingular =
        -Affine.Point.some _ _ curveXCubedPlusTwo_nonsingular := by
    rw [Affine.Point.add_self_of_Y_ne' hy, neg_inj, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy]
    simp [Affine.addX, Affine.negAddY, Affine.baseChange, baseChange, curveXCubedPlusTwo]
  refine AddSubgroup.torsionBy.nsmul_iff.2 ?_
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul, h2, neg_add_cancel]

/-- Characterisation: on a solution `aˡ + bˡ = cˡ` of Fermat's equation the Frey curve has
discriminant `Δ = 16(abc)^{2ℓ}` (here `16((abc)ˡ)²`).
Catalogue: nt-con-frey-curve. -/
theorem fermatFreyCurve_Δ_of_add_eq {R : Type*} [CommRing R] {a b c : R} {ℓ : ℕ}
    (h : a ^ ℓ + b ^ ℓ = c ^ ℓ) : (fermatFreyCurve a b ℓ).Δ = 16 * ((a * b * c) ^ ℓ) ^ 2 := by
  have hΔ : (fermatFreyCurve a b ℓ).Δ = 16 * (a ^ ℓ * b ^ ℓ * (a ^ ℓ + b ^ ℓ)) ^ 2 := by
    simp only [fermatFreyCurve, freyCurveAB, freyCurve, Δ, b₂, b₄, b₆, b₈]
    ring
  rw [hΔ, h]
  ring

/-- The Frey curve of the Pythagorean triple `3² + 4² = 5²`,
`y² = x(x - 9)(x + 16)`, has `Δ = 16 · 3600² = 207360000`.
Catalogue: nt-con-frey-curve. -/
theorem fermatFreyCurve_three_four_two_Δ : (fermatFreyCurve (3 : ℚ) 4 2).Δ = 207360000 := by
  simp only [fermatFreyCurve, freyCurveAB, freyCurve, Δ, b₂, b₄, b₆, b₈]
  norm_num

/-- The three points `(0, 0)`, `(aˡ, 0)`, `(-bˡ, 0)` lie on the Frey curve (the roots of
`x(x - aˡ)(x + bˡ)`). Catalogue: nt-con-frey-curve. -/
theorem fermatFreyCurve_equation_two_torsion {R : Type*} [CommRing R] (a b : R) (ℓ : ℕ) :
    (fermatFreyCurve a b ℓ).toAffine.Equation 0 0 ∧
      (fermatFreyCurve a b ℓ).toAffine.Equation (a ^ ℓ) 0 ∧
        (fermatFreyCurve a b ℓ).toAffine.Equation (-b ^ ℓ) 0 := by
  simp only [Affine.equation_iff, fermatFreyCurve, freyCurveAB, freyCurve]
  exact ⟨by ring, by ring, by ring⟩

/-- Characterisation of `E[2]` for the Frey curve over `ℂ` (Mathlib's `AddSubgroup.torsionBy`):
an affine `2`-torsion point has `y = 0` and `x ∈ {0, aˡ, -bˡ}`, all rational.
Catalogue: nt-def-torsion-subgroup-of-an-elliptic-curve. -/
theorem fermatFreyCurve_two_torsion_coords (a b : ℚ) (ℓ : ℕ) {x y : ℂ}
    (h : ((fermatFreyCurve a b ℓ).toAffine.baseChange ℂ).Nonsingular x y)
    (hP : Affine.Point.some x y h ∈
      AddSubgroup.torsionBy ((fermatFreyCurve a b ℓ).toAffine.baseChange ℂ).Point (2 : ℕ)) :
    y = 0 ∧ (x = 0 ∨ x = algebraMap ℚ ℂ a ^ ℓ ∨ x = -(algebraMap ℚ ℂ b ^ ℓ)) := by
  have h2 := AddSubgroup.torsionBy.nsmul_iff.1 hP
  rw [two_nsmul] at h2
  have hy : y = ((fermatFreyCurve a b ℓ).toAffine.baseChange ℂ).negY x y := by
    by_contra hne
    rw [Affine.Point.add_self_of_Y_ne hne] at h2
    exact Affine.Point.some_ne_zero _ h2
  have heq := ((Affine.nonsingular_iff x y).1 h).1
  rw [Affine.equation_iff] at heq
  simp only [Affine.negY, Affine.baseChange, baseChange, toAffine, map_a₁, map_a₂, map_a₃, map_a₄,
    map_a₆, fermatFreyCurve, freyCurveAB, freyCurve, map_neg, map_add, map_mul, map_pow,
    map_zero] at heq hy
  have hy0 : y = 0 := by linear_combination hy / 2
  refine ⟨hy0, ?_⟩
  subst hy0
  have hx : x * (x - algebraMap ℚ ℂ a ^ ℓ) * (x + algebraMap ℚ ℂ b ^ ℓ) = 0 := by
    linear_combination -heq
  rcases mul_eq_zero.1 hx with hx | hx
  · rcases mul_eq_zero.1 hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (sub_eq_zero.1 hx))
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hx))

/-- Degenerate case: `E[1] = 0` has no affine points, so `F(E[1]) = F`.
Catalogue: nt-def-torsion-subgroup-of-an-elliptic-curve. -/
theorem torsionField_one {F : Type*} [Field F] (E : WeierstrassCurve F) (K : Type*) [Field K]
    [Algebra F K] [DecidableEq K] : E.torsionField K 1 = ⊥ := by
  rw [torsionField, IntermediateField.adjoin_eq_bot_iff]
  rintro z ⟨x, y, h, hP, -⟩
  have h1 := AddSubgroup.torsionBy.nsmul_iff.1 hP
  rw [one_nsmul] at h1
  exact absurd h1 (Affine.Point.some_ne_zero h)

/-- The Frey curve has all its `2`-torsion rational, so its `2`-division field in `ℂ` is
`ℚ`: `ℚ(E[2]) = ℚ`, for every `a, b ∈ ℚ` and every `ℓ`.
Catalogue: nt-def-torsion-subgroup-of-an-elliptic-curve. -/
theorem torsionField_fermatFreyCurve_two (a b : ℚ) (ℓ : ℕ) :
    (fermatFreyCurve a b ℓ).torsionField ℂ 2 = ⊥ := by
  rw [torsionField, IntermediateField.adjoin_eq_bot_iff]
  rintro z ⟨x, y, h, hP, rfl | rfl⟩
  · refine IntermediateField.mem_bot.2 ?_
    rcases (fermatFreyCurve_two_torsion_coords a b ℓ h hP).2 with hx | hx | hx
    · exact ⟨0, by rw [map_zero, hx]⟩
    · exact ⟨a ^ ℓ, by rw [map_pow, hx]⟩
    · exact ⟨-b ^ ℓ, by rw [map_neg, map_pow, hx]⟩
  · refine IntermediateField.mem_bot.2 ⟨0, ?_⟩
    rw [map_zero, (fermatFreyCurve_two_torsion_coords a b ℓ h hP).1]

/-- The `2`-division field of `y² = x³ + x` over `ℝ`, inside `ℂ`, is all of `ℂ = ℝ(i)`
(the `2`-torsion point `(i, 0)` is not real).
Catalogue: nt-def-torsion-subgroup-of-an-elliptic-curve. -/
theorem curveXCubedPlusX_torsionField_two : curveXCubedPlusX.torsionField ℂ 2 = ⊤ := by
  have hI : I ∈ curveXCubedPlusX.torsionField ℂ 2 := by
    rw [torsionField]
    exact IntermediateField.subset_adjoin ℝ _
      ⟨I, 0, curveXCubedPlusX_nonsingular_I, some_I_mem_torsionBy_two, Or.inl rfl⟩
  refine eq_top_iff.2 fun z _ => ?_
  rw [← z.re_add_im, ← coe_algebraMap]
  exact add_mem (IntermediateField.algebraMap_mem _ _)
    (mul_mem (IntermediateField.algebraMap_mem _ _) hI)

/-- Agreement with `IntermediateField.adjoin`, and the `y`-coordinates count: `ℚ(√2) ⊆ ℚ(E[3])`
for `y² = x³ + 2`, from the `3`-torsion point `(0, √2)` (the `x`-coordinates of `E[3]`,
`0` and the roots of `x³ + 8`, only generate `ℚ(√-3)`, which does not contain `√2`).
Catalogue: nt-def-torsion-subgroup-of-an-elliptic-curve. -/
theorem adjoin_sqrt_two_le_torsionField_three :
    IntermediateField.adjoin ℚ {((Real.sqrt 2 : ℝ) : ℂ)} ≤ curveXCubedPlusTwo.torsionField ℂ 3 := by
  rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, torsionField]
  exact IntermediateField.subset_adjoin ℚ _
    ⟨0, _, curveXCubedPlusTwo_nonsingular, curveXCubedPlusTwo_mem_torsionBy_three, Or.inr rfl⟩

/-- Complex conjugation acts on `E[2]` of `y² = x³ + x` over `ℝ` by sending `(i, 0)` to
`(-i, 0)`; in particular `ρ̄_{E,2}` is not trivial.
Catalogue: nt-def-mod-galois-representation-of-an-elliptic-curve. -/
theorem modRepresentation_conj_I :
    (curveXCubedPlusX.modRepresentation ℂ 2 conjAe ⟨_, some_I_mem_torsionBy_two⟩ :
      (curveXCubedPlusX.toAffine.baseChange ℂ).Point) =
        Affine.Point.some (-I) 0 curveXCubedPlusX_nonsingular_neg_I := by
  change Affine.Point.map conjAe.toAlgHom (Affine.Point.some I 0 _) = _
  rw [Affine.Point.map_some, Affine.Point.some.injEq]
  simp

/-- Characterisation: as `E[2]` of the Frey curve is rational, `ρ̄_{E,2}` is trivial on
`Gal(ℂ/ℚ)` (its kernel contains the automorphisms fixing `ℚ(E[2]) = ℚ`).
Catalogue: nt-def-mod-galois-representation-of-an-elliptic-curve. -/
theorem modRepresentation_fermatFreyCurve_two (a b : ℚ) (ℓ : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (fermatFreyCurve a b ℓ).modRepresentation ℂ 2 σ = 1 := by
  refine LinearMap.ext fun P => Subtype.ext ?_
  obtain ⟨P, hP⟩ := P
  change Affine.Point.map σ.toAlgHom P = P
  cases P with
  | zero => rfl
  | some x y h =>
    obtain ⟨hy, hx⟩ := fermatFreyCurve_two_torsion_coords a b ℓ h hP
    rw [Affine.Point.map_some, Affine.Point.some.injEq]
    refine ⟨?_, by rw [hy, map_zero]⟩
    rcases hx with hx | hx | hx <;> rw [hx]
    · exact map_zero _
    · rw [map_pow, AlgHom.commutes]
    · rw [map_neg, map_pow, AlgHom.commutes]

end WeierstrassCurve
