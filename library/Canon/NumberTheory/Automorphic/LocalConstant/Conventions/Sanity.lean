import Canon.Lemmas.ComplementaryLemmas.GodementJacquet.PointMass
import Canon.NumberTheory.Automorphic.GodementJacquet.Sanity
import Canon.NumberTheory.Automorphic.LocalConstant.Conventions
import Canon.RT.Witnesses.NumberTheory.Automorphic.GodementJacquet

universe u v

open CategoryTheory MonoidalCategory MeasureTheory Module Polynomial

noncomputable section

namespace AutomorphicLocalConstantConventionsSanity

section GodementJacquet

open Matrix.GeneralLinearGroup
open scoped WithZero

variable {n K V : Type*} [Fintype n] [DecidableEq n] [Field K] [Valued K ℤᵐ⁰]
  [MeasurableSpace (Matrix n n K)] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL n K) V}
  {ψ : AddChar K Circle} {μM : Measure (Matrix n n K)} {μ : Measure (GL n K)}

/-- The functional equation of Godement and Jacquet in the variable `s`, with the Laurent
polynomials `L(s, π)⁻¹ Z(φ, u; s)` evaluated at `t = q^{-s}`: for every test function `φ` and every
smooth endomorphism `u` of finite rank,
`L(1 - s, π̌)⁻¹ Z(φ̂, ǔ; 1 - s) = ε(s, π, ψ) L(s, π)⁻¹ Z(φ, u; s)`. -/
theorem godementJacquetEpsilon_functionalEquation [Finite (Valued.ResidueField K)]
    (D : ρ.GodementJacquetFactors ψ μM μ) {φ : Matrix n n K → ℂ} (hφ : φ ∈ Matrix.schwartzBruhat)
    {u : Module.End ℂ V} (hu : u ∈ ρ.smoothFiniteRankEnd) (s : ℂ) :
    ∑ᶠ k : ℤ, (HahnSeries.ofPowerSeries ℤ ℂ D.Lv *
        godementJacquetZeta μ (Matrix.fourierTransform ψ μM φ)
          fun g => ρ.coefficient u g⁻¹).coeff k *
        (Nat.card (Valued.ResidueField K) : ℂ) ^ (-(k * (1 - s))) =
      godementJacquetEpsilon D s *
        ∑ᶠ k : ℤ, (HahnSeries.ofPowerSeries ℤ ℂ D.L *
          godementJacquetZeta μ φ (ρ.coefficient u)).coeff k *
          (Nat.card (Valued.ResidueField K) : ℂ) ^ (-(k * s)) := by
  have hq : (Nat.card (Valued.ResidueField K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h := D.functional_equation φ hφ u hu
  rw [godementJacquetEpsilon, ← smul_eq_mul (D.ε * _), smul_finsum,
    ← finsum_comp_equiv ((Equiv.addRight D.exponent).trans (Equiv.neg ℤ))]
  refine finsum_congr fun m => ?_
  have hm := h (m + D.exponent)
  have e : -((((Equiv.addRight D.exponent).trans (Equiv.neg ℤ)) m : ℤ) * (1 - s)) =
      ((m + D.exponent : ℤ) : ℂ) + (-(D.exponent * s) + -(m * s)) := by
    change -(((-(m + D.exponent) : ℤ) : ℂ) * (1 - s)) = _
    push_cast
    ring
  rw [add_sub_cancel_right] at hm
  rw [e, Complex.cpow_add _ _ hq, Complex.cpow_add _ _ hq, Complex.cpow_intCast, ← mul_assoc,
    mul_comm (HahnSeries.coeff _ _)]
  refine (congrArg (· * _) hm).trans ?_
  rw [smul_eq_mul]
  ring

/-- The constant is that of the representation, the character and the measures: any two data of
local factors give the same function of `s`. -/
theorem godementJacquetEpsilon_eq (D D' : ρ.GodementJacquetFactors ψ μM μ) :
    godementJacquetEpsilon D = godementJacquetEpsilon D' := by
  have hε : D.ε = D'.ε := by
    obtain ⟨φ, hφ, u, hu, hZ⟩ := D.zeta_ne_zero
    have hL : HahnSeries.ofPowerSeries ℤ ℂ (D.L : PowerSeries ℂ) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective, Polynomial.coe_eq_zero_iff]
      intro h
      have h' := D.L_coeff_zero
      rw [h, Polynomial.coeff_zero] at h'
      exact zero_ne_one h'
    have hA := mt HahnSeries.coeff_order_eq_zero.mp (mul_ne_zero hL hZ)
    let k := HahnSeries.order (HahnSeries.ofPowerSeries ℤ ℂ D.L *
      godementJacquetZeta μ φ (ρ.coefficient u)) + D.exponent
    have h := D.functional_equation φ hφ u hu k
    have h' := D'.functional_equation φ hφ u hu k
    rw [← D.L_eq D', ← D.Lv_eq D', ← D.exponent_eq D', h, add_sub_cancel_right] at h'
    exact mul_right_cancel₀ hA h'
  funext s
  rw [godementJacquetEpsilon, godementJacquetEpsilon, hε, D.exponent_eq D']

/-- At `s = 1/2` nothing is added, and elsewhere the constant differs by `q^{a(1/2 - s)}`, with the
exponent `a(π, ψ)` of the whole representation and no further factor `n`. -/
theorem godementJacquetEpsilon_eq_half [Finite (Valued.ResidueField K)]
    (D : ρ.GodementJacquetFactors ψ μM μ) (s : ℂ) :
    godementJacquetEpsilon D s = (Nat.card (Valued.ResidueField K) : ℂ) ^
      (D.exponent * (1 / 2 - s)) * godementJacquetEpsilon D (1 / 2) := by
  have hq : (Nat.card (Valued.ResidueField K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [godementJacquetEpsilon, godementJacquetEpsilon, mul_left_comm, ← Complex.cpow_add _ _ hq]
  ring_nf

open RT.Witnesses.NumberTheory.Automorphic.GodementJacquet in
/-- Tate's case: for the trivial character of `GL_1` of the field of Laurent series over `𝔽₂` and
the residue character, of conductor `0`, the constant is `1` for every `s`. -/
theorem godementJacquetEpsilon_tateDatum (s : ℂ) : godementJacquetEpsilon tateDatum s = 1 := by
  rw [godementJacquetEpsilon, tateDatum]
  simp only [Int.cast_zero, zero_mul, neg_zero, Complex.cpow_zero, mul_one]

/-- For point masses at a matrix of `GL_n` with determinant of valuation `m` the exponent is `-2m`
for every `n`, and the constant is `q^{m(2s - 1)}`. -/
theorem godementJacquetEpsilon_pointMass [MeasurableSingletonClass (Matrix n n K)]
    [MeasurableSingletonClass (GL n K)] [Finite (Valued.ResidueField K)] {g₀ : GL n K} {m : ℤ}
    (hg : ∀ i j, Valued.v ((g₀ : Matrix n n K) i j) ≤ 1)
    (hg₀ : Valued.v (g₀ : Matrix n n K).det = WithZero.exp (-m)) {φ₀ : Matrix n n K → ℂ}
    (hφ₀ : φ₀ ∈ Matrix.schwartzBruhat) (h₀ : φ₀ g₀ ≠ 0) (s : ℂ) :
    godementJacquetEpsilon (ComplementaryLemmas.GodementJacquet.pointMass hg hg₀ hφ₀ h₀) s =
      (Nat.card (Valued.ResidueField K) : ℂ) ^ (m * (2 * s - 1)) := by
  have hq : (Nat.card (Valued.ResidueField K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [godementJacquetEpsilon]
  change (Nat.card (Valued.ResidueField K) : ℂ) ^ (-m) * _ = _
  rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ hq]
  congr 1
  change ((-m : ℤ) : ℂ) + -(((-(2 * m) : ℤ) : ℂ) * s) = _
  push_cast
  ring

end GodementJacquet

/-- On a Dirac measure `δ_x`, `⟨f, g⟩ = f(x) g(x)`. Catches a conjugated factor and a
normalisation of the measure.
Catalogue: rt-def-inner-product-notation-used-bilinear-pairing-functions. -/
theorem bilinearPairing_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x : X) (f g : X → ℂ) : bilinearPairing (Measure.dirac x) f g = f x * g x := by
  simp only [bilinearPairing, integral_dirac]

/-- No conjugation: `⟨i, i⟩ = -1` on a Dirac measure (a Hermitian product gives `1`).
Catalogue: rt-def-inner-product-notation-used-bilinear-pairing-functions. -/
theorem bilinearPairing_I :
    bilinearPairing (Measure.dirac (0 : ℕ)) (fun _ => Complex.I) (fun _ => Complex.I) = -1 := by
  rw [bilinearPairing_dirac]; exact Complex.I_mul_I

/-- The pairing is symmetric (a sesquilinear pairing is only conjugate-symmetric).
Catalogue: rt-def-inner-product-notation-used-bilinear-pairing-functions. -/
theorem bilinearPairing_comm {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜] (μ : Measure X)
    (f g : X → 𝕜) : bilinearPairing μ f g = bilinearPairing μ g f := by
  unfold bilinearPairing; congr 1; funext x; exact mul_comm _ _

/-- Degenerate: against the zero measure every pairing is `0`. Catches a pairing with a
constant or normalising term.
Catalogue: rt-def-inner-product-notation-used-bilinear-pairing-functions. -/
theorem bilinearPairing_zero_measure {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (f g : X → 𝕜) : bilinearPairing (0 : Measure X) f g = 0 := by
  simp only [bilinearPairing, integral_zero_measure]

/-- The group of order two. -/
abbrev G₂ := Multiplicative (ZMod 2)

instance : MeasurableSpace G₂ := ⊤

instance : MeasurableSingletonClass G₂ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `{1}` is a fundamental domain of `G₂` acting on itself (counting measure). -/
theorem isFundamentalDomain_top :
    IsFundamentalDomain (⊤ : Subgroup G₂) ({1} : Set G₂) Measure.count :=
  IsFundamentalDomain.mk' (measurableSet_singleton 1).nullMeasurableSet fun x =>
    ⟨⟨x⁻¹, Subgroup.mem_top _⟩,
      by simp only [Subgroup.smul_def, smul_eq_mul, inv_mul_cancel, Set.mem_singleton_iff],
      fun γ hγ => Subtype.ext (eq_inv_of_mul_eq_one_left
        (by simpa only [Subgroup.smul_def, smul_eq_mul, Set.mem_singleton_iff] using hγ))⟩

/-- For `Γ = G₂` and `𝓕 = {1}`, `⟨f₁, f₂⟩ = f₁(1) f₂(1)`: the integral over `Γ\G`, one point.
Catches integrating over all of `G` instead of `Γ\G` (gives `2 f₁(1) f₂(1)`).
Catalogue: rt-def-petersson-type-inner-product-automorphic-forms. -/
theorem automorphicBilinearPairing_top (f₁ f₂ : G₂ → ℂ)
    (hf₁ : ∀ γ ∈ (⊤ : Subgroup G₂), ∀ g, f₁ (γ * g) = f₁ g)
    (hf₂ : ∀ γ ∈ (⊤ : Subgroup G₂), ∀ g, f₂ (γ * g) = f₂ g) :
    automorphicBilinearPairing ⊤ Measure.count {1} isFundamentalDomain_top f₁ f₂ hf₁ hf₂ =
      f₁ 1 * f₂ 1 := by
  rw [automorphicBilinearPairing, Measure.restrict_singleton, Measure.count_singleton, one_smul,
    bilinearPairing_dirac]

/-- `⟨1, 1⟩ = vol(Γ\G) = 1` for `Γ = G₂` (the sum over `G₂` would give `2`).
Catalogue: rt-def-petersson-type-inner-product-automorphic-forms. -/
theorem automorphicBilinearPairing_top_one :
    automorphicBilinearPairing (⊤ : Subgroup G₂) Measure.count {1} isFundamentalDomain_top
      (fun _ => (1 : ℂ)) (fun _ => 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl) = 1 := by
  rw [automorphicBilinearPairing_top]; norm_num

/-- No conjugation: `⟨i, i⟩ = -1` for `Γ = G₂` (a Petersson product with conjugation gives `1`).
Catalogue: rt-def-petersson-type-inner-product-automorphic-forms. -/
theorem automorphicBilinearPairing_top_I :
    automorphicBilinearPairing (⊤ : Subgroup G₂) Measure.count {1} isFundamentalDomain_top
      (fun _ => Complex.I) (fun _ => Complex.I) (fun _ _ _ => rfl) (fun _ _ _ => rfl) = -1 := by
  rw [automorphicBilinearPairing_top]; exact Complex.I_mul_I

/-- The value does not depend on the fundamental domain: for `Γ` countable, `μ` invariant under
`Γ` and left translations measurable, any two fundamental domains `𝓕`, `𝓕'` give the same
pairing, so it is a pairing on `Γ\G`. Catches a definition whose value changes with `𝓕` (as
it did for a measure not invariant under `Γ`: `δ_1` on `G₂` gives `1` on `{1}`, `0` on the
other point).
Catalogue: rt-def-petersson-type-inner-product-automorphic-forms. -/
theorem automorphicBilinearPairing_indep {G 𝕜 : Type*} [Group G] [MeasurableSpace G] [RCLike 𝕜]
    (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [SMulInvariantMeasure Γ G μ]
    [MeasurableConstSMul Γ G] (𝓕 𝓕' : Set G)
    (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (h𝓕' : IsFundamentalDomain Γ 𝓕' μ) (f₁ f₂ : G → 𝕜)
    (hf₁ : ∀ γ ∈ Γ, ∀ g, f₁ (γ * g) = f₁ g) (hf₂ : ∀ γ ∈ Γ, ∀ g, f₂ (γ * g) = f₂ g) :
    automorphicBilinearPairing Γ μ 𝓕 h𝓕 f₁ f₂ hf₁ hf₂ =
      automorphicBilinearPairing Γ μ 𝓕' h𝓕' f₁ f₂ hf₁ hf₂ :=
  h𝓕.setIntegral_eq h𝓕' fun γ x => by
    simp only [Subgroup.smul_def, smul_eq_mul, hf₁ γ γ.2, hf₂ γ γ.2]

section RHom

variable (k : Type u) [Field k] {C : Type*} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasShift C ℤ]

/-- `⟨0, K'⟩ = 0` in every degree. Catches a carrier that is not `Hom` out of `K` (a constant
module, `Hom(K', K)` with the arguments swapped).
Catalogue: rt-not-rhom-pairing-notation-complexes-bun-k. -/
theorem rHomPairing_isZero_left {K : C} (hK : Limits.IsZero K) (K' : C) (n : ℤ) :
    Limits.IsZero (rHomPairing k K K' n) := by
  have : Subsingleton (K ⟶ (shiftFunctor C n).obj K') := ⟨hK.eq_of_src⟩
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of k (K ⟶ (shiftFunctor C n).obj K'))

/-- The identity of `K ≠ 0` gives a nonzero class in degree `1` of `⟨K, K[-1]⟩`, i.e. degree
`n` is `Hom(K, K'[n])`. Catches the shift convention `Hom(K, K'[-n])`.
Catalogue: rt-not-rhom-pairing-notation-complexes-bun-k. -/
theorem rHomPairing_shift_neg_one {K : C} (hK : ¬ Limits.IsZero K) :
    ¬ Limits.IsZero (rHomPairing k K ((shiftFunctor C (-1 : ℤ)).obj K) 1) := by
  intro h
  have : Subsingleton (K ⟶ (shiftFunctor C (1 : ℤ)).obj ((shiftFunctor C (-1 : ℤ)).obj K)) :=
    ModuleCat.subsingleton_of_isZero h
  let e : K ≅ (shiftFunctor C (1 : ℤ)).obj ((shiftFunctor C (-1 : ℤ)).obj K) :=
    ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by norm_num)).app K).symm
  have h0 : e.hom = 0 := Subsingleton.elim (α := K ⟶ _) _ _
  exact hK ((Limits.IsZero.iff_id_eq_zero K).2 (by rw [← e.hom_inv_id, h0, Limits.zero_comp]))

end RHom

section Sigma

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- `σ₁(A) = -tr A`. Catches reading the coefficient of `t^i` instead of `t^{r-i}`, and the
sign convention `det(A - t)`.
Catalogue: rt-not-elementary-symmetric-polynomials-coefficients-characteristic. -/
theorem charpolySigma_one [Nonempty n] (A : Matrix n n R) : A.charpolySigma 1 = -A.trace := by
  rw [Matrix.charpolySigma, if_pos (show 1 ≤ Fintype.card n from Fintype.card_pos),
    Matrix.trace_eq_neg_charpoly_coeff, neg_neg]

/-- `σ_r(A) = (-1)^r det A`. Catches the coefficient indexing `t^i`.
Catalogue: rt-not-elementary-symmetric-polynomials-coefficients-characteristic. -/
theorem charpolySigma_card (A : Matrix n n R) :
    A.charpolySigma (Fintype.card n) = (-1) ^ Fintype.card n * A.det := by
  rw [Matrix.charpolySigma, if_pos le_rfl, Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff,
    ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

/-- `σ_i(0) = 0` for `i ≥ 1`. Catches the coefficient indexing `t^i` (the leading
coefficient `1` would appear at `i = r`).
Catalogue: rt-not-elementary-symmetric-polynomials-coefficients-characteristic. -/
theorem charpolySigma_zero_matrix (i : ℕ) (hi : 1 ≤ i) :
    (0 : Matrix n n R).charpolySigma i = 0 := by
  unfold Matrix.charpolySigma
  split_ifs with h
  · rw [Matrix.charpoly_zero, Polynomial.coeff_X_pow, if_neg (by omega)]
  · rfl

/-- `σ_{r+1}(A) = 0`. Catches an unguarded `coeff (r - i)` (truncated subtraction returns the
constant coefficient `σ_r`).
Catalogue: rt-not-elementary-symmetric-polynomials-coefficients-characteristic. -/
theorem charpolySigma_succ_card (A : Matrix n n R) : A.charpolySigma (Fintype.card n + 1) = 0 :=
  if_neg (Nat.not_succ_le_self _)

end Sigma

section Det

variable {E : Type u} [Field E]

/-- `det V` is a line. Catches a carrier that is `V` itself or a wrong exterior degree.
Catalogue: rt-not-determinant-complex-galois-module. -/
theorem finrank_det {G : Type v} [Group G] (V : FDRep E G) : finrank E V.det = 1 := by
  change finrank E (⋀[E]^(finrank E V) V) = 1
  rw [exteriorPower.finrank_eq, Nat.choose_self]

/-- A scalar `c` on `V` acts by `c^{dim V}` on `det V`. Catches a trivial action on the line
(a carrier that forgets `ρ`).
Catalogue: rt-not-determinant-complex-galois-module. -/
theorem det_apply_of_eq_smul {G V : Type*} [Monoid G] [AddCommGroup V] [Module E V]
    (ρ : Representation E G V) (g : G) (c : E) (hg : ρ g = c • LinearMap.id) :
    Representation.det ρ g = c ^ finrank E V • LinearMap.id := by
  change exteriorPower.map _ (ρ g) = _
  rw [hg]
  ext m
  simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
    LinearMap.smul_apply, LinearMap.id_apply, Function.comp_def]
  rw [AlternatingMap.map_smul_univ (exteriorPower.ιMulti E _) (fun _ => c) m]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, SetLike.val_smul,
    exteriorPower.ιMulti_apply_coe]

variable {G : Type v} [Group G]

/-- `K` in degree `0` only (`N = 0`): `det K = det H⁰ ⊗ 𝟙`. Catches dualising even degrees.
Catalogue: rt-not-determinant-complex-galois-module. -/
theorem detComplex_zero (H : ℤ → FDRep E G) (hH) :
    FDRep.detComplex H 0 hH = (H 0).det ⊗ 𝟙_ (FDRep E G) := rfl

/-- `N = 1`: `det K = det(H⁻¹)^∨ ⊗ det(H⁰) ⊗ det(H¹)^∨ ⊗ 𝟙`, odd degrees dualised, increasing
order. Catches the parity of `(-1)^i` and a decreasing order.
Catalogue: rt-not-determinant-complex-galois-module. -/
theorem detComplex_one (H : ℤ → FDRep E G) (hH) :
    FDRep.detComplex H 1 hH = FDRep.of (Representation.dual (H (-1)).det.ρ) ⊗
      ((H 0).det ⊗ (FDRep.of (Representation.dual (H 1).det.ρ) ⊗ 𝟙_ (FDRep E G))) := rfl

end Det

section Frobenius

variable {E : Type u} [Field E] (k L : Type v) [Field k] [Fintype k] [Field L] [Algebra k L]
  [Algebra.IsAlgebraic k L]

/-- The geometric Frobenius inverts `x ↦ x^q`. Catches the arithmetic Frobenius.
Catalogue: rt-con-geometric-frobenius-local-characteristic-polynomial. -/
theorem geometricFrobenius_pow_card (x : L) :
    FiniteField.geomFrobenius k L (x ^ Fintype.card k) = x := by
  rw [FiniteField.geomFrobenius, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic]

/-- `Frob_x = Frob_q^{deg x}`: for a tower `𝔽_q ⊆ k(x) ⊆ L`, the geometric Frobenius of `k(x)`
is the `[k(x) : 𝔽_q]`-th power of that of `𝔽_q`. Catches a Frobenius not normalised by `|k|`
(one independent of the base field gives the exponent `1`, not `[k(x) : 𝔽_q]`).
Catalogue: rt-con-geometric-frobenius-local-characteristic-polynomial. -/
theorem geometricFrobenius_restrictScalars (q kx L : Type v) [Field q] [Fintype q] [Field kx]
    [Fintype kx] [Field L] [Algebra q kx] [Algebra kx L] [Algebra q L] [IsScalarTower q kx L]
    [Algebra.IsAlgebraic q L] [Algebra.IsAlgebraic kx L] :
    (FiniteField.geomFrobenius kx L).restrictScalars q =
      FiniteField.geomFrobenius q L ^ finrank q kx := by
  have h : (FiniteField.frobeniusAlgEquivOfAlgebraic kx L).restrictScalars q =
      FiniteField.frobeniusAlgEquivOfAlgebraic q L ^ finrank q kx := by
    ext x
    rw [AlgEquiv.restrictScalars_apply, AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ← Module.card_eq_pow_finrank]
  rw [FiniteField.geomFrobenius, FiniteField.geomFrobenius, inv_pow, ← h]
  rfl

variable {k L}

/-- On a line with trivial geometric Frobenius, `det(1 - t·Frob) = 1 - t`. Catches
`det(t - Frob)` (gives `t - 1`).
Catalogue: rt-con-geometric-frobenius-local-characteristic-polynomial. -/
theorem localCharPoly_of_eq_one (V : FDRep E (L ≃ₐ[k] L)) (hd : finrank E V = 1)
    (hV : V.ρ (FiniteField.geomFrobenius k L) = 1) : V.localCharPoly = 1 - X := by
  rw [FDRep.localCharPoly, Representation.geometricFrobeniusCharpoly,
    Representation.geometricFrobenius, ← FiniteField.geomFrobenius, hV, LinearMap.charpoly_one,
    hd, pow_one, Polynomial.reverse,
    show (X - 1 : E[X]) = X - C 1 by simp only [map_one], natDegree_X_sub_C, reflect_sub, reflect_C,
    ← pow_one (X : E[X]), reflect_monomial]
  simp only [Std.le_refl, revAt_le, tsub_self, pow_zero, map_one, pow_one, one_mul]

/-- Degenerate: on the zero stalk, `det(1 - t·Frob) = 1` (the case the definition decides). Catches a
normalisation that does not give the empty determinant `1` (`t·det(1 - t·Frob)`, or `0`).
Catalogue: rt-con-geometric-frobenius-local-characteristic-polynomial. -/
theorem localCharPoly_of_finrank_eq_zero (V : FDRep E (L ≃ₐ[k] L)) (hV : finrank E V = 0) :
    V.localCharPoly = 1 := by
  rw [FDRep.localCharPoly, Representation.geometricFrobeniusCharpoly,
    Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
    (by rw [LinearMap.charpoly_natDegree]; exact hV), ← C_1, reverse_C]

/-- A scalar geometric Frobenius `c` has trace `(dim V) c`. Catches the arithmetic Frobenius
(trace `(dim V) c⁻¹`).
Catalogue: rt-con-geometric-frobenius-local-characteristic-polynomial. -/
theorem frobeniusTrace_of_smul (V : FDRep E (L ≃ₐ[k] L)) (c : E)
    (hV : V.ρ (FiniteField.geomFrobenius k L) = c • 1) :
    V.frobeniusTrace = finrank E V * c := by
  rw [FDRep.frobeniusTrace, Representation.geomFrobeniusTrace, hV, map_smul, LinearMap.trace_one,
    smul_eq_mul, mul_comm]

/-- A scalar geometric Frobenius `c` has determinant `c^{dim V}`. Catches the arithmetic
Frobenius (determinant `c^{-dim V}`).
Catalogue: rt-con-geometric-frobenius-local-characteristic-polynomial. -/
theorem frobeniusDet_of_smul (V : FDRep E (L ≃ₐ[k] L)) (c : E)
    (hV : V.ρ (FiniteField.geomFrobenius k L) = c • 1) :
    V.frobeniusDet = c ^ finrank E V := by
  rw [FDRep.frobeniusDet, hV, LinearMap.det_smul, map_one, mul_one]

/-- The statement text's definition of `tr`: the coefficient of `t` in `det(1 - t·Frob)` is
`-tr(Frob)`. Catches a trace of another element than the one `localCharPoly` uses (the
arithmetic Frobenius), and a sign.
Catalogue: rt-con-geometric-frobenius-local-characteristic-polynomial. -/
theorem localCharPoly_coeff_one (V : FDRep E (L ≃ₐ[k] L)) :
    V.localCharPoly.coeff 1 = -V.frobeniusTrace := by
  rcases Nat.eq_zero_or_pos (finrank E V) with h | h
  · have : Subsingleton V := Module.finrank_zero_iff.mp h
    rw [localCharPoly_of_finrank_eq_zero V h, coeff_one, if_neg one_ne_zero,
      FDRep.frobeniusTrace, Representation.geomFrobeniusTrace, Subsingleton.elim (V.ρ _) 0,
      map_zero, neg_zero]
  · have : Nonempty (Fin (finrank E V)) := ⟨⟨0, h⟩⟩
    rw [FDRep.localCharPoly, Representation.geometricFrobeniusCharpoly,
      Representation.geometricFrobenius, ← FiniteField.geomFrobenius, coeff_reverse,
      LinearMap.charpoly_natDegree,
      revAt_le (by omega), FDRep.frobeniusTrace, Representation.geomFrobeniusTrace,
      ← LinearMap.charpoly_toMatrix _ (Module.finBasis E V),
      LinearMap.trace_eq_matrix_trace E (Module.finBasis E V),
      Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin, neg_neg]

/-- The statement text's definition of `det`: the coefficient of `t^n`, `n = dim V`, in
`det(1 - t·Frob)` is `(-1)^n det(Frob)`. Catches a determinant of another element than the one
`localCharPoly` uses (the arithmetic Frobenius).
Catalogue: rt-con-geometric-frobenius-local-characteristic-polynomial. -/
theorem localCharPoly_coeff_finrank (V : FDRep E (L ≃ₐ[k] L)) :
    V.localCharPoly.coeff (finrank E V) = (-1) ^ finrank E V * V.frobeniusDet := by
  rw [FDRep.localCharPoly, Representation.geometricFrobeniusCharpoly,
    Representation.geometricFrobenius, ← FiniteField.geomFrobenius, coeff_reverse,
    LinearMap.charpoly_natDegree, revAt_le le_rfl,
    Nat.sub_self, FDRep.frobeniusDet, LinearMap.det_eq_sign_charpoly_coeff, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- `K` in degree `0` (`N = 0`): `det(1 - t·Frob, K) = det(1 - t·Frob, H⁰)`. Catches the
exponent `-(-1)^i` (gives the inverse).
Catalogue: rt-con-geometric-frobenius-local-characteristic-polynomial. -/
theorem localCharPolyComplex_zero (H : ℤ → FDRep E (L ≃ₐ[k] L)) (hH) :
    FDRep.localCharPolyComplex H 0 hH = algebraMap E[X] (RatFunc E) (H 0).localCharPoly := by
  simp only [FDRep.localCharPolyComplex, CharP.cast_eq_zero, neg_zero, Finset.Icc_self,
    Finset.prod_singleton, Int.negOnePow_zero, Units.val_one, zpow_ofNat, pow_one]

/-- `K` in degree `1` (`N = 1`, `H⁻¹ = H⁰ = 0`): `det(1 - t·Frob, K) = det(1 - t·Frob, H¹)⁻¹`.
Catches a dropped alternation (exponent `1`) and the exponent `-(-1)^i`.
Catalogue: rt-con-geometric-frobenius-local-characteristic-polynomial. -/
theorem localCharPolyComplex_single_one (H : ℤ → FDRep E (L ≃ₐ[k] L))
    (hH : ∀ i : ℤ, ((1 : ℕ) : ℤ) < |i| → finrank E (H i) = 0) (h0 : finrank E (H 0) = 0)
    (hm : finrank E (H (-1)) = 0) :
    FDRep.localCharPolyComplex H 1 hH =
      (algebraMap E[X] (RatFunc E) (H 1).localCharPoly)⁻¹ := by
  rw [FDRep.localCharPolyComplex, show Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} by rfl,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    localCharPoly_of_finrank_eq_zero _ hm, localCharPoly_of_finrank_eq_zero _ h0]
  simp only [map_one, one_zpow, one_mul, Int.negOnePow_one, Units.val_neg, Units.val_one,
    zpow_neg, zpow_one]

end Frobenius

end AutomorphicLocalConstantConventionsSanity
