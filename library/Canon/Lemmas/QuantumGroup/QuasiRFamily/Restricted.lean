/-
The quasi-R-matrix at a unit of a commutative ring: the component of degree zero, and rank one.
-/
import Canon.Lemmas.QuantumGroup.QuasiRFamily.RankOne
import Canon.Lemmas.QuantumGroup.RankOneQuasiRestricted
import Canon.Lemmas.QuantumGroup.RestrictedWeightCharacter
import Canon.QuantumGroup.Hopf

/-!
# The quasi-R-matrix at a unit of a commutative ring

* `RestrictedUq.IsQuasiRMatrix.zero`: the component of degree zero of a quasi-R-matrix at a unit
  `ζ` of a commutative ring is `1`, for every Cartan datum.
* `RestrictedUq.IsQuasiRMatrix.eq_zero`: its components outside the positive cone vanish.
* `RestrictedUq.IsQuasiRMatrix.K_tmul_K_mul`: its components commute with `K_μ ⊗ K_μ`.
* `RestrictedUq.isQuasiRMatrix_rankOneFamily`: in rank one, the family
  `Θ_(n α) = (-1) ^ n v ^ (-n (n - 1) / 2) (v - v⁻¹) ⋯ (v ^ n - v ^ (-n)) • F^(n) ⊗ E^(n)`,
  `v = ζ ^ d` (`RestrictedUq.rankOneFamily C B ζ`), is a quasi-R-matrix at `ζ`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace RestrictedUq

section zero

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}

/-- An element of Lusztig's integral form that is a multiple of `1` in the quantum group is a
multiple of `1` by an element of `ℤ[X, X⁻¹]`, its counit. -/
theorem exists_eq_smul_one {R : LatticeDatum C (I →₀ ℤ)} (x : Uq.lusztigForm ℤ ℚ R)
    (hx : x.1 ∈ Submodule.span (RatFunc ℚ) {(1 : Uq (RatFunc ℚ) (genericParameter ℚ) R)}) :
    ∃ a : laurentSubalgebra ℤ ℚ, x = a • (1 : Uq.lusztigForm ℤ ℚ R) ∧
      algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) a =
        Uq.counit (RatFunc ℚ) (genericParameter ℚ) R x.1 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨a, ha⟩ := Uq.counit_mem_range_lusztigForm (A := laurentSubalgebra ℤ ℚ) x
  have hcounit : Uq.counit (RatFunc ℚ) (genericParameter ℚ) R x.1 = c := by
    rw [← hc, map_smul, map_one, smul_eq_mul, mul_one]
  refine ⟨a, Subtype.ext ?_, ha⟩
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  change x.1 = a • (1 : Uq (RatFunc ℚ) (genericParameter ℚ) R)
  rw [← algebraMap_smul (RatFunc ℚ) a (1 : Uq (RatFunc ℚ) (genericParameter ℚ) R)]
  rw [show algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) a = c from ha.trans hcounit, hc]

/-- The specialisation of `c • 1` is `c(ζ) • 1`, for `c` in `ℤ[X, X⁻¹]`. -/
theorem IsSpecialization.eq_smul_one {c : laurentSubalgebra ℤ ℚ}
    {t' : RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
      RestrictedUq (RootDatum.rootLattice C) B ζ}
    (h : IsSpecialization C B ζ 0 ((c : RatFunc ℚ) • 1) t') :
    t' = specializationHom B ζ c • 1 := by
  obtain ⟨n, x, y, hxy, h1, h2⟩ := h
  have hx : ∀ s, ∃ a : laurentSubalgebra ℤ ℚ,
      x s = a • (1 : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) ∧
      algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) a =
        Uq.counit (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (x s).1 :=
    fun s => exists_eq_smul_one (x s) (by
      have := (hxy s).2.1
      rwa [Uq.monomialSpan_zero] at this)
  have hy : ∀ s, ∃ b : laurentSubalgebra ℤ ℚ,
      y s = b • (1 : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) ∧
      algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) b =
        Uq.counit (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (y s).1 :=
    fun s => exists_eq_smul_one (y s) (by
      have := (hxy s).2.2.2
      rwa [Uq.monomialSpan_zero] at this)
  choose a ha ha' using hx
  choose b hb hb' using hy
  -- the counits of the two factors
  let εε : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) ⊗[RatFunc ℚ]
      Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →ₐ[RatFunc ℚ] RatFunc ℚ :=
    (Algebra.TensorProduct.lmul' (RatFunc ℚ)).comp
      (Algebra.TensorProduct.map (Uq.counit (RatFunc ℚ) (genericParameter ℚ) _)
        (Uq.counit (RatFunc ℚ) (genericParameter ℚ) _))
  have hsum : ∑ s, a s * b s = c := by
    have h3 := congrArg εε h1
    rw [map_smul, map_one, smul_eq_mul, mul_one, map_sum] at h3
    apply Subtype.ext
    rw [h3]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    change _ = (Algebra.TensorProduct.lmul' (RatFunc ℚ))
      (Algebra.TensorProduct.map (Uq.counit (RatFunc ℚ) (genericParameter ℚ) _)
        (Uq.counit (RatFunc ℚ) (genericParameter ℚ) _) ((x s).1 ⊗ₜ[RatFunc ℚ] (y s).1))
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul, ← ha' s,
      ← hb' s]
    rfl
  have hterm : ∀ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x s) ⊗ₜ[B]
      ofLusztigForm (RootDatum.rootLattice C) B ζ (y s) =
      specializationHom B ζ (a s * b s) • (1 : RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
        RestrictedUq (RootDatum.rootLattice C) B ζ) := by
    intro s
    rw [ha s, hb s, ofLusztigForm_smul, ofLusztigForm_smul, map_one,
      TensorProduct.smul_tmul_smul, map_mul]
    rfl
  have h2' : t' = ∑ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x s) ⊗ₜ[B]
      ofLusztigForm (RootDatum.rootLattice C) B ζ (y s) := h2
  rw [h2', Finset.sum_congr rfl fun s _ => hterm s, ← Finset.sum_smul, ← map_sum, hsum]

/-- The component of degree zero of a quasi-R-matrix at a unit of a commutative ring is `1`. -/
theorem IsQuasiRMatrix.zero {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
    RestrictedUq (RootDatum.rootLattice C) B ζ} (h : IsQuasiRMatrix C B ζ Θ) : Θ 0 = 1 := by
  obtain ⟨Θ₀, h₀, hΘ⟩ := h.exists_isSpecialization_smul
  obtain ⟨d, hd, hs⟩ := hΘ 0
  rw [h₀.zero] at hs
  exact hd.smul_left_cancel.1 hs.eq_smul_one

end zero

section Transfer

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

/-- A commutation relation `K_μ x = X ^ n • x K_μ` in the integral form gives
`K_μ x = ζ ^ n • x K_μ` in the restricted quantum group at `ζ`. -/
theorem K_mul_ofLusztigForm (μ : Λ) {x : Uq.lusztigForm ℤ ℚ R} {n : ℤ}
    (h : Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ * x.1 =
      ((genericParameter ℚ ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (x.1 * Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ)) :
    K R B ζ μ * ofLusztigForm R B ζ x =
      ((ζ ^ n : Bˣ) : B) • (ofLusztigForm R B ζ x * K R B ζ μ) := by
  have hK : K R B ζ μ = ofLusztigForm R B ζ
      ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩ := rfl
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  have h1 : (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ,
        Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩ : Uq.lusztigForm ℤ ℚ R) * x =
      ((parameterUnit ^ n : (laurentSubalgebra ℤ ℚ)ˣ) : laurentSubalgebra ℤ ℚ) •
        (x * ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ,
          Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩) := by
    refine Subtype.ext ?_
    rw [Subalgebra.coe_mul, Subalgebra.coe_smul, Subalgebra.coe_mul]
    refine h.trans ?_
    exact congrArg (· • (x.1 * Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ))
      (coe_unitOfMem_zpow (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
        genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra n).symm
  rw [hK, ← map_mul, h1, ofLusztigForm_smul, specializationHom_parameterUnit_zpow, map_mul]

end Transfer

section cone

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
  {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
    RestrictedUq (RootDatum.rootLattice C) B ζ} {ν : I →₀ ℤ}
  {t : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) ⊗[RatFunc ℚ]
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
  {t' : RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
    RestrictedUq (RootDatum.rootLattice C) B ζ}

/-- Outside the positive cone there is nothing to specialise: `U^±_ν = 0` unless `ν ≥ 0`. -/
theorem IsSpecialization.eq_zero (h : IsSpecialization C B ζ ν t t') (hν : ¬ 0 ≤ ν) : t' = 0 := by
  obtain ⟨n, x, y, hxy, -, h2⟩ := h
  change _ = ∑ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x s) ⊗ₜ[B]
    ofLusztigForm (RootDatum.rootLattice C) B ζ (y s) at h2
  rw [h2]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hx := (hxy s).2.1
  rw [Uq.monomialSpan_eq_bot _ hν, Submodule.mem_bot] at hx
  rw [show x s = 0 from Subtype.ext hx, map_zero, TensorProduct.zero_tmul]

/-- The specialisation of an element of `U⁻_ν ⊗ U⁺_ν` commutes with `K_μ ⊗ K_μ`. -/
theorem IsSpecialization.K_tmul_K_mul (h : IsSpecialization C B ζ ν t t') (μ : I →₀ ℤ) :
    (K (RootDatum.rootLattice C) B ζ μ ⊗ₜ[B] K (RootDatum.rootLattice C) B ζ μ) * t' =
      t' * (K (RootDatum.rootLattice C) B ζ μ ⊗ₜ[B] K (RootDatum.rootLattice C) B ζ μ) := by
  obtain ⟨n, x, y, hxy, -, h2⟩ := h
  change _ = ∑ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x s) ⊗ₜ[B]
    ofLusztigForm (RootDatum.rootLattice C) B ζ (y s) at h2
  rw [h2, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [tmul_mul_tmul, tmul_mul_tmul,
    K_mul_ofLusztigForm _ B ζ μ (Uq.K_mul_of_mem_monomialSpan_F μ (hxy s).2.1),
    K_mul_ofLusztigForm _ B ζ μ (Uq.K_mul_of_mem_monomialSpan_E μ (hxy s).2.2.2),
    TensorProduct.smul_tmul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, one_smul]

/-- The components of the quasi-R-matrix at `ζ` outside the positive cone vanish: the sum runs
over `ν ≥ 0`. -/
theorem IsQuasiRMatrix.eq_zero (h : IsQuasiRMatrix C B ζ Θ) {ν : I →₀ ℤ}
    (hν : ¬ 0 ≤ ν) : Θ ν = 0 := by
  obtain ⟨Θ₀, -, hΘ⟩ := h.exists_isSpecialization_smul
  obtain ⟨d, hd, hs⟩ := hΘ ν
  exact hd.smul_eq_zero.1 (hs.eq_zero hν)

/-- The relation `Δ(u) Θ = Θ Δ̄(u)` for `u = K_μ` at `ζ`: the components commute with
`K_μ ⊗ K_μ`. -/
theorem IsQuasiRMatrix.K_tmul_K_mul (h : IsQuasiRMatrix C B ζ Θ) (μ ν : I →₀ ℤ) :
    (K (RootDatum.rootLattice C) B ζ μ ⊗ₜ[B]
        K (RootDatum.rootLattice C) B ζ μ) * Θ ν =
      Θ ν * (K (RootDatum.rootLattice C) B ζ μ ⊗ₜ[B]
        K (RootDatum.rootLattice C) B ζ μ) := by
  obtain ⟨Θ₀, -, hΘ⟩ := h.exists_isSpecialization_smul
  obtain ⟨d, hd, hs⟩ := hΘ ν
  have h1 := hs.K_tmul_K_mul μ
  rw [mul_smul_comm, smul_mul_assoc] at h1
  exact hd.smul_left_cancel.1 h1

end cone

section rankOne

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- **The quasi-R-matrix of quantum `sl₂` at a unit `ζ` of a commutative ring**: the family
`Θ_(n α) = (-1) ^ n v ^ (-n (n - 1) / 2) (v - v⁻¹) ⋯ (v ^ n - v ^ (-n)) • F^(n) ⊗ E^(n)`,
`v = ζ ^ d`, is a quasi-R-matrix at `ζ`. -/
theorem isQuasiRMatrix_rankOneFamily : IsQuasiRMatrix C B ζ (rankOneFamily C B ζ) :=
  isQuasiRMatrix_of_isSpecialization
    (Uq.isQuasiRMatrix_rankOneFamily_quasiRTermCoeff (Uq.genericParameter_pow_d_sub_inv_ne_zero C)
      (Uq.qFactorial_genericParameter_pow_d_ne_zero C)) (exists_rankOneFamily_eq_sum C B ζ)

end rankOne

end RestrictedUq

end QuantumGroup
