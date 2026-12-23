import Canon.NumberTheory.GaloisRepresentation.Frobenius
import Canon.NumberTheory.GaloisRepresentation.Frobenius.Sanity
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Algebra.Polynomial.SpecificDegree

open NumberField
open scoped PowerSeries.WithPiTopology

noncomputable section

namespace NT.Witnesses.NumberTheory.GaloisRepresentation.Frobenius

/-- The Galois group `G_ℚ = Gal(ℚ̄/ℚ)`. -/
abbrev GQ : Type := Gal(AlgebraicClosure ℚ/ℚ)

/-- A square root `i` of `-1` in `ℚ̄`. -/
def sqrtNegOne : AlgebraicClosure ℚ :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos).choose

theorem sqrtNegOne_sq : sqrtNegOne ^ 2 = -1 :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos).choose_spec

theorem sqrtNegOne_ne_zero : sqrtNegOne ≠ 0 := fun h => by
  have := sqrtNegOne_sq
  rw [h] at this
  norm_num at this

theorem sqrtNegOne_ne_neg : sqrtNegOne ≠ -sqrtNegOne := fun h => by
  have h2 : (2 : AlgebraicClosure ℚ) * sqrtNegOne = 0 := by linear_combination h
  exact sqrtNegOne_ne_zero ((mul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- Every `σ ∈ G_ℚ` sends `i` to `i` or to `-i`. -/
theorem galois_sqrtNegOne (σ : GQ) : σ sqrtNegOne = sqrtNegOne ∨ σ sqrtNegOne = -sqrtNegOne := by
  refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
  rw [← map_pow, sqrtNegOne_sq, map_neg, map_one]

open Classical in
/-- The quadratic character of `ℚ(i)/ℚ` with values in `ℤˣ`. -/
def quadSign : GQ →* ℤˣ where
  toFun σ := if σ sqrtNegOne = sqrtNegOne then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    have hn := sqrtNegOne_ne_neg
    have hn' : -sqrtNegOne ≠ sqrtNegOne := fun h => hn h.symm
    show (if σ (τ sqrtNegOne) = _ then _ else _) = _
    rcases galois_sqrtNegOne τ with h | h <;> rcases galois_sqrtNegOne σ with h' | h' <;>
      simp [h, h', map_neg, hn']

theorem quadSign_eq_one {σ : GQ} (h : σ sqrtNegOne = sqrtNegOne) : quadSign σ = 1 := by
  simp [quadSign, h]

/-- The character `χ : G_ℚ → GL_1(ℤ_3)` of `ℚ(i)/ℚ`, as a homomorphism. -/
def quadCharHom : GQ →* GL (Fin 1) ℤ_[3] :=
  (Units.map (Int.castRingHom (Matrix (Fin 1) (Fin 1) ℤ_[3])).toMonoidHom).comp quadSign

theorem monic_X_sq_add_one (R : Type*) [CommRing R] [Nontrivial R] :
    (Polynomial.X ^ 2 + 1 : Polynomial R).Monic := by
  simpa using Polynomial.monic_X_pow_add_C (1 : R) two_ne_zero

/-- `i` is integral over `ℤ`: a root of `X² + 1`. -/
theorem sqrtNegOne_isIntegral_int : IsIntegral ℤ sqrtNegOne :=
  ⟨Polynomial.X ^ 2 + 1, monic_X_sq_add_one ℤ, by
    simp [sqrtNegOne_sq]⟩

theorem sqrtNegOne_isIntegral : IsIntegral ℚ sqrtNegOne :=
  sqrtNegOne_isIntegral_int.tower_top

/-- `χ` is continuous: it is trivial on the open subgroup `Gal(ℚ̄/ℚ(i))`. -/
theorem continuous_quadCharHom : Continuous quadCharHom := by
  refine continuous_of_continuousAt_one quadCharHom ?_
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {sqrtNegOne}) :=
    IntermediateField.adjoin.finiteDimensional sqrtNegOne_isIntegral
  have hU := (IntermediateField.fixingSubgroup_isOpen
    (IntermediateField.adjoin ℚ {sqrtNegOne})).mem_nhds
    (Subgroup.one_mem _)
  refine (continuousAt_const (y := (1 : GL (Fin 1) ℤ_[3]))).congr
    (Filter.eventually_of_mem hU fun σ hσ => ?_)
  have h : σ sqrtNegOne = sqrtNegOne :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _
      (IntermediateField.mem_adjoin_simple_self ℚ sqrtNegOne)
  show 1 = quadCharHom σ
  simp [quadCharHom, quadSign_eq_one h]

/-- The continuous character `χ : G_ℚ → GL_1(ℤ_3)` of `ℚ(i)/ℚ`. -/
def quadChar : ContinuousMonoidHom GQ (GL (Fin 1) ℤ_[3]) :=
  ⟨quadCharHom, continuous_quadCharHom⟩

theorem quadChar_apply (σ : GQ) : quadChar σ =
    Units.map (Int.castRingHom (Matrix (Fin 1) (Fin 1) ℤ_[3])).toMonoidHom (quadSign σ) :=
  rfl

/-- `ℚ̄` is normal over `ℚ` (transported along the equality of the two `ℚ`-algebra structures
on `AlgebraicClosure ℚ`). -/
theorem normal_algebraicClosure_rat : Normal ℚ (AlgebraicClosure ℚ) := by
  have h : (DivisionRing.toRatAlgebra : Algebra ℚ (AlgebraicClosure ℚ)) =
      AlgebraicClosure.instAlgebra ℚ (R := ℚ) := Subsingleton.elim _ _
  have hN : @Normal ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ (R := ℚ)) := by
    letI := AlgebraicClosure.instAlgebra ℚ (R := ℚ)
    exact IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)
  exact h ▸ hN

/-- `X² + 1` is irreducible over `ℚ`. -/
theorem irreducible_X_sq_add_one : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
  · have h : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by compute_degree!
    rw [h]; decide
  · simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hx
    nlinarith [sq_nonneg x]

theorem minpoly_sqrtNegOne : minpoly ℚ sqrtNegOne = Polynomial.X ^ 2 + 1 :=
  (minpoly.eq_of_irreducible_of_monic irreducible_X_sq_add_one (by simp [sqrtNegOne_sq])
    (monic_X_sq_add_one ℚ)).symm

/-- Some `σ ∈ G_ℚ` sends `i` to `-i`. -/
theorem exists_galois_neg : ∃ σ : GQ, σ sqrtNegOne = -sqrtNegOne := by
  have := normal_algebraicClosure_rat
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' sqrtNegOne_isIntegral.isAlgebraic
    (x := -sqrtNegOne) (by simp [minpoly_sqrtNegOne, sqrtNegOne_sq])
  exact ⟨σ, hσ⟩

/-- `χ` is not the trivial representation. -/
theorem quadChar_ne_one : quadChar ≠ 1 := by
  obtain ⟨σ, hσ⟩ := exists_galois_neg
  have hn : -sqrtNegOne ≠ sqrtNegOne := fun h => sqrtNegOne_ne_neg h.symm
  have h2 : quadSign σ = -1 := by simp [quadSign, hσ, hn]
  intro h
  have h1 := congrArg (fun g : GL (Fin 1) ℤ_[3] => (g : Matrix (Fin 1) (Fin 1) ℤ_[3]) 0 0)
    (DFunLike.congr_fun h σ)
  simp [quadChar_apply, h2] at h1
  norm_num at h1

/-- `i` as an element of `𝓞 ℚ̄`. -/
def sqrtNegOneInt : 𝓞 (AlgebraicClosure ℚ) := ⟨sqrtNegOne, sqrtNegOne_isIntegral_int⟩

/-- `χ` is unramified at every prime of `𝓞 ℚ̄` not containing `2`. -/
theorem two_mem_of_ramified (P : Ideal (𝓞 (AlgebraicClosure ℚ)))
    (h : ¬ quadChar.toMonoidHom.IsUnramifiedAtIdeal P) : (2 : 𝓞 (AlgebraicClosure ℚ)) ∈ P := by
  obtain ⟨σ, hσ, hk⟩ := Set.not_subset.1 h
  have hne : σ sqrtNegOne ≠ sqrtNegOne := fun he => hk (MonoidHom.mem_ker.2 (by
    show quadChar σ = 1
    rw [quadChar_apply, quadSign_eq_one he, map_one]))
  have hneg := (galois_sqrtNegOne σ).resolve_left hne
  have hmem := (AddSubgroup.mem_inertia.1 hσ) sqrtNegOneInt
  have he : (σ • sqrtNegOneInt - sqrtNegOneInt) * sqrtNegOneInt = 2 := by
    apply RingOfIntegers.ext
    simp only [map_mul, map_sub, map_ofNat]
    show (σ sqrtNegOne - sqrtNegOne) * sqrtNegOne = 2
    rw [hneg]; linear_combination (-2 : AlgebraicClosure ℚ) * sqrtNegOne_sq
  rw [← he]
  exact P.mul_mem_right _ hmem

/-- Finitely many ideals of `𝓞 ℚ` contain `2`. -/
theorem finite_ideals_two : {℘ : Ideal (𝓞 ℚ) | (2 : 𝓞 ℚ) ∈ ℘}.Finite := by
  set J : Ideal (𝓞 ℚ) := Ideal.span {2}
  have hJ : J ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact two_ne_zero
  have := Ideal.finiteQuotientOfFreeOfNeBot J hJ
  refine Set.Finite.of_finite_image (f := fun ℘ => ((℘.map (Ideal.Quotient.mk J) : Ideal _) :
    Set (𝓞 ℚ ⧸ J))) (Set.toFinite _) fun ℘₁ h₁ ℘₂ h₂ he => ?_
  have hle₁ : J ≤ ℘₁ := (Ideal.span_singleton_le_iff_mem _).2 h₁
  have hle₂ : J ≤ ℘₂ := (Ideal.span_singleton_le_iff_mem _).2 h₂
  rw [← Ideal.comap_map_mk hle₁, ← Ideal.comap_map_mk hle₂, SetLike.coe_injective he]

/-- `χ` is ramified at finitely many primes of `ℚ` (only above `2`). -/
theorem finite_ramified_quadChar : {℘ : Ideal (𝓞 ℚ) | ∃ P : Ideal (𝓞 (AlgebraicClosure ℚ)),
    P.IsPrime ∧ P.under (𝓞 ℚ) = ℘ ∧ ¬ quadChar.toMonoidHom.IsUnramifiedAtIdeal P}.Finite := by
  refine finite_ideals_two.subset fun ℘ ⟨P, _, hu, hr⟩ => ?_
  have h2 := two_mem_of_ramified P hr
  show (2 : 𝓞 ℚ) ∈ ℘
  rw [← hu, Ideal.under, Ideal.mem_comap, map_ofNat]
  exact h2

/-- **The witness.** The constant deformation `χ̃ : G_ℚ → GL_1(ℤ_3⟦x⟧)` of the quadratic
character `χ` of `ℚ(i)/ℚ`, `χ̃(σ) = χ(σ) ∈ ℤ_3 ⊂ ℤ_3⟦x⟧`. -/
def quadCharDeformation : GaloisDeformation ℚ 3 1 quadChar :=
  (exists_constant_deformation 3 1 quadChar finite_ramified_quadChar).choose

/-- The lift of `quadCharDeformation` is `χ` followed by `ℤ_3 → ℤ_3⟦x⟧`. -/
theorem quadCharDeformation_toHom : quadCharDeformation.toHom.toMonoidHom =
    (Matrix.GeneralLinearGroup.map (PowerSeries.C (R := ℤ_[3]))).comp quadChar.toMonoidHom :=
  (exists_constant_deformation 3 1 quadChar finite_ramified_quadChar).choose_spec

end NT.Witnesses.NumberTheory.GaloisRepresentation.Frobenius
