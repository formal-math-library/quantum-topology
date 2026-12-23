/-
Values of Laurent polynomials in a cluster.
-/
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.IntegrallyClosed

/-!
# Values of Laurent polynomials in a cluster

The ring of Laurent polynomials in a cluster is a localization of a polynomial ring. So it maps to
every field where the variables have nonzero values.

## Main results

* `StatementNotions.isLocalization_laurentRing`: the Laurent polynomials as a localization.
* `StatementNotions.exists_ringHom_laurentRing`: values of Laurent polynomials.
-/

noncomputable section

namespace StatementNotions

open Cluster ClusterAlgebra MvPolynomial

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι]

/-- The polynomials in a cluster, as Laurent polynomials. -/
def ofPolynomial (S : SemifieldSeed P F ι) :
    MvPolynomial ι (MonoidAlgebra ℤ P) →ₐ[MonoidAlgebra ℤ P] S.laurentRing :=
  aeval fun i => ⟨S.x i, Algebra.subset_adjoin (.inl ⟨i, rfl⟩)⟩

omit [Fintype ι] in
/-- The polynomials in a cluster, as elements of the field. -/
theorem coe_ofPolynomial (S : SemifieldSeed P F ι) (p : MvPolynomial ι (MonoidAlgebra ℤ P)) :
    (ofPolynomial S p : F) = aeval S.x p :=
  DFunLike.congr_fun (algHom_ext (f := S.laurentRing.val.comp (ofPolynomial S)) (g := aeval S.x)
    fun i => by simp [ofPolynomial]) p

/-- The Laurent polynomials in a cluster are the polynomials in it, with the product of its
variables inverted. -/
theorem isLocalization_laurentRing (S : SemifieldSeed P F ι) :
    @IsLocalization _ _ (Submonoid.powers (∏ i, X i)) S.laurentRing _
      (ofPolynomial S).toRingHom.toAlgebra := by
  let m : MvPolynomial ι (MonoidAlgebra ℤ P) := ∏ i, X i
  have hm : (ofPolynomial S m : F) = ∏ i, S.x i := by simp [coe_ofPolynomial, m, map_prod]
  let _ := (ofPolynomial S).toRingHom.toAlgebra
  have hunit : IsUnit (ofPolynomial S m) := by
    refine IsUnit.of_mul_eq_one ⟨(∏ i, S.x i)⁻¹, ?_⟩ (Subtype.ext ?_)
    · rw [← Finset.prod_inv_distrib]
      exact prod_mem fun i _ => Algebra.subset_adjoin (.inr ⟨i, rfl⟩)
    · rw [MulMemClass.coe_mul, hm, OneMemClass.coe_one]
      exact mul_inv_cancel₀
        (Finset.prod_ne_zero_iff.2 fun i _ => S.algebraicIndependent.ne_zero i)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (ofPolynomial S (m ^ n))
    rw [map_pow]
    exact hunit.pow n
  · intro z
    obtain ⟨N, p, hp⟩ := exists_mul_prod_pow_eq S z.2
    refine ⟨(p, ⟨m ^ N, N, rfl⟩), Subtype.ext ?_⟩
    change (z : F) * (ofPolynomial S (m ^ N) : F) = ofPolynomial S p
    rw [coe_ofPolynomial S p, ← hp, map_pow, SubmonoidClass.coe_pow, hm]
  · intro p q h
    exact ⟨1, by rw [S.algebraicIndependent
      ((coe_ofPolynomial S p).symm.trans ((congrArg _ h).trans (coe_ofPolynomial S q)))]⟩

/-- Laurent polynomials have values in every field where the coefficients have values and the
variables have nonzero values. -/
theorem exists_ringHom_laurentRing (S : SemifieldSeed P F ι) {K : Type*} [Field K]
    (f : MonoidAlgebra ℤ P →+* K) {a : ι → K} (ha : ∀ i, a i ≠ 0) :
    ∃ φ : S.laurentRing →+* K, (∀ c, φ (algebraMap _ _ c) = f c) ∧
      ∀ i (h : S.x i ∈ S.laurentRing), φ ⟨S.x i, h⟩ = a i := by
  let _ := (ofPolynomial S).toRingHom.toAlgebra
  let m : MvPolynomial ι (MonoidAlgebra ℤ P) := ∏ i, X i
  have hloc : IsLocalization (Submonoid.powers m) S.laurentRing := isLocalization_laurentRing S
  let g : MvPolynomial ι (MonoidAlgebra ℤ P) →+* K := eval₂Hom f a
  have hg : ∀ y : Submonoid.powers m, IsUnit (g y) := by
    rintro ⟨_, n, rfl⟩
    simp [g, m, Finset.prod_ne_zero_iff, ha]
  let φ : S.laurentRing →+* K := IsLocalization.lift hg
  have h : ∀ p, φ (ofPolynomial S p) = g p := IsLocalization.lift_eq hg
  refine ⟨φ, fun c => ?_, fun i hi => ?_⟩
  · simpa [ofPolynomial, g] using h (C c)
  · simpa [ofPolynomial, g] using h (X i)

end StatementNotions
