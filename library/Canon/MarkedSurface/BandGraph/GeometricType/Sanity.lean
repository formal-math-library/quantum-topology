/-
Tests of seeds of geometric type and their extended exchange matrices.
-/
import Canon.MarkedSurface.BandGraph.GeometricType
import Canon.Cluster.FieldSeedMutationAt
import Canon.Cluster.SemifieldSeed.Sanity
import Canon.Cluster.TropicalSemifield.Sanity

/-!
# Tests of seeds of geometric type

* Over the tropical semifield on finitely many frozen variables every seed has exactly one
  extended exchange matrix, and every matrix with skew-symmetrizable upper part belongs to a seed.
* The matrices of a seed and of its mutation are related by matrix mutation, and the exchange
  relation has two monomials in the cluster and the frozen variables, with the positive and the
  negative entries of a column as exponents.
* Principal coefficients are those with the identity matrix as lower part.
* For an exchange pattern of geometric type the matrix is that of the pattern.
* Over the tropical rational numbers no seed is of geometric type.
-/

namespace Cluster.GeometricTypeTest

open ClusterAlgebra SemifieldSeed

attribute [local instance] CoefficientSemifield.isDomain_groupRing

variable {P F ι J : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  [Fintype J] {S : SemifieldSeed P F ι} {u : J → P} {E : Matrix (ι ⊕ J) ι ℤ}

/-- In a tropical semifield on finitely many generators every element is a Laurent monomial in
the generators, with unique exponents. -/
theorem existsUnique_monomial (hu : IsTropicalSemifield u) (p : P) :
    ∃! a : J → ℤ, p = ∏ j, u j ^ a j := by
  classical
  obtain ⟨e, he, -⟩ := hu
  have key : ∀ a : J → ℤ, (e (∏ j, u j ^ a j)).toAdd = Finsupp.equivFunOnFinite.symm a := by
    intro a
    ext i
    simp only [map_prod, map_zpow, he, toAdd_prod, toAdd_zpow, toAdd_ofAdd,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    simp
  refine ⟨(e p).toAdd, e.injective (Multiplicative.toAdd.injective ?_), fun a ha => ?_⟩
  · rw [key]
    simp
  · rw [ha, key]
    simp

/-- A seed over the tropical semifield on finitely many frozen variables has exactly one extended
exchange matrix. -/
theorem existsUnique_isGeometricType (hu : IsTropicalSemifield u) (S : SemifieldSeed P F ι) :
    ∃! E, S.IsGeometricType u E := by
  choose a ha ha' using fun k => existsUnique_monomial hu (S.y k)
  refine ⟨Matrix.fromRows S.B (Matrix.of fun j k => a k j), ⟨hu, by simp, fun k => ?_⟩,
    fun E hE => ?_⟩
  · simpa using ha k
  · rw [← E.fromRows_toRows, hE.toRows₁_eq]
    congr 1
    ext j k
    exact congrFun (ha' k (fun j => E.toRows₂ j k) (hE.y_eq k)) j

/-- Every integer matrix whose upper part is skew-symmetrizable is the extended exchange matrix of
a seed. -/
theorem exists_seed (hu : IsTropicalSemifield u) (E : Matrix (ι ⊕ J) ι ℤ)
    (hE : E.toRows₁.IsSkewSymmetrizable) :
    ∃ S : SemifieldSeed P (AmbientField P ι) ι, S.IsGeometricType u E :=
  ⟨SemifieldSeedTest.initialSeed (fun k => ∏ j, u j ^ E.toRows₂ j k) E.toRows₁ hE, hu, rfl,
    fun _ => rfl⟩

/-- The coefficients are principal, the frozen variables themselves, exactly when the lower part
of the extended exchange matrix is the identity matrix. -/
theorem principal_iff [Fintype ι] [DecidableEq ι] {u : ι → P} {E : Matrix (ι ⊕ ι) ι ℤ}
    (h : S.IsGeometricType u E) : S.y = u ↔ E.toRows₂ = 1 := by
  have h1 : ∀ k, u k = ∏ j, u j ^ (1 : Matrix ι ι ℤ) j k := fun k => by
    simp [Matrix.one_apply, Finset.prod_ite_eq']
  constructor
  · intro hy
    ext j k
    refine congrFun ((existsUnique_monomial h.isTropicalSemifield (u k)).unique
      (y₁ := fun j => E.toRows₂ j k) ?_ (h1 k)) j
    rw [← hy]
    exact hy ▸ h.y_eq k
  · intro hE
    funext k
    rw [h.y_eq k, hE, ← h1 k]

/-- The auxiliary sum of a Laurent monomial in the frozen variables and `1` keeps the negative
exponents. -/
theorem monomial_add_one (hu : IsTropicalSemifield u) (a : J → ℤ) :
    ∏ j, u j ^ a j + 1 = ∏ j, u j ^ min (a j) 0 := by
  classical
  obtain ⟨e, he, hadd⟩ := hu
  have key : ∀ a : J → ℤ, (e (∏ j, u j ^ a j)).toAdd = Finsupp.equivFunOnFinite.symm a := by
    intro a
    ext i
    simp only [map_prod, map_zpow, he, toAdd_prod, toAdd_zpow, toAdd_ofAdd,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    simp
  refine e.injective (Multiplicative.toAdd.injective ?_)
  rw [hadd, key, key]
  ext i
  simp

/-- The seed of type `A₂` with principal coefficients, its exchange matrix having the rows `(0, 1)`
and `(-1, 0)`: below these two rows its extended exchange matrix has the rows `(1, 0)` and
`(0, 1)`. -/
theorem isGeometricType_typeATwo
    [Algebra (MonoidAlgebra ℤ (TropicalSemifield (Fin 2))) F]
    (S : SemifieldSeed (TropicalSemifield (Fin 2)) F (Fin 2)) (hB : S.B = !![0, 1; -1, 0])
    (hy : S.y = TropicalSemifield.gen) :
    S.IsGeometricType TropicalSemifield.gen
      (Matrix.fromRows !![0, 1; -1, 0] !![1, 0; 0, 1]) := by
  refine ⟨TropicalSemifieldSanity.pi_isTropical _, by simp [hB], fun k => ?_⟩
  rw [hy]
  fin_cases k <;> simp

/-- For an exchange pattern over the tropical semifield the extended exchange matrix of the pattern
at a vertex is that of the seed there, the coefficients of the seed being the ratios of the
coefficients of the two monomials on each edge. -/
theorem isGeometricType_exchangePattern {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq ι]
    [Algebra (MonoidAlgebra ℤ (TropicalSemifield I)) F]
    (M : ExchangePattern (TropicalSemifield I) ι) (t : RegularTree ι)
    (S : SemifieldSeed (TropicalSemifield I) F ι) (hB : S.B = M.exchangeMatrix t)
    (hy : ∀ k, S.y k = (M.mono t k).coeff / (M.mono (t.step k) k).coeff) :
    S.IsGeometricType TropicalSemifield.gen (M.extendedExchangeMatrix t) := by
  refine ⟨TropicalSemifieldSanity.pi_isTropical I, hB.symm, fun k => ?_⟩
  rw [hy k]
  funext i
  apply Tropical.untrop_injective
  rw [Finset.prod_apply, Finset.prod_eq_single i]
  · simp [TropicalSemifield.gen, ExchangePattern.extendedExchangeMatrix,
      ExchangePattern.coefficientMatrix]
  · intro j _ hj
    simp [TropicalSemifield.gen, hj.symm]
  · simp

/-- The tropical semifield on the rational numbers is not that on a finite family: its group is
divisible.  So no seed over it is of geometric type. -/
theorem not_isGeometricType_rational [Algebra (MonoidAlgebra ℤ (Tropical ℚ)) F]
    (S : SemifieldSeed (Tropical ℚ) F ι) (u : J → Tropical ℚ) : ¬ S.IsGeometricType u E := by
  rintro ⟨⟨e, -, -⟩, -, -⟩
  obtain ⟨j, hj⟩ : ∃ j, (e (Tropical.trop 1)).toAdd j ≠ 0 := by
    by_contra! h
    have h1 : e (Tropical.trop 1) = e 1 := by
      rw [map_one]
      exact Multiplicative.toAdd.injective (Finsupp.ext h)
    exact one_ne_zero (congrArg Tropical.untrop (e.injective h1))
  set n := (e (Tropical.trop 1)).toAdd j
  set m := n.natAbs + 1
  have h2 : Tropical.trop (1 : ℚ) = Tropical.trop (1 / (m : ℚ)) ^ m := by
    apply Tropical.untrop_injective
    rw [Tropical.untrop_pow, Tropical.untrop_trop, Tropical.untrop_trop, nsmul_eq_mul,
      mul_one_div_cancel (by positivity)]
  have h3 : n = m * (e (Tropical.trop (1 / (m : ℚ)))).toAdd j := by
    have := congrArg (fun z => (e z).toAdd j) h2
    simpa using this
  have h4 : (m : ℤ) ∣ n := ⟨_, h3⟩
  have h5 := Int.le_of_dvd (abs_pos.2 hj) ((dvd_abs _ _).2 h4)
  rw [Int.abs_eq_natAbs] at h5
  omega

variable [Fintype ι] [DecidableEq ι]

/-- The extended exchange matrix of the mutated seed is obtained by matrix mutation, with the rows
of the frozen variables treated like the others. -/
theorem isGeometricType_mutate [DecidableEq J] (h : S.IsGeometricType u E) (k : ι) :
    (S.mutate k).IsGeometricType u (matrixMutation Sum.inl E k) := by
  have hB : ∀ i j, E (Sum.inl i) j = S.B i j := fun i j => congrFun (congrFun h.toRows₁_eq i) j
  refine ⟨h.isTropicalSemifield, ?_, fun j => ?_⟩
  · ext i j
    simp [SemifieldSeed.mutate, matrixMutation, hB]
  · have hk := h.y_eq k
    have h1 := monomial_add_one h.isTropicalSemifield fun j => E.toRows₂ j k
    by_cases hj : j = k
    · subst hj
      simp [SemifieldSeed.mutate, matrixMutation, hk]
    · simp only [SemifieldSeed.mutate, if_neg hj]
      rw [hk, h1, h.y_eq j, ← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
      congr 1
      simp only [Matrix.toRows₂_apply, matrixMutation, Matrix.of_apply, reduceCtorEq, hj,
        or_self, if_false, hB]
      rcases le_total 0 (E (Sum.inr i) k) with hc | hc <;>
        rcases le_total 0 (S.B k j) with hb | hb
      · rw [abs_of_nonneg hc, abs_of_nonneg hb, max_eq_left hb, min_eq_right hc]
        omega
      · rw [abs_of_nonneg hc, abs_of_nonpos hb, max_eq_right hb, min_eq_right hc]
        simp
      · rw [abs_of_nonpos hc, abs_of_nonneg hb, max_eq_left hb, min_eq_left hc]
        simp
      · rw [abs_of_nonpos hc, abs_of_nonpos hb, max_eq_right hb, min_eq_left hc]
        simp
        omega

/-- The exchange relation of geometric type: the product of the old and the new cluster variable is
the sum of two monomials in the cluster and the frozen variables, with the positive and the negative
entries of the column of the extended exchange matrix as exponents. -/
theorem exchange_relation (h : S.IsGeometricType u E) (k : ι) :
    S.x k * (S.mutate k).x k =
      (∏ i, S.x i ^ (E (Sum.inl i) k).toNat) * ∏ j, coeff (u j) ^ (E (Sum.inr j) k).toNat +
        (∏ i, S.x i ^ (-E (Sum.inl i) k).toNat) * ∏ j, coeff (u j) ^ (-E (Sum.inr j) k).toNat := by
  have hB : ∀ i j, E (Sum.inl i) j = S.B i j := fun i j => congrFun (congrFun h.toRows₁_eq i) j
  have hq : (S.y k + 1) * ∏ j, u j ^ (-E (Sum.inr j) k).toNat = 1 := by
    rw [h.y_eq k, monomial_add_one h.isTropicalSemifield, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← zpow_natCast, ← zpow_add]
    simp only [Matrix.toRows₂_apply]
    rw [show min (E (Sum.inr j) k) 0 + ((-E (Sum.inr j) k).toNat : ℤ) = 0 by omega, zpow_zero]
  have hp : S.y k * ∏ j, u j ^ (-E (Sum.inr j) k).toNat = ∏ j, u j ^ (E (Sum.inr j) k).toNat := by
    rw [h.y_eq k, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add]
    congr 1
    simp only [Matrix.toRows₂_apply]
    omega
  have hq' := congrArg (coeff (F := F)) hq
  have hp' := congrArg (coeff (F := F)) hp
  simp only [map_mul, map_one, map_prod, map_pow] at hq' hp'
  have hz : ∀ a : ℤ, (max a 0).toNat = a.toNat := fun a => by omega
  refine mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hq') ?_
  rw [SemifieldSeedTest.mutate_exchange_relation]
  simp only [hB, hz]
  linear_combination -(coeff (S.y k) * ∏ i, S.x i ^ (S.B i k).toNat +
    ∏ i, S.x i ^ (-S.B i k).toNat) * hq' +
      (∏ i, S.x i ^ (S.B i k).toNat) * coeff (S.y k + 1) * hp'

end Cluster.GeometricTypeTest
