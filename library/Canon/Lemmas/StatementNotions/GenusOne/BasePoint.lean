import Canon.Lemmas.StatementNotions.GenusOne.BaseLocus
import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Base points are points of the special fibre

Lemmas only: let the elements of the field `k` in the local ring `R` represent all residue classes.
Then the members of `baseLocus` are points of the closure of `x` over `R`: the functions on the
chart `x i ≠ 0` have values in `k` at each member `v` with `v i ≠ 0`.

## Main result

* `StatementNotions.GenusOne.exists_algHom_of_mem_baseLocus`
-/

open IsLocalRing MvPolynomial

namespace StatementNotions.GenusOne

/-- The values of the homogenisation of a polynomial. -/
theorem eval₂_sum_monomial_mul {R L ι : Type*} [CommRing R] [Field L] (g : R →+* L) {y : ι → L}
    {i : ι} (hy : y i ≠ 0) (p : MvPolynomial ι R) :
    (∑ d ∈ p.support, monomial d (p.coeff d) * X i ^ (p.totalDegree - d.degree)).eval₂ g y =
      y i ^ p.totalDegree * p.eval₂ g fun j => y j / y i := by
  rw [eval₂_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∏ j ∈ d.support, (y j / y i) ^ d j = (∏ j ∈ d.support, y j ^ d j) / y i ^ d.degree := by
    simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  have h1 : d.degree ≤ p.totalDegree := le_totalDegree hd
  rw [h, eval₂_mul, eval₂_monomial, eval₂_pow, eval₂_X, pow_sub₀ _ hy h1, Finsupp.prod]
  ring

variable {R K ι k : Type*} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K] [Field k]
  [Algebra k R] [Algebra k K] [IsScalarTower k R K] {x : ι → K} {D : Submodule R K}

/-- A base point `v` with `v i ≠ 0` is a point of the special fibre: the functions on the chart
`x i ≠ 0` have values there. -/
theorem exists_algHom_of_mem_baseLocus
    (hk : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ maximalIdeal R) {v : ι → k}
    (hv : v ∈ baseLocus R k x D) {i : ι} (hi : v i ≠ 0) (hx : x i ≠ 0) :
    ∃ φ : chartRing R x i →ₐ[k] k, (∀ r ∈ maximalIdeal R, φ (algebraMap R _ r) = 0) ∧
      ∀ (j : ι) (h : x j / x i ∈ chartRing R x i), φ ⟨_, h⟩ = v j / v i := by
  -- the value of a function at the closed point
  obtain ⟨π, hπ⟩ : ∃ π : R →ₐ[k] k, ∀ r, π r = 0 ↔ r ∈ maximalIdeal R := by
    let e := AlgEquiv.ofBijective (Algebra.ofId k (ResidueField R))
      ⟨RingHom.injective _, fun y => by
        obtain ⟨r, rfl⟩ := residue_surjective y
        obtain ⟨c, hc⟩ := hk r
        rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at hc
        exact ⟨c, hc.symm⟩⟩
    exact ⟨e.symm.toAlgHom.comp (IsScalarTower.toAlgHom k R (ResidueField R)), fun r =>
      (map_eq_zero_iff e.symm e.symm.injective).trans (residue_eq_zero_iff r)⟩
  let θ : MvPolynomial ι R →ₐ[R] chartRing R x i :=
    aeval fun j => ⟨x j / x i, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hθ (p) : (θ p : K) = aeval (fun j => x j / x i) p :=
    comp_aeval_apply _ (chartRing R x i).val p
  have hθs : Function.Surjective (θ.restrictScalars k) := fun ⟨y, hy⟩ => by
    rw [chartRing, Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨p, rfl⟩ := hy
    exact ⟨p, Subtype.ext (hθ p)⟩
  let ψ := aevalTower π fun j => v j / v i
  have h : RingHom.ker (θ.restrictScalars k).toRingHom ≤ RingHom.ker ψ.toRingHom := fun p hp => by
    let F := ∑ d ∈ p.support, monomial d (p.coeff d) * X i ^ (p.totalDegree - d.degree)
    have hF : F.IsHomogeneous p.totalDegree := IsHomogeneous.sum _ _ _ fun d hd => by
      have h1 : d.degree ≤ p.totalDegree := le_totalDegree hd
      have h2 := (isHomogeneous_monomial (d := d) (p.coeff d) rfl).mul
        ((isHomogeneous_X R i).pow (p.totalDegree - d.degree))
      rwa [one_mul, Nat.add_sub_of_le h1] at h2
    have h1 : eval₂ (algebraMap R K) x F = 0 := by
      rw [eval₂_sum_monomial_mul _ hx]
      exact mul_eq_zero_of_right _ ((hθ p).symm.trans congr(($hp : K)))
    have h2 := hv _ (map (π : R →+* k) F) (hF.map _) (Submodule.mem_sup_right ?_)
    · rw [eval_map, eval₂_sum_monomial_mul _ hi] at h2
      exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hi)
    · rw [← neg_mem_iff, ← zero_sub, ← h1, aeval_def, eval₂_map, eval₂_eq, eval₂_eq,
        ← Finset.sum_sub_distrib]
      refine sum_mem fun d hd => ?_
      have h2 := Submodule.smul_mem_smul
        ((hπ (F.coeff d - algebraMap k R (π (F.coeff d)))).1 (by simp))
        (SetLike.prod_pow_mem_graded (fun n => Submodule.span R (Set.range x) ^ n) (fun _ => 1) x d
          (F := d.support) fun j _ => by
            rw [pow_one]
            exact Submodule.subset_span ⟨j, rfl⟩)
      have h3 : ∑ j ∈ d.support, d j • 1 = p.totalDegree := hF (mem_support_iff.1 hd)
      rw [← h3]
      convert h2 using 1
      rw [Algebra.smul_def, map_sub, ← IsScalarTower.algebraMap_apply, sub_mul]
      rfl
  refine ⟨AlgHom.liftOfSurjective _ hθs ψ h, fun r hr => ?_, fun j hj => ?_⟩
  · have h1 := AlgHom.liftOfSurjective_apply _ hθs ψ h (C r)
    rw [aevalTower_C, (hπ r).2 hr] at h1
    exact (congrArg _ (θ.commutes r).symm).trans h1
  · have h1 := AlgHom.liftOfSurjective_apply _ hθs ψ h (X j)
    rw [aevalTower_X] at h1
    refine Eq.trans (congrArg _ (Subtype.ext ?_)) h1
    exact ((hθ _).trans (aeval_X _ _)).symm

end StatementNotions.GenusOne
