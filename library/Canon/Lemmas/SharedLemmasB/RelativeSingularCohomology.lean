import Canon.AlgebraicTopology.RelativeCohomology
import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.Lemmas.SingularHomology.MayerVietoris

/-!
# Two definitions of relative singular cohomology

The cohomology of a space `X` relative to a subset `S` is defined by the cochains whose pull-back
to `S` is zero, with the alternating coboundary (`AlgebraicTopology.relativeCohomology`), and by
the cochains that vanish on every simplex lying in a member of a family of subsets, with the
coboundary that carries a sign depending on the degree
(`AlgebraicTopology.relativeSingularCohomology`). For the family `{S}` the cocycles and the
coboundaries are the same, so the two modules are.

## Main results

* `SharedLemmasB.relativeSingularCocycles_eq`, `SharedLemmasB.relativeSingularCoboundaries_eq`:
  the submodules agree.
* `SharedLemmasB.relativeCohomologyEquiv`: the identity of cochains induces a linear equivalence.
-/

universe u

open AlgebraicTopology CategoryTheory Simplicial Opposite

namespace SharedLemmasB

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
  (X : Type u) [TopologicalSpace X] (S : Set X)

/-- The two coboundaries of singular cochains differ by the sign `(-1) ^ n` in degree `n`. -/
theorem singularCochainCoboundary_eq_smul (n : ℕ) :
    singularCochainCoboundary R M (TopCat.of X) n =
      (-1 : ℤ) ^ n • singularCoboundary R X M n := by
  ext φ σ
  simp only [singularCochainCoboundary, singularCoboundary, LinearMap.smul_apply,
    LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply, LinearMap.funLeft_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/-- A cochain pulls back to zero on `S` if and only if it vanishes on the simplices that lie
in `S`. -/
theorem relativeSingularCochains_eq (n : ℕ) :
    relativeSingularCochains R M (TopCat.of X) {S} n = relativeCochains R X M S n := by
  ext φ
  simp only [relativeSingularCochains, relativeCochains, singularCochainMap, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.proj_apply, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro h
    funext τ
    exact h _ (SingularHomology.range_toSSetObjEquiv_map_subspaceι S _ τ)
  · intro h σ hσ
    obtain ⟨τ, rfl⟩ := SingularHomology.exists_toSSet_map_subspaceι_app_eq S _ σ hσ
    exact congrFun h τ

/-- The relative cocycles of the two definitions are the same cochains. -/
theorem relativeSingularCocycles_eq (n : ℕ) :
    relativeSingularCocycles R M (TopCat.of X) {S} n = relativeCocycles R X M S n := by
  rw [relativeSingularCocycles, relativeCocycles, relativeSingularCochains_eq, singularCocycles,
    singularCocyclesB, singularCochainCoboundary_eq_smul]
  congr 1
  ext φ
  obtain h | h := neg_one_pow_eq_or ℤ n <;> simp [h]

/-- The relative coboundaries of the two definitions are the same cochains. -/
theorem relativeSingularCoboundaries_eq (n : ℕ) :
    relativeSingularCoboundaries R M (TopCat.of X) {S} n = relativeCoboundaries R X M S n := by
  cases n with
  | zero => rfl
  | succ m =>
    have key := relativeSingularCochains_eq R M X S m
    rw [relativeSingularCoboundaries, relativeCoboundaries, singularCochainCoboundary_eq_smul]
    obtain h | h := neg_one_pow_eq_or ℤ m
    · rw [h, one_smul]
      exact congrArg _ key
    · rw [h, neg_one_smul, Submodule.map_neg]
      exact congrArg _ key

/-- **The two relative cohomologies of a pair agree**: the class of a relative cocycle goes to
the class of the same cochain. -/
noncomputable def relativeCohomologyEquiv (n : ℕ) :
    relativeCohomology R X M S n ≃ₗ[R]
      relativeSingularCohomology R M (TopCat.of X) {S} n :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (relativeSingularCocycles_eq R M X S n).symm)
    (by
      rw [relativeSingularCoboundaries_eq]
      exact (Submodule.map_equiv_eq_comap_symm _ _).trans rfl)

/-- The equivalence does not change the cochain. -/
@[simp]
theorem relativeCohomologyEquiv_mk (n : ℕ) (φ : relativeCocycles R X M S n) :
    relativeCohomologyEquiv R M X S n (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk ⟨φ, (relativeSingularCocycles_eq R M X S n).ge φ.2⟩ :=
  rfl

end SharedLemmasB
