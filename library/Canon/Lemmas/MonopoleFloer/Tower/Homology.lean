/-
The homology of a tower.
-/
import Canon.Lemmas.FloerAnalysis.Fix.PolynomialHomologyMap
import Canon.MonopoleFloer.FloerComplex
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# The homology of a tower

A complex without differential, whose generators have the numbers `0, 1, …`, and whose map `U` takes
each generator to a multiple of the one before it by a unit, has the homology of a tower.

## Main definition

* `MonopoleFloer.lower R`: the map of the finitely supported sequences to the one before.

## Main results

* `MonopoleFloer.nonempty_checkHomology_equiv`: the “to” homology.
* `MonopoleFloer.nonempty_hatCohomology_equiv`: the “from” cohomology.
-/

open scoped Polynomial
open Module HeegaardFloer

noncomputable section

namespace MonopoleFloer

variable (R : Type*) [CommRing R]

/-- The map that moves the entries of finitely supported sequences to the place before and forgets
the first one. -/
def lower : Module.End R (ℕ →₀ R) :=
  Finsupp.lcomapDomain Nat.succ Nat.succ_injective

variable {R}

/-- Without differential the homology is the module. -/
theorem nonempty_polynomialHomology_zero_equiv {M : Type*} [AddCommGroup M] [Module R M]
    (V : Module.End R M) : Nonempty (polynomialHomology V 0 ≃ₗ[R[X]] Module.AEval' V) := by
  have h1 : stableCycles V 0 = ⊤ := eq_top_iff.2 fun v _ P => rfl
  have h2 : (Submodule.span R[X] (Module.AEval'.of V '' (LinearMap.range (0 : Module.End R M) :
      Set M))).submoduleOf (stableCycles V 0) = ⊥ := by
    rw [LinearMap.range_zero, Submodule.bot_coe, Set.image_singleton, map_zero,
      Submodule.span_zero_singleton, Submodule.submoduleOf, Submodule.comap_bot,
      Submodule.ker_subtype]
  exact ⟨(Submodule.quotEquivOfEqBot _ h2).trans (LinearEquiv.ofTop _ h1)⟩

/-- The endomorphism of the matrix zero is zero. -/
theorem matrixEndomorphism_eq_zero {G : Type*} {k : G → G → R} (h : ∀ x y, k x y = 0) :
    matrixEndomorphism k = 0 :=
  Finsupp.lhom_ext fun x r => by simp [matrixEndomorphism, h]

variable {A : Type*} {S U : Set A}

/-- **The “to” homology of a tower** of stable classes. -/
theorem nonempty_checkHomology_equiv (N : ℕ ≃ S) {m mb : A → A → R}
    (h : ∀ n : ℕ, IsUnit (mb (N (n + 1)) (N n)))
    (h0 : ∀ i j : ℕ, i ≠ j + 1 → mb (N i) (N j) = 0) :
    Nonempty (matrixModuleHomology (checkMatrix ∅ S U (0 : A → A → R) 0)
      (checkMapMatrix ∅ S U 0 0 m mb) ≃ₗ[R[X]] Module.AEval' (lower R)) := by
  choose w hw using h
  let N' : ℕ ≃ ↥(∅ ∪ S) := N.trans (Equiv.setCongr (Set.empty_union S).symm)
  -- the generators, scaled so that the map takes each of them to the one before
  let B : Basis ℕ R (↥(∅ ∪ S) →₀ R) := (Finsupp.basisSingleOne.reindex N'.symm).unitsSMul
    fun n => (∏ i ∈ Finset.range n, w i)⁻¹
  have hB (n : ℕ) : B n = (∏ i ∈ Finset.range n, w i)⁻¹ • Finsupp.single (N' n) 1 := by
    simp [B, Basis.unitsSMul_apply]
  let V := matrixEndomorphism (checkMapMatrix ∅ S U 0 0 m mb)
  have hk (i j : ℕ) : checkMapMatrix ∅ S U 0 0 m mb (N' i) (N' j) = mb (N i) (N j) := by
    simp [checkMapMatrix, N']
  have hs (i : ℕ) : V (Finsupp.single (N' i) 1) =
      ∑ᶠ j, Finsupp.single (N' j) (mb (N i) (N j)) := by
    simp only [V, matrixEndomorphism, Finsupp.linearCombination_single, one_smul, ← hk]
    exact (finsum_comp_equiv N').symm
  have hV0 : V (B 0) = 0 := by
    rw [hB, Finset.prod_range_zero, inv_one, one_smul, hs]
    exact finsum_eq_zero_of_forall_eq_zero fun j => by
      rw [h0 0 j j.succ_ne_zero.symm, Finsupp.single_zero]
  have hV1 (n : ℕ) : V (B (n + 1)) = B n := by
    rw [hB, hB, Units.smul_def, map_smul, hs, finsum_eq_single _ n fun j hj => by
      rw [h0 _ j (by omega), Finsupp.single_zero], ← hw, Finset.prod_range_succ, mul_inv]
    simp [Units.smul_def]
  have hV : B.repr.toLinearMap ∘ₗ V = lower R ∘ₗ B.repr.toLinearMap := B.ext fun n => by
    cases n with
    | zero => simp [hV0, lower, Finsupp.lcomapDomain]
    | succ n => simp [hV1, lower, Finsupp.lcomapDomain]
  obtain ⟨f⟩ := FloerAnalysis.nonempty_polynomialHomology_equiv (U := V) (δ := 0) (U' := lower R)
    (δ' := 0) B.repr (LinearMap.congr_fun hV) fun v => by simp
  obtain ⟨g⟩ := nonempty_polynomialHomology_zero_equiv (lower R)
  have h1 : matrixEndomorphism (checkMatrix ∅ S U (0 : A → A → R) 0) = 0 :=
    matrixEndomorphism_eq_zero fun x y => by simp [checkMatrix]
  rw [matrixModuleHomology, h1]
  exact ⟨f.trans g⟩

/-- **The “from” cohomology of a tower** of unstable classes. -/
theorem nonempty_hatCohomology_equiv (N : ℕ ≃ U) :
    Nonempty (matrixHomology (fun x y => hatMatrix ∅ S U (0 : A → A → R) 0 y x) ≃ₗ[R]
      (ℕ →₀ R)) := by
  have h0 : matrixEndomorphism (fun x y => hatMatrix ∅ S U (0 : A → A → R) 0 y x) = 0 :=
    matrixEndomorphism_eq_zero fun x y => by simp [hatMatrix]
  have h1 : (LinearMap.range (matrixEndomorphism fun x y => hatMatrix ∅ S U (0 : A → A → R) 0 y
      x)).submoduleOf (LinearMap.ker (matrixEndomorphism fun x y =>
        hatMatrix ∅ S U (0 : A → A → R) 0 y x)) = ⊥ := by
    rw [h0, LinearMap.range_zero, Submodule.submoduleOf, Submodule.comap_bot,
      Submodule.ker_subtype]
  exact ⟨(Submodule.quotEquivOfEqBot _ h1).trans ((LinearEquiv.ofTop _ (by
    rw [h0, LinearMap.ker_zero])).trans (Finsupp.domLCongr
      (N.trans (Equiv.setCongr (Set.empty_union U).symm)).symm))⟩

end MonopoleFloer
