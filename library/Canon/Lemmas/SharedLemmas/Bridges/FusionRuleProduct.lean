import Canon.CategoryTheory.Monoidal.Fusion.SixJSymbol
import Canon.Lemmas.ModularData.Genus

/-!
# Products of multiplicity functions and the fusion rule algebra

The proof of the Verlinde formula multiplies functions `I → ℕ` by `ModularData.classMul N`, for any
structure constants `N` on a finite index set. The official product `FusionRule.mul` belongs to an
irreducible family closed under tensor products and takes coefficients in any commutative
semiring. For the multiplicities of such a family, finite and indexed by `I`, the two products
agree on natural coefficients.
-/

namespace SharedLemmas

open CategoryTheory FusionRule

variable {C : Type*} [Category C] [Preadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalCategory C] {I : Type*} [Fintype I] {V : I → C}

/-- The product of the fusion rule algebra on two elements with natural coefficients: its
coefficients are those of the product of multiplicity functions. -/
theorem fusionRuleMul_natCast (hV : IsIrreducibleClosedFamily k V) (R : Type*) [CommSemiring R]
    (x y : I →₀ ℕ) (c : I) :
    FusionRule.mul hV R (x.mapRange (Nat.castAddMonoidHom R) (map_zero _))
        (y.mapRange (Nat.castAddMonoidHom R) (map_zero _)) c =
      (ModularData.classMul (fun a b c => fusionCoeff k (V a) (V b) (V c)) x y c : ℕ) := by
  classical
  have h0 : ∀ a b, (∑ c ∈ (hV.finite_fusionCoeff a b).toFinset,
      Finsupp.single c (fusionCoeff k (V a) (V b) (V c) : R)) c =
        (fusionCoeff k (V a) (V b) (V c) : R) := fun a b => by
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ite_eq_left_iff, not_not]
    exact fun h => by rw [h, Nat.cast_zero]
  simp only [FusionRule.mul, Finsupp.linearCombination_apply, Finsupp.sum_fintype, zero_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.mapRange_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, h0, ModularData.classMul, Nat.cast_sum, Nat.cast_mul, smul_eq_mul,
    Finset.mul_sum, mul_assoc, implies_true, Nat.coe_castAddMonoidHom]

/-- Over the natural numbers the two products are equal. -/
theorem fusionRuleMul_eq_classMul (hV : IsIrreducibleClosedFamily k V) (x y : I →₀ ℕ) :
    ⇑(FusionRule.mul hV ℕ x y) =
      ModularData.classMul (fun a b c => fusionCoeff k (V a) (V b) (V c)) x y := by
  have h : ∀ z : I →₀ ℕ, z.mapRange (Nat.castAddMonoidHom ℕ) (map_zero _) = z := fun z => by
    ext; simp
  ext c
  simpa only [h, Nat.cast_id] using fusionRuleMul_natCast hV ℕ x y c

end SharedLemmas
