/-
The index of an endomorphism of a finite product given in each factor.
-/
import Canon.Lemmas.NegativeDefiniteFilling.TriangleRank
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# The index of a product

The plus homology of a rational homology sphere is the product over its `Spin^c` structures and
`U` acts factor by factor.  Its index is the sum of those of the factors, so the number of
structures when each has one tower.

## Main results

* `FloerAnalysis.IndexAdditivity.hasFiniteIndex_and_index_piMap`: the index of a product.
-/

open Module Function

noncomputable section

namespace FloerAnalysis

namespace IndexAdditivity

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, AddCommGroup (A i)]
  [∀ i, Module K (A i)] {u : ∀ i, Module.End K (A i)}

variable (u) in
/-- The endomorphism of a product given in each factor. -/
def piMap : Module.End K (∀ i, A i) :=
  LinearMap.pi fun i => u i ∘ₗ LinearMap.proj i

omit [Fintype ι] in
/-- The powers act in each factor. -/
theorem piMap_pow_apply (n : ℕ) (x : ∀ i, A i) (i : ι) :
    (piMap u ^ n) x i = (u i ^ n) (x i) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    rfl

/-- **The index of a product is the sum.** -/
theorem hasFiniteIndex_and_index_piMap (hu : ∀ i, HasFiniteIndex (u i)) :
    HasFiniteIndex (piMap u) ∧ (piMap u).index = ∑ i, (u i).index := by
  classical
  have hfk : ∀ i, FiniteDimensional K (LinearMap.ker (u i)) := fun i => (hu i).1
  have hfc : ∀ i, FiniteDimensional K (A i ⧸ LinearMap.range (u i)) := fun i => (hu i).2
  let ek : LinearMap.ker (piMap u) ≃ₗ[K] ∀ i, LinearMap.ker (u i) :=
    { toFun := fun x i => ⟨x.1 i, congrFun x.2 i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨fun i => (y i).1, funext fun i => (y i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hr : LinearMap.range (piMap u) = Submodule.pi Set.univ fun i => LinearMap.range (u i) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩ i -
      exact ⟨y i, rfl⟩
    · intro hx
      choose y hy using fun i => hx i trivial
      exact ⟨y, funext hy⟩
  let ec : ((∀ i, A i) ⧸ LinearMap.range (piMap u)) ≃ₗ[K] ∀ i, A i ⧸ LinearMap.range (u i) :=
    (Submodule.quotEquivOfEq _ _ hr).trans (Submodule.quotientPi fun i => LinearMap.range (u i))
  refine ⟨⟨ek.symm.finiteDimensional, ec.symm.finiteDimensional⟩, ?_⟩
  rw [LinearMap.index_eq_finrank_sub, ek.finrank_eq, ec.finrank_eq, Module.finrank_pi_fintype,
    Module.finrank_pi_fintype, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  rfl

end IndexAdditivity

end FloerAnalysis

end
