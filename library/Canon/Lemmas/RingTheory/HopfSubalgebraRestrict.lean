import Canon.RingTheory.HopfAlgebra.HopfSubalgebra
import Canon.Lemmas.Hopf.SubalgebraHopf

/-!
# The Hopf algebra structure of a Hopf subalgebra

* `HopfAlgebra.IsHopfSubalgebra.exists_hopfAlgebra_bialgHom`: a Hopf subalgebra of a Hopf algebra
  over a field has a Hopf algebra structure for which the inclusion is a map of bialgebras
  commuting with the antipodes.
-/

open scoped TensorProduct
open Coalgebra

namespace HopfAlgebra

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- A Hopf subalgebra is a Hopf algebra under the restricted structure maps. -/
theorem IsHopfSubalgebra.exists_hopfAlgebra_bialgHom {K : Subalgebra k H}
    (hK : IsHopfSubalgebra K) :
    ∃ i : HopfAlgebra k K, letI := i.toAlgebra; letI := i; ∃ f : K →ₐc[k] H,
      ∀ x : K, f x = (x : H) ∧ ((antipode k x : K) : H) = antipode k (x : H) := by
  have hΔ : ∀ x : K, comul (R := k) (x : H) ∈ (K.tensorVal (K := k)).range := fun x => by
    obtain ⟨y, hy⟩ := hK.comul_mem x x.2
    refine ⟨y, ?_⟩
    rw [← hy]
    clear hy
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have hε : ∀ x : K, counit (R := k) (x : H) ∈ (algebraMap k k).range := fun x => ⟨_, rfl⟩
  have hS : ∀ x : K, antipode k (x : H) ∈ K := fun x => hK.antipode_mem x x.2
  let i := K.hopfAlgebraOfFractionRing hΔ hε hS
  refine ⟨i, ?_⟩
  let f : K →ₐc[k] H := BialgHom.ofAlgHom K.val
    (AlgHom.ext fun x => (K.algebraMap_counitOfFractionRing hε x).symm)
    (AlgHom.ext fun x => by
      show Algebra.TensorProduct.map K.val K.val (K.comulOfFractionRing hΔ x) =
        comul (R := k) (x : H)
      rw [← K.tensorVal_comulOfFractionRing hΔ x]
      generalize K.comulOfFractionRing hΔ x = y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add a b ha hb => simp [ha, hb])
  exact ⟨f, fun x => ⟨rfl, rfl⟩⟩

end HopfAlgebra
