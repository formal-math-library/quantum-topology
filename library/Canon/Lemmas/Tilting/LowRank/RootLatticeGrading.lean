/-
The category of a quantum group is graded by the weights modulo the root lattice.
-/
import Canon.Lemmas.Tilting.LowRank.IntegerWeight

/-!
# The grading of the category of a quantum group by weights modulo the root lattice

Every weight of an indecomposable tilting module differs from the highest one by an element of
the root lattice, the weights of a tensor product are sums of weights of the factors, and a
homomorphism preserves weights.  So in the category of the quantum group the class of the module
of highest weight `z` can occur in the product of those of `x` and `y` only when `z` and `x + y`
agree modulo the root lattice.

## Main results

* `Tilting.quantumGroupCategory.sub_mem_closure_simpleRoot_of_hom_tensor_ne_zero`: the grading.
-/

open QuantumGroup CategoryTheory MonoidalCategory CategoryTheory.Limits

universe v u

namespace Tilting

variable {I : Type v} (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- A nonzero homomorphism from the indecomposable tilting module of highest weight `z` to the
tensor product of those of highest weights `x` and `y` puts `z - (x + y)` in the root lattice. -/
theorem sub_mem_closure_simpleRoot_of_hom_ne_zero {x y z : I → ℤ}
    {A B T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hA : IsIndecomposableTilting C ζ x A) (hB : IsIndecomposableTilting C ζ y B)
    (hT : IsIndecomposableTilting C ζ z T) (g : T ⟶ A ⊗ B) (hg : g ≠ 0) :
    z - (x + y) ∈ AddSubgroup.closure (Set.range C.simpleRoot) := by
  by_contra hne
  refine hg (Hopf.FDRep.hom_ext (hT.1.1.ext fun μ u hu => ?_))
  by_contra hu'
  have hu0 : u ≠ 0 := fun h0 => hu' (by rw [h0, map_zero, map_zero])
  obtain ⟨a, b, ha, hb, rfl⟩ :=
    RestrictedUq.exists_add_eq_of_weightSpace_tensorRep_ne_bot hA.1.1 hB.1.1
      ((Submodule.ne_bot_iff _).2 ⟨g.1 u, RestrictedUq.map_weightSpace_le g.2 _ ⟨u, hu, rfl⟩,
        fun h0 => hu' (h0.trans (LinearMap.zero_apply u).symm)⟩)
  have hin : ∀ {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} {p q : I → ℤ},
      IsIndecomposableTilting C ζ p M → RestrictedUq.weightSpace M.ρ q ≠ ⊥ →
      p - q ∈ AddSubgroup.closure (Set.range C.simpleRoot) := fun hM hq =>
    AddSubmonoid.closure_le.2 AddSubgroup.subset_closure (hM.2.2.2 _ hq)
  refine hne ?_
  have h := sub_mem (hin hT ((Submodule.ne_bot_iff _).2 ⟨u, hu, hu0⟩))
    (add_mem (hin hA ha) (hin hB hb))
  convert h using 1
  abel

/-- **The grading by weights modulo the root lattice.**  In the category of the quantum group a
nonzero morphism from the class of the indecomposable tilting module of highest weight `z` to
the product of the classes of those of highest weights `x` and `y` puts `z - (x + y)` in the
root lattice. -/
theorem quantumGroupCategory.sub_mem_closure_simpleRoot_of_hom_tensor_ne_zero [Fintype I]
    {x y z : I → ℤ} (A B T : (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hA : IsIndecomposableTilting C ζ x A.obj) (hB : IsIndecomposableTilting C ζ y B.obj)
    (hT : IsIndecomposableTilting C ζ z T.obj)
    (f : (quantumGroupCategory.functor C ζ).obj T ⟶
      (quantumGroupCategory.functor C ζ).obj A ⊗ (quantumGroupCategory.functor C ζ).obj B)
    (hf : f ≠ 0) : z - (x + y) ∈ AddSubgroup.closure (Set.range C.simpleRoot) := by
  obtain ⟨g, hg⟩ :=
    (quantumGroupCategory.negligible C ζ).quotientFunctor_map_surjective T (A ⊗ B) f
  refine Tilting.sub_mem_closure_simpleRoot_of_hom_ne_zero C ζ hA hB hT g.hom fun h0 => hf ?_
  have h1 : g = 0 := ObjectProperty.hom_ext _ h0
  have : (quantumGroupCategory.functor C ζ).Additive := TensorIdeal.quotientFunctor_additive _
  exact hg.symm.trans (by rw [h1]; exact (quantumGroupCategory.functor C ζ).map_zero _ _)

end Tilting
