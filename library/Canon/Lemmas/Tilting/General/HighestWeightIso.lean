/-
Isomorphic indecomposable tilting modules have the same highest weight.
-/
import Canon.Lemmas.Tilting.Representation
import Canon.Tilting.Category

/-!
# The highest weight of an indecomposable tilting module is an isomorphism invariant

An isomorphism of representations of the restricted quantum group carries weight spaces onto
weight spaces, so isomorphic representations have the same weights
(`Tilting.weightSpace_ne_bot_of_iso`).  For a Cartan datum of finite type it follows that two
isomorphic indecomposable tilting modules have the same highest weight
(`Tilting.eq_of_isIndecomposableTilting_of_iso`): each of the two highest weights is the other
minus a sum of simple roots.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

omit [Fintype I] [Algebra ℚ k] in
variable {C ζ} in
/-- Isomorphic representations of the restricted quantum group have the same weights. -/
theorem weightSpace_ne_bot_of_iso
    {M M' : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (e : M ≅ M')
    {x : I → ℤ} (h : RestrictedUq.weightSpace M.ρ x ≠ ⊥) :
    RestrictedUq.weightSpace M'.ρ x ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h
  refine (Submodule.ne_bot_iff _).2 ⟨Hopf.FDRep.linearEquivOfIso e v,
    RestrictedUq.map_weightSpace_le (Hopf.FDRep.isRepHom_linearEquivOfIso e) x ⟨v, hv, rfl⟩,
    fun h0 => hv0 ?_⟩
  exact (Hopf.FDRep.linearEquivOfIso e).map_eq_zero_iff.1 h0

/-- For a Cartan datum of finite type, isomorphic indecomposable tilting modules have the same
highest weight. -/
theorem eq_of_isIndecomposableTilting_of_iso [Fact C.IsFiniteType] {x y : I → ℤ}
    {M M' : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (h : IsIndecomposableTilting C ζ x M) (h' : IsIndecomposableTilting C ζ y M')
    (e : M ≅ M') : x = y := by
  have hC : C.IsFiniteType := Fact.out
  obtain ⟨β, hβ, e1⟩ := C.mem_closure_range_simpleRoot_iff.1
    (h.2.2.2 y (weightSpace_ne_bot_of_iso e.symm h'.2.2.1))
  obtain ⟨γ, hγ, e2⟩ := C.mem_closure_range_simpleRoot_iff.1
    (h'.2.2.2 x (weightSpace_ne_bot_of_iso e h.2.2.1))
  have h0 := C.eq_zero_of_toWeight_add_eq_zero hC hβ hγ (by rw [← e1, ← e2]; abel)
  rw [h0.1, C.toWeight_zero] at e1
  exact sub_eq_zero.1 e1

end Tilting
