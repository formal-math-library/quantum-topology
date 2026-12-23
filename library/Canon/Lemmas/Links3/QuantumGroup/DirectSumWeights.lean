/-
The weights of a direct sum of representations of the restricted quantum group.
-/
import Canon.QuantumGroup.RestrictedWeight
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.Sl3VectorRestricted
import Canon.Lemmas.Tilting.TrivialModule

/-!
# The weights of a direct sum

A vector of a direct sum of two representations of the restricted quantum group has a given weight
when both components have it, so the weights of the sum are those of the summands.

* `QuantumGroup.RestrictedUq.mem_weightSpace_prodRep`: the weight spaces of a direct sum.
* `QuantumGroup.RestrictedUq.weightSpace_prodRep_ne_bot`: its weights.
* `QuantumGroup.Sl3Vector.trivialSum k ζ`: the direct sum of the trivial module and the vector
  module of quantum `𝔰𝔩₃`, with its weights `0`, `(1, 0)`, `(-1, 1)` and `(0, -1)`
  (`QuantumGroup.Sl3Vector.weightSpace_trivialSum_ne_bot`).
-/

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
variable {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
variable {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}
variable {σ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W}

/-- A vector of a direct sum has weight `x` when both components have weight `x`. -/
theorem mem_weightSpace_prodRep {x : I → ℤ} {v : V × W} :
    v ∈ weightSpace (Hopf.prodRep ρ σ) x ↔ v.1 ∈ weightSpace ρ x ∧ v.2 ∈ weightSpace σ x := by
  refine ⟨fun h => ⟨fun i => ⟨?_, fun t => ?_⟩, fun i => ⟨?_, fun t => ?_⟩⟩,
    fun h i => ⟨?_, fun t => ?_⟩⟩
  · exact congrArg Prod.fst (h i).1
  · exact congrArg Prod.fst ((h i).2 t)
  · exact congrArg Prod.snd (h i).1
  · exact congrArg Prod.snd ((h i).2 t)
  · exact Prod.ext (h.1 i).1 (h.2 i).1
  · exact Prod.ext ((h.1 i).2 t) ((h.2 i).2 t)

/-- The weights of a direct sum are the weights of the two summands. -/
theorem weightSpace_prodRep_ne_bot {x : I → ℤ} :
    weightSpace (Hopf.prodRep ρ σ) x ≠ ⊥ ↔ weightSpace ρ x ≠ ⊥ ∨ weightSpace σ x ≠ ⊥ := by
  simp only [Submodule.ne_bot_iff, mem_weightSpace_prodRep]
  constructor
  · rintro ⟨v, ⟨h1, h2⟩, hv⟩
    by_cases h : v.1 = 0
    · exact Or.inr ⟨v.2, h2, fun h0 => hv (Prod.ext h h0)⟩
    · exact Or.inl ⟨v.1, h1, h⟩
  · rintro (⟨v, h, hv⟩ | ⟨v, h, hv⟩)
    · exact ⟨(v, 0), ⟨h, zero_mem _⟩, fun h0 => hv (congrArg Prod.fst h0)⟩
    · exact ⟨(0, v), ⟨zero_mem _, h⟩, fun h0 => hv (congrArg Prod.snd h0)⟩

end RestrictedUq

namespace Sl3Vector

variable (k : Type*) [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- The direct sum of the trivial module and the vector module of quantum `𝔰𝔩₃`. -/
noncomputable def trivialSum :
    RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 2)) k ζ →ₐ[k]
      Module.End k (k × (Fin 3 → k)) :=
  Hopf.prodRep (Hopf.trivialRep k _) (restrictedAction k ζ)

/-- The weights of `trivialSum` are `0` and the weights of the vector module. -/
theorem weightSpace_trivialSum_ne_bot {y : Fin 2 → ℤ} :
    RestrictedUq.weightSpace (trivialSum k ζ) y ≠ ⊥ ↔ y = 0 ∨ ∃ j, weightCoord j = y := by
  rw [trivialSum, RestrictedUq.weightSpace_prodRep_ne_bot]
  refine or_congr ⟨Tilting.eq_zero_of_weightSpace_trivialRep_ne_bot _ ζ, ?_⟩ ⟨fun hy => ?_, ?_⟩
  · rintro rfl
    rw [Tilting.weightSpace_trivialRep_zero]
    exact top_ne_bot
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hy
    by_contra hne
    push Not at hne
    exact hv0 (funext fun j => (mem_weightSpace_iff k ζ _ _).mp hv j (hne j))
  · rintro ⟨j, rfl⟩ h
    have h2 := single_mem_weightSpace k ζ j
    rw [h, Submodule.mem_bot] at h2
    have h3 := congrFun h2 j
    rw [Pi.single_eq_same] at h3
    exact one_ne_zero h3

end Sl3Vector

end QuantumGroup
