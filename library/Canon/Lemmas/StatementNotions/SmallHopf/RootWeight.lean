/-
The weights of an object over the quantum group of the root lattice.
-/
import Canon.Lemmas.QuantumGroup.RestrictedOfRootLattice
import Canon.QuantumGroup.LusztigRep
import Canon.QuantumGroup.RestrictedWeight

/-!
# The weights over the root lattice

An object of `Rep_q(G)` is a representation of the quantum group of the root lattice.  A vector
of degree `x` has there the weight whose coordinates are the values of the simple coroots at `x`.
-/

open QuantumGroup

noncomputable section

namespace StatementNotions.SmallHopf

universe u

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- A vector of degree `x` has the weight `i ↦ ⟨x, α_i^∨⟩` over the root lattice. -/
theorem weight_le_weightSpace (V : LusztigRep G k q) (x : Λ) :
    V.weight x ≤ RestrictedUq.weightSpace
      (V.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q)) fun i ↦ G.coroot i x := by
  refine fun v hv i ↦ ⟨?_, fun t ↦ ?_⟩
  · rw [AlgHom.comp_apply, RestrictedUq.ofRootLattice_K, Uq.rootSum_root, V.K_apply _ x v hv,
      G.latticeDatum_root, AddMonoidHom.smul_apply, smul_eq_mul, zpow_mul, zpow_natCast]
  · have e : RestrictedUq.ofRootLattice G.latticeDatum k q
        (RestrictedUq.kBinomial (RootDatum.rootLattice G.cartan) k q i 0 t) =
          RestrictedUq.kBinomial G.latticeDatum k q i 0 t :=
      congrArg (RestrictedUq.ofLusztigForm G.latticeDatum k q) (Subtype.ext
        ((map_kBinom (Uq.ofRootLattice (genericParameter ℚ) G.latticeDatum) _ _ _ _ _).trans
          (by rw [Uq.ofRootLattice_K, Uq.ofRootLattice_K, map_neg, Uq.rootSum_root])))
    rw [AlgHom.comp_apply, e, V.kBinomial_apply i 0 t x v hv, add_zero]

end StatementNotions.SmallHopf

end
