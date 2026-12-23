import Canon.Other.Proofs.Lemmas.Manifold.OrderedComplex
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# The signed sum of the tetrahedra of an oriented singular three-manifold

Singular simplices attached to the tetrahedra compatibly with their faces sum, with the signs, to
a cycle: each triangle occurs once with each sign.
-/

noncomputable section

namespace Canon.OrientedSingularManifold

variable {V : Type} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)
  {X : Type} [TopologicalSpace X]

/-- The signed sum of singular tetrahedra with faces attached to the triangles is a cycle. -/
theorem singularBoundary_signedSum (τ : T.Simplex 3 → SingularSimplex X 3)
    (ρ : T.Simplex 2 → SingularSimplex X 2) (h : ∀ t i, (τ t).face i = ρ (t.face i)) :
    singularBoundary X 2 (∑ t, (T.sign t : ℤ) • (τ t).toChain) = 0 := by
  let g : T.Simplex 2 × ℤˣ → singularChains X 2 := fun q ↦ (q.2 : ℤ) • (ρ q.1).toChain
  let e : T.Simplex 3 × Fin 4 → T.Simplex 2 × ℤˣ := fun p ↦ (p.1.face p.2, T.inducedSign p)
  have he : Function.Bijective e := by
    refine ⟨fun p q hpq ↦ (T.existsUnique_coface (q.1.face q.2) (T.inducedSign q)).unique
      ⟨congrArg Prod.fst hpq, congrArg Prod.snd hpq⟩ ⟨rfl, rfl⟩, fun q ↦ ?_⟩
    obtain ⟨p, hp, -⟩ := T.existsUnique_coface q.1 q.2
    exact ⟨p, Prod.ext hp.1 hp.2⟩
  calc singularBoundary X 2 (∑ t, (T.sign t : ℤ) • (τ t).toChain)
      = ∑ p : T.Simplex 3 × Fin 4, g (e p) := by
        rw [map_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [map_zsmul, singularBoundary_toChain]
        refine (map_sum (zsmulAddGroupHom (α := singularChains X 2) (T.sign t : ℤ)) _ _).trans ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        show (T.sign t : ℤ) • ((-1 : ℤ) ^ (i : ℕ) • ((τ t).face i).toChain) = _
        rw [h, ← mul_zsmul]
        simp [g, e, inducedSign, mul_comm]
    _ = ∑ q, g q := Fintype.sum_bijective e he _ _ fun _ ↦ rfl
    _ = 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)]
        simp [g]

end Canon.OrientedSingularManifold

end
