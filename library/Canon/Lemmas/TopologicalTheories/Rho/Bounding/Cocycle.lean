/-
A cocycle on a path connected space inducing a given homomorphism on a subspace.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Transport
import Canon.TopManifold.RhoInvariant

/-!
# Cocycles extending a homomorphism

A homomorphism of the fundamental group of a path connected space comes from a group cocycle,
whose pull back along a map induces the composite homomorphism.

## Main results

* `FarTopology.Rho.exists_isGroupCocycle_inducesHom`: the cocycle.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant TopologicalFour

noncomputable section

namespace FarTopology.Rho

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {Γ : Type} [Group Γ]

/-- The simplex of a path, as a map of the standard simplex. -/
theorem toMap_pathSimplex {x y : X} (γ : Path x y) (s : stdSimplex ℝ (Fin 2)) :
    toMap (pathSimplex γ) s = γ ⟨s 1, coord_one_mem s⟩ :=
  rfl

/-- **A homomorphism of the fundamental group comes from a group cocycle**: on a path connected
space, with pull back along a map inducing the composite homomorphism. -/
theorem exists_isGroupCocycle_inducesHom [PathConnectedSpace X] (i : C(M, X)) (x : M)
    (ψ : FundamentalGroup X (i x) →* Γ) :
    ∃ a : singularCochain X Γ 1, IsGroupCocycle a ∧
      InducesHom (fun σ => a ((TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋1⦌) σ)) x
        (ψ.comp (FundamentalGroup.map i x)) := by
  obtain ⟨a, ha, hloop⟩ := Twisted.exists_cocycle_of_hom (i x) ψ
  refine ⟨a, isGroupCocycle_of_isCocycle ha, fun γ => ?_⟩
  have e : (TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋1⦌) (pathSimplex γ) =
      ofPath (γ.map i.continuous) := by
    refine (ofMap_toMap _).symm.trans ((congrArg ofMap (ContinuousMap.ext fun s => ?_)).trans
      (ofMap_toMap _))
    rw [toMap_ofPath]
    change i (toMap (pathSimplex γ) s) = _
    rw [toMap_pathSimplex]
    rfl
  exact (congrArg a e).trans (hloop _)

end FarTopology.Rho
