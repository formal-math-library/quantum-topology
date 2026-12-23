/-
Closed four-manifolds have equal twisted and ordinary signatures.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Closed.NerveTransfer
import Canon.Lemmas.TopologicalTheories.Rho.Vanishing
import Canon.Lemmas.TopManifold.Basic

/-!
# The closed signature theorem

For a group cocycle with values in a poly-torsion-free-abelian group on a closed four-manifold,
the twisted signature of a locally generating cycle is the ordinary one: on a fine nerve both are
signatures of twists of one controlled duality.

## Main results

* `FarTopology.Rho.hasClosedSignatures`: the equality of the signatures.
-/

open Matrix AlgebraicTopology GroupRing
open TopManifold TopManifold.IsEquivariantL2Signature
open TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank
open FarTopology.Rho.Duality (idxPos coboundary cupMatrix symmetrise)

noncomputable section

open scoped Classical

namespace FarTopology.Rho

attribute [local instance] groupStarRing

/-- Over an empty space every intersection pairing has the signature of the empty matrix. -/
theorem hasPairingSignature_cocyclePairing_of_isEmpty {X : Type} [TopologicalSpace X] [IsEmpty X]
    {Γ : Type} [Group Γ] (a : singularCochain X Γ 1) (z : singularChain X 4) :
    HasPairingSignature (cocyclePairing a z ∅)
      (l2Signature (0 : Matrix (Fin 0) (Fin 0) (MonoidAlgebra ℂ Γ))) := by
  have h0 : z = 0 :=
    Finsupp.ext fun σ => isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))
  refine ⟨0, Fin.elim0, fun x => ⟨1, one_ne_zero, Fin.elim0, fun w => ?_⟩, ?_⟩
  · simp [cocyclePairing, equivariantPairing, h0]
  · refine (congrArg (IsL2Signature · _) (funext fun i => Fin.elim0 i)).mpr
      (isL2Signature_l2Signature (A := (0 : Matrix (Fin 0) (Fin 0) (MonoidAlgebra ℂ Γ)))
        (Matrix.ext fun i => i.elim0) (Equiv.refl _))

/-- **Closed signatures.**  Over a poly-torsion-free-abelian group the twisted signature of a
closed four-manifold is the ordinary one. -/
theorem hasClosedSignatures {Γ : Type} [Group Γ] (hΓ : Group.IsPolyTorsionFreeAbelian Γ) :
    HasClosedSignatures Γ := by
  intro X _ _ _ _ hX a z ha hz
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have hF := hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ
  cases isEmpty_or_nonempty X with
  | inl h =>
    exact ⟨_, hasPairingSignature_cocyclePairing_of_isEmpty a z,
      hasPairingSignature_cocyclePairing_of_isEmpty _ z⟩
  | inr h =>
  let _ := TopologicalSpace.metrizableSpaceMetric X
  have hM := isTopologicalManifold_of_forall_exists_euclidean_chart hX
  obtain ⟨ρ, hρ, c, hc, hac⟩ := exists_pairCocycle hM (isCocycle_of_isGroupCocycle ha)
  obtain ⟨r₀, hr₀, htwist⟩ := exists_radius_l2Signature_chainForm X hρ
  obtain ⟨δ, hδ, hdual⟩ := Duality.exists_controlledDuality hX hz hr₀
  set ε := min (min δ r₀) (ρ / 12)
  have hε : 0 < ε := lt_min (lt_min hδ hr₀) (by positivity)
  have hερ : 12 * ε ≤ ρ := by linarith [min_le_right (min δ r₀) (ρ / 12)]
  have hεr : ε ≤ r₀ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨N⟩ := exists_nerve hM hε
  obtain ⟨ψ, hψ⟩ := hdual ε N hε ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨H, hH, e⟩ := hψ.homotopy
  have key := htwist _ (idxPos N 4) (coboundary N 4) (symmetrise (cupMatrix N z)) ψ H
    ((Duality.isLocal_coboundary N 4).mono hεr) hψ.isLocal_form hψ.isLocal_inverse hH hψ.pair
    (by rw [conjTranspose_eq_transpose_of_trivial]; exact e) Γ hF c hc
  refine ⟨_, hasPairingSignature_cocyclePairing_chainForm N hε hερ hc hac ha hF hz.1, ?_⟩
  rw [key]
  exact hasPairingSignature_cocyclePairing_chainForm N hε hερ
    (fun _ _ _ _ _ _ => one_mul _) (fun _ _ => rfl) (fun _ => one_mul _) hF hz.1

end FarTopology.Rho

end
