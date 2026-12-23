/-
Oriented topological manifolds that are not connected, and the empty one.
-/
import Canon.Lemmas.FurtherNotions.LocalPreservation.Covering
import Canon.Lemmas.TopManifold.EuclideanOrientationPair

/-!
# Oriented manifolds that are not connected

Two copies of Euclidean space form an oriented manifold, and so does the empty space, in every
dimension: connectedness is no part of the notion.

## Main results

* `Supplements.exists_orientedManifold_two_sheets`: two copies of Euclidean space.
* `Supplements.exists_orientedManifold_isEmpty`: the empty manifold.
-/

open Set Topology TopManifold

namespace Supplements

/-- The source of a local homeomorphism to Euclidean space is an oriented manifold, if it is
second countable and Hausdorff. -/
theorem exists_orientedManifold_of_isLocalHomeomorph {n : ℕ} {X : Type} [TopologicalSpace X]
    [SecondCountableTopology X] [T2Space X] {p : X → EuclideanSpace ℝ (Fin n)}
    (hp : IsLocalHomeomorph p) :
    ∃ A : OrientedManifold.{0} n, Nonempty (A.carrier ≃ₜ X) := by
  obtain ⟨o', -⟩ := exists_opposite_euclidean_orientations n
  obtain ⟨o, -⟩ :=
    (FurtherNotions.LocalPreservation.existsUnique_orientation_of_isLocalHomeomorph hp o').exists
  exact ⟨⟨X, ⟨inferInstance, inferInstance, fun x =>
    let ⟨e, hx, _⟩ := hp x
    .inl ⟨e, hx⟩⟩, o⟩, ⟨Homeomorph.refl _⟩⟩

/-- **Two sheets.**  Two copies of Euclidean space form an oriented manifold, which is not
connected. -/
theorem exists_orientedManifold_two_sheets (n : ℕ) :
    ∃ A : OrientedManifold.{0} n, Nonempty (A.carrier ≃ₜ EuclideanSpace ℝ (Fin n) × Bool) ∧
      ¬ PreconnectedSpace A.carrier := by
  have hp : IsLocalHomeomorph (Prod.fst : EuclideanSpace ℝ (Fin n) × Bool → _) :=
    isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x =>
      have hU : IsOpen {y : EuclideanSpace ℝ (Fin n) × Bool | y.2 = x.2} :=
        (isOpen_discrete {x.2}).preimage continuous_snd
      ⟨_, hU.mem_nhds rfl, .of_continuous_injective_isOpenMap
        (continuous_fst.comp continuous_subtype_val)
        (fun y z h => Subtype.ext (Prod.ext h (y.2.trans z.2.symm))) (isOpenMap_fst.domRestrict hU)⟩
  obtain ⟨A, ⟨h⟩⟩ := exists_orientedManifold_of_isLocalHomeomorph hp
  refine ⟨A, ⟨h⟩, fun hA => ?_⟩
  have hc : Continuous fun a => (h a).2 := continuous_snd.comp h.continuous
  have := PreconnectedSpace.constant hA hc (x := h.symm (0, false)) (y := h.symm (0, true))
  simp at this

/-- **The empty manifold.**  In every dimension some oriented manifold is empty. -/
theorem exists_orientedManifold_isEmpty (n : ℕ) :
    ∃ A : OrientedManifold.{0} n, IsEmpty A.carrier := by
  obtain ⟨A, ⟨h⟩⟩ := exists_orientedManifold_of_isLocalHomeomorph (n := n) (X := Empty)
    (p := fun x => x.elim) fun x => x.elim
  exact ⟨A, h.toEquiv.isEmpty⟩

end Supplements
