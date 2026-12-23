import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Basic
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The peripheral path structure of an isomorphism of fundamental groups

An isomorphism of fundamental groups that carries the boundary paths, read along classes of paths
from the base points, as a map of the boundaries does gives the correspondence of path classes
between boundary points; with a connected boundary and base points in it, carrying the boundary
loops is enough.

## Main results

* `Canon.exists_boundaryPathIso_of_paths`: paths to the boundary points given.
* `Canon.exists_boundaryPathIso`, `Canon.nonempty_boundaryPathIso`
-/

noncomputable section

open Path.Homotopic (Quotient)

namespace Canon

variable {A M A' M' : Type*} [TopologicalSpace A] [TopologicalSpace M] [TopologicalSpace A']
  [TopologicalSpace M']

/-- An isomorphism of fundamental groups gives a peripheral path structure when, read along
chosen classes of paths from the base points to the boundary points, it carries each boundary path
to its image. -/
theorem exists_boundaryPathIso_of_paths {i : C(A, M)} {i' : C(A', M')} {b : C(A, A')} {x₀ : M}
    {x₀' : M'} (φ : FundamentalGroup M x₀ ≃* FundamentalGroup M' x₀')
    (u : ∀ x, Quotient x₀ (i x)) (v : ∀ x, Quotient x₀' (i' (b x)))
    (h : ∀ x y (α : Quotient x y), φ ((u x).trans ((α.map i).trans (u y).symm)) =
      (v x).trans (((α.map b).map i').trans (v y).symm)) :
    ∃ Θ : BoundaryPathIso i i' b, ∀ x y γ, Θ.toEquiv x y γ = (v x).symm.trans
      (Path.Homotopic.Quotient.trans (φ ((u x).trans (γ.trans (u y).symm))) (v y)) := by
  have hmul : ∀ p q : Quotient x₀ x₀,
      φ (p.trans q) = Path.Homotopic.Quotient.trans (φ p) (φ q) := fun p q =>
    map_mul φ (FundamentalGroup.fromPath q) (FundamentalGroup.fromPath p)
  let F : ∀ x y, Quotient (i x) (i y) ≃ Quotient (i' (b x)) (i' (b y)) := fun x y =>
    { toFun := fun γ => (v x).symm.trans
        (Path.Homotopic.Quotient.trans (φ ((u x).trans (γ.trans (u y).symm))) (v y))
      invFun := fun δ => (u x).symm.trans
        (Path.Homotopic.Quotient.trans (φ.symm ((v x).trans (δ.trans (v y).symm))) (u y))
      left_inv := fun γ => by
        simp only [Path.Homotopic.Quotient.trans_assoc]
        simp [← Path.Homotopic.Quotient.trans_assoc]
        simp [Path.Homotopic.Quotient.trans_assoc]
      right_inv := fun δ => by
        simp only [Path.Homotopic.Quotient.trans_assoc]
        simp [← Path.Homotopic.Quotient.trans_assoc]
        simp [Path.Homotopic.Quotient.trans_assoc] }
  refine ⟨⟨F, fun x y z γ δ => ?_, fun x y α => ?_⟩, fun x y γ => rfl⟩
  · have hsplit : (u x).trans ((γ.trans δ).trans (u z).symm) =
        ((u x).trans (γ.trans (u y).symm)).trans ((u y).trans (δ.trans (u z).symm)) := by
      simp [← Path.Homotopic.Quotient.trans_assoc]
      simp [Path.Homotopic.Quotient.trans_assoc]
    show (v x).symm.trans (Path.Homotopic.Quotient.trans _ (v z)) = _
    rw [hsplit, hmul]
    simp only [F, Equiv.coe_fn_mk, Path.Homotopic.Quotient.trans_assoc]
    simp [← Path.Homotopic.Quotient.trans_assoc]
  · show (v x).symm.trans (Path.Homotopic.Quotient.trans (φ _) (v y)) = _
    rw [h]
    show (v x).symm.trans (((v x).trans (((α.map b).map i').trans (v y).symm)).trans (v y)) = _
    simp [← Path.Homotopic.Quotient.trans_assoc]
    simp [Path.Homotopic.Quotient.trans_assoc]

/-- An isomorphism of fundamental groups based at boundary points, which carries each loop in the
connected boundary to its image, gives a peripheral path structure with the isomorphism at the
base point. -/
theorem exists_boundaryPathIso [PathConnectedSpace A] {i : C(A, M)} {i' : C(A', M')}
    {b : C(A, A')} (a : A)
    (φ : FundamentalGroup M (i a) ≃* FundamentalGroup M' (i' (b a)))
    (hφ : ∀ α : FundamentalGroup A a,
      φ (FundamentalGroup.map i a α) = FundamentalGroup.map i' (b a) (FundamentalGroup.map b a α)) :
    ∃ Θ : BoundaryPathIso i i' b, ∀ γ, Θ.toEquiv a a γ = φ γ := by
  let β : ∀ x, Quotient a x := fun x => .mk (PathConnectedSpace.somePath a x)
  let u : ∀ x, Quotient (i a) (i x) := fun x => (β x).map i
  let v : ∀ x, Quotient (i' (b a)) (i' (b x)) := fun x => ((β x).map b).map i'
  have hmul : ∀ p q : Quotient (i a) (i a),
      φ (p.trans q) = Path.Homotopic.Quotient.trans (φ p) (φ q) := fun p q =>
    map_mul φ (FundamentalGroup.fromPath q) (FundamentalGroup.fromPath p)
  obtain ⟨Θ, hΘ⟩ := exists_boundaryPathIso_of_paths φ u v fun x y α => by
    have h := hφ ((β x).trans (α.trans (β y).symm))
    simp only [FundamentalGroup.map_apply, quotient_map_trans, quotient_map_symm] at h
    exact h
  refine ⟨Θ, fun γ => (hΘ a a γ).trans ?_⟩
  show (v a).symm.trans (Path.Homotopic.Quotient.trans (φ ((u a).trans (γ.trans (u a).symm)))
    (v a)) = _
  have hu : φ (u a) = v a := hφ (β a)
  have hu' : φ (u a).symm = (v a).symm :=
    (map_inv φ (FundamentalGroup.fromPath (u a))).trans (congrArg (fun q => q.symm) hu)
  rw [hmul, hmul, hu, hu']
  simp [← Path.Homotopic.Quotient.trans_assoc]
  simp [Path.Homotopic.Quotient.trans_assoc]

/-- An isomorphism of fundamental groups based at boundary points, which carries each loop in the
connected boundary to its image, gives a peripheral path structure. -/
theorem nonempty_boundaryPathIso [PathConnectedSpace A] {i : C(A, M)} {i' : C(A', M')}
    {b : C(A, A')} (a : A)
    (φ : FundamentalGroup M (i a) ≃* FundamentalGroup M' (i' (b a)))
    (hφ : ∀ α : FundamentalGroup A a,
      φ (FundamentalGroup.map i a α) = FundamentalGroup.map i' (b a) (FundamentalGroup.map b a α)) :
    Nonempty (BoundaryPathIso i i' b) :=
  (exists_boundaryPathIso a φ hφ).nonempty

end Canon
