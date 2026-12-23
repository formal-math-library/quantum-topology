import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Basic
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast

/-!
# The peripheral path structure of a map to a middle space with natural classes

A space retracts to a middle one, which maps to a second space, both bijectively on path classes.
Classes from the retracted boundary points to the boundary points of the second space, natural
along boundary paths, turn this into a correspondence of the classes of paths between boundary
points.

## Main results

* `Canon.exists_boundaryPathIso_of_natural`
-/

noncomputable section

open Function
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (trans_assoc trans_symm symm_trans refl_trans trans_refl)

namespace Canon

variable {A A' L Q W : Type*} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace L]
  [TopologicalSpace Q] [TopologicalSpace W]

/-- Maps through a middle space that are bijective on path classes, with natural classes at the
boundary points, give a peripheral path structure. -/
theorem exists_boundaryPathIso_of_natural {i : C(A, L)} {i' : C(A', W)} {b : C(A, A')}
    {r : C(L, Q)} {j : C(Q, W)}
    (hr : ∀ x y, Bijective fun γ : Quotient (i x) (i y) => γ.map r)
    (hj : ∀ x y, Bijective fun γ : Quotient (r (i x)) (r (i y)) => γ.map j)
    (κ : ∀ x, Quotient (j (r (i x))) (i' (b x)))
    (hκ : ∀ x y (α : Quotient x y),
      (((α.map i).map r).map j).trans (κ y) = (κ x).trans ((α.map b).map i')) :
    Nonempty (BoundaryPathIso i i' b) := by
  let F : ∀ x y, Quotient (i x) (i y) → Quotient (i' (b x)) (i' (b y)) := fun x y γ =>
    (κ x).symm.trans (((γ.map r).map j).trans (κ y))
  have hF : ∀ x y, Bijective (F x y) := fun x y => by
    let c : Quotient (j (r (i x))) (j (r (i y))) ≃ Quotient (i' (b x)) (i' (b y)) :=
      { toFun := fun δ => (κ x).symm.trans (δ.trans (κ y))
        invFun := fun δ => (κ x).trans (δ.trans (κ y).symm)
        left_inv := fun δ => by
          simp only [trans_assoc, trans_symm, trans_refl]
          rw [← trans_assoc, trans_symm, refl_trans]
        right_inv := fun δ => by
          simp only [trans_assoc, symm_trans, trans_refl]
          rw [← trans_assoc, symm_trans, refl_trans] }
    exact c.bijective.comp ((hj x y).comp (hr x y))
  refine ⟨⟨fun x y => Equiv.ofBijective _ (hF x y), fun x y z γ δ => ?_, fun x y α => ?_⟩⟩
  · show F x z _ = (F x y γ).trans (F y z δ)
    simp only [F, quotient_map_trans, trans_assoc]
    congr 2
    rw [← trans_assoc (κ y) (κ y).symm, trans_symm, refl_trans]
  · show F x y _ = _
    simp only [F]
    rw [hκ, ← trans_assoc, symm_trans, refl_trans]

end Canon

end
