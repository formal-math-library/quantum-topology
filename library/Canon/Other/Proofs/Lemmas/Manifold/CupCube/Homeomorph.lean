import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ModTwoCocycle
import Canon.Other.Proofs.Manifold.CupCube

/-!
# Homeomorphisms preserve nonzero cubes

Singular cochains modulo two pull back along homeomorphisms with their coboundaries and
Alexander–Whitney products, so having a class of degree one with nonzero cube is a topological
invariant.
-/

noncomputable section

namespace Canon

open LinkHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The triple product of a pulled back cochain is the pull back of the triple product. -/
theorem cupCube_comp (f : C(X, Y)) (a : SingularSimplex Y 1 → ZMod 2) (σ : SingularSimplex X 3) :
    cupProductModTwo 0 (cupProductModTwo 0 (fun τ => a (f.comp τ)) (fun τ => a (f.comp τ)) 2)
        (fun τ => a (f.comp τ)) 3 σ =
      cupProductModTwo 0 (cupProductModTwo 0 a a 2) a 3 (f.comp σ) := by
  rw [cupProductModTwo_two_one, cupProductModTwo_two_one, cupProductModTwo_one_one,
    cupProductModTwo_one_one]
  rfl

/-- A space homeomorphic to one with a nonzero cube has one. -/
theorem HasNonzeroCupCube.of_homeomorph (e : X ≃ₜ Y) (h : HasNonzeroCupCube X) :
    HasNonzeroCupCube Y := by
  obtain ⟨a, ha, hne⟩ := h
  let p : C(X, Y) := ⟨e, e.continuous⟩
  let q : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  refine ⟨fun τ => a (q.comp τ), funext fun σ => ?_, fun b hb => hne (fun τ => b (p.comp τ)) ?_⟩
  · have h0 := congrFun ha (q.comp σ)
    rw [modTwoCoboundary_apply] at h0 ⊢
    exact h0
  funext σ
  have h1 := congrFun hb (p.comp σ)
  rw [modTwoCoboundary_apply, cupCube_comp q] at h1
  rw [modTwoCoboundary_apply]
  refine (h1.trans (congrArg _ ?_))
  exact ContinuousMap.ext fun t => e.symm_apply_apply (σ t)

/-- Having a nonzero cube is invariant under homeomorphisms. -/
theorem hasNonzeroCupCube_congr (e : X ≃ₜ Y) : HasNonzeroCupCube X ↔ HasNonzeroCupCube Y :=
  ⟨.of_homeomorph e, .of_homeomorph e.symm⟩

end Canon

end
