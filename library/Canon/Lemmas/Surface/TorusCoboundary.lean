import Canon.Lemmas.Surface.TorusTwistMember
import Canon.Surface.ToHomeoMod
import Canon.Surface.SymplecticBasis
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# The coboundary of a circle on the flat torus

* `Surface.FlatTorusExample.smoothQuarterTurnMember`: the quarter turn among the orientation
  preserving diffeomorphisms of the flat torus.
* `Surface.FlatTorusExample.circleCoboundary`: the crossed homomorphism `φ ↦ φ_* a - a` of the
  first circle `a`, and its values at the quarter turn and at its inverse.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Surface.FlatTorusExample

open Manifold Manifold.FlatTorus

/-- The quarter turn of the flat torus as an orientation-preserving diffeomorphism. -/
def smoothQuarterTurnMember :
    diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) :=
  ⟨(FlatTorus.matrixDiffeo quarterMatrix).toHomeomorph,
    ⟨⟨(FlatTorus.matrixDiffeo quarterMatrix).contMDiff,
      (FlatTorus.matrixDiffeo quarterMatrix).symm.contMDiff,
      FlatTorus.preserves_matrixDiffeo quarterMatrix⟩, quarterTurn.2.2.1⟩, Set.image_empty _⟩

/-- The action of smooth mapping classes of the flat torus on the first homology. -/
abbrev smoothHomologyAction :=
  (HomeoMod.homologyAction (FlatTorus.orientation 2)).comp
    (Mod.toHomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)))

/-- The crossed homomorphism `φ ↦ φ_* a - a` of the first circle `a`. -/
def circleCoboundary : groupCohomology.cocycles₁ (Rep.of smoothHomologyAction) :=
  ⟨fun φ => smoothHomologyAction φ (circleBasis (.inl 0)) - circleBasis (.inl 0),
    (groupCohomology.mem_cocycles₁_iff _).2 fun φ ψ => by
      change _ = smoothHomologyAction φ (smoothHomologyAction ψ _ - _) + _
      rw [map_mul, map_sub, Module.End.mul_apply]
      abel⟩

/-- The quarter turn takes the first circle to the second, and its inverse to minus the second. -/
theorem smoothHomologyAction_quarterTurn :
    smoothHomologyAction (QuotientGroup.mk smoothQuarterTurnMember) (circleBasis (.inl 0)) =
        circleBasis (.inr 0) ∧
      smoothHomologyAction (QuotientGroup.mk smoothQuarterTurnMember)⁻¹ (circleBasis (.inl 0)) =
        -circleBasis (.inr 0) := by
  set A := smoothHomologyAction (QuotientGroup.mk smoothQuarterTurnMember)
  have hA : LinearMap.toMatrix circleBasis circleBasis A = sumMatrix quarterMatrix.1 :=
    toMatrix_circleBasis_matrixContinuousMap _
  have h1 : A (circleBasis (.inl 0)) = circleBasis (.inr 0) := by
    apply circleBasis.repr.injective
    ext i
    rw [← LinearMap.toMatrix_apply circleBasis circleBasis, hA]
    rcases i with i | i <;> simp [sumMatrix, quarterMatrix, Fin.eq_zero i]
  have h2 : A (circleBasis (.inr 0)) = -circleBasis (.inl 0) := by
    apply circleBasis.repr.injective
    ext i
    rw [← LinearMap.toMatrix_apply circleBasis circleBasis, hA]
    rcases i with i | i <;> simp [sumMatrix, quarterMatrix, Fin.eq_zero i]
  refine ⟨h1, ?_⟩
  have h := congrArg (fun f : Module.End ℤ _ => f (-circleBasis (.inr 0)))
    (map_mul smoothHomologyAction (QuotientGroup.mk smoothQuarterTurnMember)⁻¹
      (QuotientGroup.mk smoothQuarterTurnMember))
  simp only [inv_mul_cancel, map_one, Module.End.one_apply, Module.End.mul_apply] at h
  rw [map_neg, h2, neg_neg] at h
  exact h.symm

/-- The values of the coboundary at the inverse of the quarter turn and at the quarter turn. -/
theorem circleCoboundary_quarterTurn :
    circleCoboundary (QuotientGroup.mk smoothQuarterTurnMember)⁻¹ =
        -circleBasis (.inr 0) - circleBasis (.inl 0) ∧
      circleCoboundary (QuotientGroup.mk smoothQuarterTurnMember) =
        circleBasis (.inr 0) - circleBasis (.inl 0) :=
  ⟨congrArg (· - circleBasis (.inl 0)) smoothHomologyAction_quarterTurn.2,
    congrArg (· - circleBasis (.inl 0)) smoothHomologyAction_quarterTurn.1⟩

end Surface.FlatTorusExample

end
