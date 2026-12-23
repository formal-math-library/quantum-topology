/-
Unit maps of the graded theory of decorated surfaces.
-/
import Canon.Bridge.Proofs.CGP.State.Assembly
import Canon.Bridge.Proofs.CGP.State.Pants.ImagePants
import Canon.Bridge.Proofs.CGP.State.Pants.Scalars
import Canon.Bridge.Proofs.CGP.State.Translation
import Canon.Bridge.Proofs.CGP.State.UnitBallTranslation
import Canon.Lemmas.CGP.IdentityGradedMap

/-!
# The two notions of the unit map agree

The graded vector space of the empty surface has a unit, the class of the ball with one unknotted
arc. `CGP.IsUnitMap` says that a morphism of graded vector spaces is the map to this unit, and
`Canon.IsUnitMap` says so for a linear map to the sum of the state spaces. The graded spaces of the
two presentations of decorated surfaces are isomorphic, with the degrees reversed, and the
isomorphism takes the one unit map to a nonzero multiple of the other.

## Main definitions

* `SharedLemmasB.gradedStateSpaceEquiv`: the isomorphism of the graded spaces of a surface.

## Main results

* `SharedLemmasB.exists_isUnitMap_iff`: a morphism is the unit map exactly when the isomorphism takes
  it to a fixed nonzero multiple of the other unit map.
-/

noncomputable section

open scoped Manifold ContDiff DirectSum
open CategoryTheory MonoidalCategory GradedObject.Monoidal CGP

namespace SharedLemmasB

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] (h4 : ¬ 4 ∣ r) {P : Canon.StatePairing r}
  (hP : Canon.IsStatePairing P)

/-- The graded vector space of a decorated surface is isomorphic to the graded state space of the
same surface in the parallel presentation. -/
def gradedStateSpaceEquiv (S : DecoratedSurface r) :
    (⨁ m : ℤ, StateSpace r (S.sum (sphere r (-m)))) ≃ₗ[ℂ] Canon.gradedStateSpace P S.toOther :=
  (isMonoidalTranslation_toOther h4).totalEquiv hP h4
    (fun k B => exists_linearEquiv_sphereAdaptor h4 hP k B) S

/-- **The two notions of the unit map agree.** Let `u` be the unit map of the parallel presentation
and `Φ` the map that reads its empty surface as that of this one. There is a nonzero number `β` such
that a morphism `e` of graded vector spaces is the unit map exactly when the isomorphism takes `e 1`
to `β` times `Φ (u 1)`. -/
theorem exists_isUnitMap_iff
    {u : ℂ →ₗ[ℂ] Canon.gradedStateSpace P (Canon.DecoratedSurface.empty r)}
    (hu : Canon.IsUnitMap P u) {Φ}
    (hΦ : Canon.IsGradedStateSpaceMap P ((Canon.DecoratedSurface.empty r).identityCylinder.relabel
      (DecoratedSurface.empty r).toOtherEmpty.symm) Φ) :
    ∃ β : ℂ, β ≠ 0 ∧ ∀ e : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ⟶
        GradedStateSpace (DecoratedSurface.empty r),
      CGP.IsUnitMap e ↔ gradedStateSpaceEquiv h4 hP (DecoratedSurface.empty r)
        (DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r ((DecoratedSurface.empty r).sum
          (sphere r (-m)))) 0 ((tensorUnit₀.inv ≫ e 0).hom (1 : ULift.{1} ℂ))) = β • Φ (u 1) := by
  have hF : IsMonoidalTranslation (toOtherTranslation r) := isMonoidalTranslation_toOther h4
  obtain ⟨c, β, -, -, -, -, hβ, -, hball⟩ := Translation.exists_scalars_of_images h4 hP
    isDiffeomorphic_toOther_sphereImage isDiffeomorphic_state_toOther_sphereImage
  have key : ∀ (I : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
      (B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0))
      (X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        ((DecoratedSurface.empty r).sum (sphere r 0))),
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞) →
        B.IsUnitBall → I.IsDisjointUnion B X →
          gradedStateSpaceEquiv h4 hP (DecoratedSurface.empty r)
            (DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r ((DecoratedSurface.empty r).sum
              (sphere r (-m)))) 0 (StateSpace.of X)) = β • Φ (u 1) := by
    intro I B X hI hB hX
    obtain ⟨B', hB'⟩ := Canon.DecoratedCobordism.exists_isUnitBall r
    obtain ⟨C, hC⟩ := Canon.DecoratedCobordism.exists_isComposite
      (Translation.state (toOtherTranslation r) B) (sphereAdaptor r 0)
    exact hF.totalEquiv_unit hP h4 _ hu hI hX hC hB' (hball B hB C hC B' hB') hΦ
  refine ⟨β, right_ne_zero_of_mul_eq_one hβ, fun e => ⟨fun he => ?_, fun he => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨B, hB⟩ := he.1
    obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (DecoratedSurface.empty r)
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isDisjointUnion I B
    rw [he.2 I B X hI hB hX]
    exact key I B X hI hB hX
  · obtain ⟨B₁⟩ := UnitBall.nonempty_model
    exact ⟨B₁.cobordism r 0, B₁.ι, B₁.isSpaceModel,
      ⟨1 / 8, by norm_num, fun v hv x ↦ (B₁.ι_outCollar v hv x).trans (by
        rw [spherePoint, zero_add])⟩, B₁.image_figure_graph, rfl⟩
  · intro I B X hI hB hX
    exact DirectSum.of_injective
      (β := fun i : ℤ ↦ StateSpace r ((DecoratedSurface.empty r).sum (sphere r (-i)))) 0
      ((gradedStateSpaceEquiv h4 hP _).injective (he.trans (key I B X hI hB hX).symm))

end SharedLemmasB

end
