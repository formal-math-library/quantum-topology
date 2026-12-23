import Canon.Bridge.Proofs.CGP.State.Reflect.Surface
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.Lemmas.Checks.CGPState.DecoratedSurfaces
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Relabel

/-!
# The opposite of a decorated surface and the reflection of its image

A decorated surface becomes one of the other part of the library, which numbers its marked points.  The image of
the opposite surface is the reflection of the image, with the marked points numbered differently:
the sign and the vector of a marked point change together, and so the vector of the image stays.

## Main definitions

* `Links5.oppositeRelabelling`: the identity, as a relabelling from the image of the opposite
  surface to the reflection of the image.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Checks.CGPState Set

noncomputable section

namespace Links5

variable {r : ℕ} (S : CGP.DecoratedSurface r)

/-- The marked points of a surface correspond to those of the opposite surface. -/
def oppositeMarks : S.marks ≃ (opposite S).marks :=
  Equiv.ofBijective (fun p => ⟨oppositePoint p.1, p.1, p.2, rfl⟩)
    ⟨fun p q h => Subtype.ext (S.injOn_pt p.2 q.2
      (congrArg (fun z : (opposite S).marks => z.1.pt) h)),
    fun ⟨_, p, hp, h⟩ => ⟨⟨p, hp⟩, Subtype.ext h⟩⟩

/-- The numbers of the marked points of the opposite surface against those of the surface. -/
def oppositeNumbers : Fin (Nat.card (opposite S).marks) ≃ Fin (Nat.card S.marks) :=
  (opposite S).markEquiv.trans ((oppositeMarks S).symm.trans S.markEquiv.symm)

/-- The marked points of the opposite surface are the opposite marked points. -/
theorem mark_opposite (i : Fin (Nat.card (opposite S).marks)) :
    (opposite S).mark i = oppositePoint (S.mark (oppositeNumbers S i)) := by
  have h : S.markEquiv (oppositeNumbers S i) =
      (oppositeMarks S).symm ((opposite S).markEquiv i) :=
    S.markEquiv.apply_symm_apply _
  exact (congrArg Subtype.val ((Equiv.eq_symm_apply _).1 h)).symm

variable [r.AtLeastTwo]

/-- The numbered points of the image of the opposite surface are those of the image. -/
theorem point_toOther_opposite (i : Fin (Nat.card (opposite S).marks)) :
    (opposite S).toOther.point i = S.toOther.point (oppositeNumbers S i) := by
  have key : ∀ q : CGP.MarkedPoint r S.surface.reverse,
      q = oppositePoint (S.mark (oppositeNumbers S i)) →
      (⟨q.pt, if q.positive then q.vec else -q.vec⟩ : TangentBundle (𝓡 2) S.surface.carrier) =
        S.toOther.point (oppositeNumbers S i) := by
    rintro _ rfl
    show (⟨_, if !(S.mark _).positive then -(S.mark _).vec else - -(S.mark _).vec⟩ :
      TangentBundle (𝓡 2) S.surface.carrier) =
        ⟨_, if (S.mark _).positive then (S.mark _).vec else -(S.mark _).vec⟩
    cases (S.mark (oppositeNumbers S i)).positive
    · rfl
    · exact congrArg (Bundle.TotalSpace.mk _)
        (neg_neg ((S.mark (oppositeNumbers S i)).vec : EuclideanSpace ℝ (Fin 2)))
  exact key _ (mark_opposite S i)

/-- **The image of the opposite surface is the reflection of the image**, with the marked points
numbered differently. -/
def oppositeRelabelling :
    Canon.DecoratedSurface.Relabelling (opposite S).toOther S.toOther.reflect where
  toDiffeomorph := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞
  preserves := Canon.isOrientationPreserving_id _
  pointEquiv := oppositeNumbers S
  range_basePoint := image_id _
  point_eq i := by
    refine (point_toOther_opposite S i).symm.trans (Bundle.TotalSpace.ext rfl ?_)
    exact heq_of_eq (DFunLike.congr_fun (mfderiv_id (I := 𝓡 2)
      (x := ((opposite S).toOther.point i).proj)) ((opposite S).toOther.point i).2).symm
  sign_eq i := congrArg (fun q : CGP.MarkedPoint r S.surface.reverse => !q.positive)
    (mark_opposite S i).symm
  colour_eq i := congrArg (fun q : CGP.MarkedPoint r S.surface.reverse =>
    CGP.Bridge.toOtherObj q.colour) (mark_opposite S i).symm
  omega_eq g h hg := by
    refine (map_neg _ _).trans (congrArg Neg.neg ?_)
    refine (Canon.RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_
    refine (congrArg _ (relativeCohomology.equivOther_map _ _ _)).trans ?_
    refine (Canon.RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_
    exact Canon.RelativeCohomologyOne.map_congr
      (ContinuousMap.ext fun y => Subtype.ext (hg y)) _ _ _
  lagrangian_eq := by
    refine Submodule.ext fun u => Iff.of_eq
      (congrArg (fun v => v ∈ S.toOther.lagrangian) ?_)
    exact AddMonoidHom.ext fun a => (congrArg u (Canon.singularHomologyMap_id a)).symm

end Links5

end
