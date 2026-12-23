import Canon.Lemmas.RefinedNotions.StringNet.LoopQuotient
import Canon.Lemmas.RefinedNotions.StringNet.LoopTubeCut

/-!
# The loops along a boundary circle as drawn graphs

The string net of a leg with a loop that crosses it by the half-braiding is the class of a drawn
graph on the annulus. So it acts on the string nets of a surface by the gluing of this graph to a
boundary circle.

## Main results

* `RefinedNotions.StringNet.loopNet_lineLetter`: the drawn graph.
* `RefinedNotions.StringNet.actAt_loopNet_mk`: its action.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory TensorCat
open BordismPresentation.StringNet BordismPresentation.StringNets Published5.StringNet
open scoped Manifold

universe w s v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C]

/-- **The loop round a leg as a drawn graph**: for `s = true` the loop coloured `A` runs from right
to left, and the net has the colour `Aᘁ`. -/
theorem loopNet_lineLetter (Y : DrinfeldCenter C) (A : C) (s : Bool) :
    loopNet k Y (lineLetter (A, !s)) = SpaceWithLegs.mk k
      (loopTube ((DrinfeldCenter.forget C).obj Y) A s (letterCrossing (C := C) Y (A, s))) :=
  (LinearEquiv.symm_apply_eq _).2
    (cutAnnulus_loopTube k (isUnitCentral_of_isFusion k C) Y A s).symm

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]

open scoped Classical in
/-- The action of a drawn net at one boundary circle glues its graph to this circle. -/
theorem actAt_mk (c : Collars σ A) {W : A → CircleValue C} (a : A) (N : AnnulusGraph (W a) (W a))
    (Γ : GraphWithLegs σ c.interior (c.value W)) :
    actAt k c a (SpaceWithLegs.mk k N) (SpaceWithLegs.mk k Γ) = SpaceWithLegs.mk k
      (collarInsertion Γ (Function.update (fun b => identityGraph (W b)) a N)) :=
  (congrArg (fun F => c.insertSpace k F (SpaceWithLegs.mk k Γ)) (funext fun b =>
    (Function.apply_update (fun _ F => SpaceWithLegs.mk k F) (fun b => identityGraph (W b)) a N
      b).symm)).trans (c.insertSpace_mk k _ Γ)

open scoped Classical in
/-- **The loops along a boundary circle as drawn graphs.** -/
theorem actAt_loopNet_mk (c : Collars σ A) (Y : A → DrinfeldCenter C) (a : A) (B : C)
    (Γ : GraphWithLegs σ c.interior (c.value fun b => oneLeg (Y b))) :
    actAt k c (W := fun b => oneLeg (Y b)) a (loopNet k (Y a) (Bᘁ : C)) (SpaceWithLegs.mk k Γ) =
      SpaceWithLegs.mk k (collarInsertion Γ (Function.update (fun b => identityGraph (oneLeg (Y b)))
        a (loopTube ((DrinfeldCenter.forget C).obj (Y a)) B true
          (letterCrossing (C := C) (Y a) (B, true))))) :=
  (congrArg (fun N => actAt k c (W := fun b => oneLeg (Y b)) a N (SpaceWithLegs.mk k Γ))
    (loopNet_lineLetter k (Y a) B true)).trans (actAt_mk k c a _ Γ)

end RefinedNotions.StringNet
