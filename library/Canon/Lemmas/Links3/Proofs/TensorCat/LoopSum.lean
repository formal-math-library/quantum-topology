/-
The weighted sum of the loops around a strand, through the open Hopf link.
-/
import Canon.Lemmas.ModifiedTrace.Ribbon
import Canon.Other.Proofs.Lemmas.Category.Sliding
import Canon.Published3.TensorCat.OpenHopfLink

/-!
# Loops around a strand

`Canon.loopSum s D w V` is a sum of endomorphisms of `V`: a strand coloured `V` with a loop coloured
`s i`, closed on the left, for each member `s i` of a family, with the weight `w i`. In a ribbon
category each of them is the official open Hopf link `Published3.openHopfLink`.

* `Published3.Links.LoopSum.loopLeft_eq`: one loop, for any dual of its colour.
* `Published3.Links.LoopSum.loopSum_eq`: the sum, for any duals.
* `Published3.Links.LoopSum.loopSum_rightDual_eq`: the sum in a ribbon category with its duals.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.LoopSum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- **A loop closed on the left is the open Hopf link.** The colour `S` may have any dual `D`, if
the coevaluation of `D` is the one that belongs to `θ`. -/
theorem loopLeft_eq (θ : 𝟭 C ≅ 𝟭 C) (S D V : C) [ExactPairing S D] [ExactPairing D S]
    (h : η_ D S = η_ S D ≫ (β_ S D).hom ≫ D ◁ θ.hom.app S) :
    Canon.loopLeft S D ((β_ S V).hom ≫ (β_ V S).hom) = openHopfLink θ S V := by
  have h1 : (β_ V S).hom ≫ ((β_ S V).hom ≫ (β_ V S).hom) ≫ (β_ V S).inv =
      (β_ V S).hom ≫ (β_ S V).hom := by simp
  rw [Canon.loopLeft, h]
  refine (Pivotal.leftClosure_eq_rightPartialTrace_braiding S D (θ.app S) _).trans ?_
  rw [h1]
  let _ := Pivotal.twistedSwap S D (θ.app S)
  let _ := TensorCat.twistedPairing θ S
  exact Pivotal.rightPartialTrace_eq_of_matesAgree S D Sᘁ
    (Pivotal.matesAgree_twistedSwap S D S Sᘁ (θ.app S) (θ.app S) (𝟙 S) (by simp)) _

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] {ι : Type w} [Fintype ι]

/-- **The weighted sum of loops** around `V` is the weighted sum of the open Hopf links. The colours
may have any duals, if their coevaluations are those that belong to `θ`. -/
theorem loopSum_eq (θ : 𝟭 C ≅ 𝟭 C) (s D : ι → C) [∀ i, ExactPairing (s i) (D i)]
    [∀ i, ExactPairing (D i) (s i)]
    (h : ∀ i, η_ (D i) (s i) = η_ (s i) (D i) ≫ (β_ (s i) (D i)).hom ≫ D i ◁ θ.hom.app (s i))
    (w : ι → k) (V : C) :
    Canon.loopSum s D w V = ∑ i, w i • openHopfLink θ (s i) V :=
  Finset.sum_congr rfl fun i _ => congrArg (w i • ·) (loopLeft_eq θ (s i) (D i) V (h i))

/-- **The weighted sum of loops in a ribbon category** is the weighted sum of the open Hopf links,
when the loops are closed with the duals of the category. -/
theorem loopSum_rightDual_eq {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (s : ι → C) (w : ι → k)
    (V : C) :
    letI := fun i => TensorCat.twistedPairing θ (s i)
    Canon.loopSum s (fun i => ((s i)ᘁ : C)) w V = ∑ i, w i • openHopfLink θ (s i) V :=
  letI := fun i => TensorCat.twistedPairing θ (s i)
  loopSum_eq θ s (fun i => ((s i)ᘁ : C))
    (fun i => (ModifiedTrace.coevaluation_comp_braiding_comp_twist hθ (s i)).symm) w V

end Published3.Links.LoopSum
