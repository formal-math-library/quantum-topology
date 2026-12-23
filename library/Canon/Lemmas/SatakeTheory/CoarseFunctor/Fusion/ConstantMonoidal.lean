import Canon.Lemmas.CategoryTheory.FourierMukai.Convolution
import Canon.Lemmas.LanglandsSpectral.HK.Family.OutputFibration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ConstantFamily
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SplitPositions

/-!
# Tuples of sections over one space form a symmetric monoidal infinity-category

The sections over a tuple are families of sections at its positions, as the space is the same for
all operations.

See more: Lurie, *Higher algebra*, Definition 2.0.0.7.

## Main results

* `SatakeTheory.CoarseFunctor.isSymmetricMonoidal_constantFamily`
-/

universe w

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {B E Z : SSet.{w}} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- A space that is the same for all operations lifts backwards along all of them. -/
theorem liftsBackwardsAlong_constantOperations
    (P : Arrow (Operation (𝟭 FinPtd.{w})) → Prop) :
    LanglandsTheory.LiftsBackwardsAlong (constantOperations Z) (snd _ _ ≫ b) P := by
  intro C θ _ A w hw hA
  refine ⟨lift (nerveArrowCylinder θ) (fst _ _ ≫ w ≫ snd _ _), ?_, ?_, lift_fst _ _, ?_⟩
  · rw [comp_lift, ι₁_nerveArrowCylinder, ← hw, ι₁_fst_assoc]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  · rw [comp_lift, hA, whiskerRight_fst_assoc]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  · rw [lift_snd_assoc, Category.assoc, Category.assoc]

/-- It is a left fibration over the operations and the base if it is one over the base. -/
theorem leftFibrations_constantOperations (hb : leftFibrations b) :
    leftFibrations (lift (constantOperations Z) (snd _ _ ≫ b)) := by
  rw [show lift (constantOperations Z) (snd _ _ ≫ b) = _ ◁ b from
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)]
  exact MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (FourierMukai.isPullback_snd_whiskerLeft _ b) hb

/-- **Tuples of sections over one space form a symmetric monoidal infinity-category.** -/
theorem isSymmetricMonoidal_constantFamily [Quasicategory B] (hb : leftFibrations b)
    (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p) :
    IsSymmetricMonoidal (constantFamily.proj b p) := by
  have hW := leftFibrations_constantOperations hb
  have hq := isCoCartesianFibration_proj_of_liftsAlongOutputs hW
    (fun _ θ _ => liftsBackwardsAlong_constantOperations (fun _ => True) θ fun _ => trivial) hp
      hpart
  refine ⟨hq, fun n => splitsFibre_family (f := FinPtd.rho n) Function.bijective_id
    (fun i => ⟨rfl, @fun (a : Fin n) (s : Fin 1) => ?_⟩) hW
      (fun _ => liftsBackwardsAlong_constantOperations _) hp hpart hq⟩
  obtain rfl := Subsingleton.elim 0 s
  change (if a = i then some (0 : Fin 1) else none) = some 0 ↔ a = i
  simp

end SatakeTheory.CoarseFunctor

end
