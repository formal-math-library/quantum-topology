import Canon.Lemmas.LanglandsTheory.Family.LiftsAlongParts
import Canon.Lemmas.LanglandsTheory.Tori.ScalarFamily
import Canon.Lemmas.LanglandsSpectral.HK.Family.OutputFibration

/-!
# Scalars are a coCartesian fibration

The spaces over the operations of scalars are products with the algebras, so they lift backwards
along every arrow of operations.

## Main results

* `SatakeTheory.isCoCartesianFibration_scalarFamily`
-/

universe u

open CategoryTheory Simplicial Limits MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SSet

noncomputable section

namespace SatakeTheory

variable (k : Type u) [Field k]

/-- The operations of scalars with a dg algebra. -/
abbrev dgScalarsToOperation :
    pullback (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k)) (toAnimated k) ⟶
      nerve (Operation (𝟭 FinPtd.{u + 1})) :=
  pullback.fst _ _ ≫ fst _ _

/-- The operations of scalars lift backwards along all arrows. -/
theorem liftsBackwardsAlong_scalars (P : Arrow (Operation (𝟭 FinPtd.{u + 1})) → Prop) :
    LiftsBackwardsAlong (dgScalarsToOperation k)
      (pullback.snd (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
        (toAnimated k)) P := by
  intro C θ _ A w hw hA
  have hc : lift (nerveArrowCylinder θ) (fst _ _ ≫ w ≫ pullback.fst _ _ ≫ snd _ _) ≫ snd _ _ =
      (fst C Δ[1] ≫ w ≫ pullback.snd _ _) ≫ toAnimated k := by
    rw [lift_snd, pullback.condition, Category.assoc, Category.assoc]
  refine ⟨pullback.lift _ _ hc, pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_, ?_,
    pullback.lift_snd _ _ _⟩
  · rw [Category.assoc, pullback.lift_fst, comp_lift, ι₁_nerveArrowCylinder, ← hw, ι₁_fst_assoc]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc]
  · rw [Category.assoc, pullback.lift_fst, comp_lift, hA, whiskerRight_fst_assoc]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  · rw [Category.assoc, pullback.lift_snd, whiskerRight_fst_assoc, Category.assoc, Category.assoc]
  · rw [pullback.lift_fst_assoc, lift_fst]

/-- The operations of scalars lift with their outputs. -/
theorem liftsAlongOutputs_scalars : LiftsAlongOutputs (dgScalarsToOperation k)
    (pullback.snd (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
      (toAnimated k)) :=
  fun _ θ _ => liftsBackwardsAlong_scalars k (fun _ => True) θ fun _ => trivial

/-- **Scalars are a coCartesian fibration.** -/
theorem isCoCartesianFibration_scalarFamily [CharZero k] :
    IsCoCartesianFibration (scalarFamily.proj k) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact isCoCartesianFibration_proj_of_liftsAlongOutputs leftFibrations_scalarPairs
    (liftsAlongOutputs_scalars k) hm.1 (hasPartitionExtensions_of_isCoCartesianFamily hm)

end SatakeTheory

end
