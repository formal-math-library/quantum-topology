/-
The closed kink of an induced object of the Drinfeld centre.
-/
import Canon.Lemmas.Center.InductionCount
import Canon.Lemmas.Center.TwistTrace
import Canon.Lemmas.TensorCat.FPGauss.HalfBraidingLoop
import Canon.Lemmas.TensorCat.FPGauss.KinkTrace

/-!
# The closed kink of an induced object

Let `X` be a finite split semisimple family of nonzero objects of a rigid linear monoidal
category `C`, with two-sided duals `X' i`, and `V` an object with a two-sided dual `V'`. The
induction of `V` to the Drinfeld centre is `⨁ᵢ X' i ⊗ V ⊗ X i` with its half-braiding. No
pivotal structure is assumed.

* `CenterInduction.matesAgree_biproduct_ι`, `CenterInduction.matesAgree_biproduct_π`: for the
  two-sided dual `⨁ T'` of a direct sum `⨁ T` given by the sums of the pairings of the
  summands, the two mates of the inclusions and of the projections of the summands agree.
* `CenterInduction.forget_map_kinkTrace_id`: the closed kink of an object of the Drinfeld
  centre, read in `C`, is the loop of its half-braiding.
* `CenterInduction.forget_map_kinkTrace_id_inductionCenter`: the closed kink of the induction
  of `V`, for any right dual in the centre, is
  `∑ⱼ (dim Hom(𝟙, V') · dᴿ(X j)) • (left trace of the identity of X j)`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

open TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Biproduct

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] (T T' : ι → C) [∀ l, ExactPairing (T l) (T' l)]
  [∀ l, ExactPairing (T' l) (T l)] [HasBiproduct T] [HasBiproduct T'] (w : ι → k)
  [ExactPairing (⨁ T) (⨁ T')] [ExactPairing (⨁ T') (⨁ T)]
  (hε : ε_ (⨁ T) (⨁ T') = biprodEv T T' w) (hε' : ε_ (⨁ T') (⨁ T) = biprodEv T' T w)

include hε hε'

/-- For two-sided pairings of `⨁ T` with `⨁ T'` with the weighted evaluations, the two mates
of the inclusion of a summand agree. -/
theorem matesAgree_biproduct_ι (l : ι) (hw : w l ≠ 0) :
    MatesAgree (T l) (T' l) (⨁ T) (⨁ T') (biproduct.ι T l) := by
  have h := twist_biproduct_ι T T' w hε hε' l hw
  have h2 := leftMate_rightMate (⨁ T') (⨁ T) (T' l) (T l)
    (rightMate (T l) (T' l) (⨁ T) (⨁ T') (biproduct.ι T l))
  dsimp only [SquaredNorm.twist] at h
  rw [h] at h2
  exact h2.symm

/-- For two-sided pairings of `⨁ T` with `⨁ T'` with the weighted evaluations, the two mates
of the projection to a summand agree. -/
theorem matesAgree_biproduct_π (l : ι) (hw : w l ≠ 0) :
    MatesAgree (⨁ T) (⨁ T') (T l) (T' l) (biproduct.π T l) := by
  have h := twist_biproduct_π T T' w hε hε' l hw
  have h2 := leftMate_rightMate (T' l) (T l) (⨁ T') (⨁ T)
    (rightMate (⨁ T) (⨁ T') (T l) (T' l) (biproduct.π T l))
  dsimp only [SquaredNorm.twist] at h
  rw [h] at h2
  exact h2.symm

end Biproduct

section Forget

attribute [local instance] forgetPairing

/-- The closed kink of the identity of an object `Y` of the Drinfeld centre, read in `C`: the
loop of the half-braiding of `Y` at the underlying object of its dual. -/
theorem forget_map_kinkTrace_id (Y Y' : DrinfeldCenter C) [ExactPairing Y Y'] :
    (DrinfeldCenter.forget C).map (kinkTrace Y Y' (𝟙 Y)) =
      η_ ((DrinfeldCenter.forget C).obj Y) ((DrinfeldCenter.forget C).obj Y') ≫
        (DrinfeldCenter.halfBraiding Y ((DrinfeldCenter.forget C).obj Y')).hom ≫
          ε_ ((DrinfeldCenter.forget C).obj Y) ((DrinfeldCenter.forget C).obj Y') := by
  simp only [kinkTrace, id_whiskerRight, Category.id_comp, Functor.map_comp,
    DrinfeldCenter.forget_map_braiding_hom]
  rfl

end Forget

section Induction

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  [∀ i, ExactPairing (X' i) (X i)]
variable (V V' : C) [ExactPairing V V'] [ExactPairing V' V]
variable [HasBiproduct (summand X X' V)] [HasBiproduct fun j => (X' j ⊗ V') ⊗ X j]
variable (h : IsSplitSemisimple k X) [RigidCategory C]

attribute [local instance] forgetPairing

/-- **The closed kink of an induced object.** Let `Y'` be a right dual, in the Drinfeld centre,
of the induction of `V`. The closed kink of the induction, read in `C`, is the number of
independent morphisms `𝟙 ⟶ V'` times the sum over the family of the right dimension of `X j`
times the left trace of the identity of `X j`. -/
theorem forget_map_kinkTrace_id_inductionCenter [Module.Finite k (𝟙_ C ⟶ V')]
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) (d : ι → k)
    (hR : ∀ j, rightTrace (X j) (X' j) (𝟙 (X j)) = d j • 𝟙 (𝟙_ C))
    (Y' : DrinfeldCenter C) [ExactPairing (inductionCenter X' V h) Y'] :
    (DrinfeldCenter.forget C).map (kinkTrace (inductionCenter X' V h) Y' (𝟙 _)) =
      ∑ j, ((Module.finrank k (𝟙_ C ⟶ V') : k) * d j) • leftTrace (X j) (X' j) (𝟙 (X j)) := by
  classical
  let D : C := ⨁ fun j => (X' j ⊗ V') ⊗ X j
  let pD : ExactPairing (indObj X X' V) D :=
    biprodPairing (summand X X' V) (fun j => (X' j ⊗ V') ⊗ X j) (fun _ => (1 : k))
      (fun _ => one_ne_zero)
  let qD : ExactPairing D (indObj X X' V) :=
    biprodPairing (fun j => (X' j ⊗ V') ⊗ X j) (summand X X' V) (fun _ => (1 : k))
      (fun _ => one_ne_zero)
  have hinj : ∀ j, MatesAgree (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j) (indObj X X' V) D
      (inj X X' V j) := fun j =>
    matesAgree_biproduct_ι (summand X X' V) (fun j => (X' j ⊗ V') ⊗ X j) (fun _ => (1 : k))
      rfl rfl j one_ne_zero
  have hprj : ∀ j, MatesAgree (indObj X X' V) D (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j)
      (prj X X' V j) := fun j =>
    matesAgree_biproduct_π (summand X X' V) (fun j => (X' j ⊗ V') ⊗ X j) (fun _ => (1 : k))
      rfl rfl j one_ne_zero
  have key := rightTrace_leftPartialTrace_tau X' V V' h D h0 hinj hprj d hR
  have hσ : ((induction X' V h).2.β (indObj X X' V)).hom = sigma X' V h (indObj X X' V) D :=
    induction_β_hom X' V h (indObj X X' V) D
  have hστ := sigma_tau X' V h D (indObj X X' V) D
  rw [← hσ] at hστ
  have htau : tau X' V h D (indObj X X' V) = ((induction X' V h).2.β (indObj X X' V)).inv :=
    (Iso.hom_comp_eq_id _).1 hστ
  rw [← key, forget_map_kinkTrace_id, htau,
    rightTrace_leftPartialTrace_halfBraiding_inv (T := indObj X X' V) (induction X' V h).2 D]
  let pY : ExactPairing (indObj X X' V) ((DrinfeldCenter.forget C).obj Y') :=
    forgetPairing (inductionCenter X' V h) Y'
  exact coevaluation_halfBraiding_evaluation_eq (T := indObj X X' V) (induction X' V h).2
    ((DrinfeldCenter.forget C).obj Y') D

end Induction

end CenterInduction
