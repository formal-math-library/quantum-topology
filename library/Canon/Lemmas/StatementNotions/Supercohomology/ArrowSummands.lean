import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Labels
import Canon.Lemmas.StatementNotions.Supercohomology.Summands

/-!
# Summands of the 1-morphisms of a linear Gray category

The summands of the 1-morphisms of a linear Gray category, between the objects of the linear Gray
category itself.  Unlike the linear Gray category of summands it has no new zero objects.

## Main definitions

* `arrowSummands`: linear Gray categories of summands of 1-morphisms, with their central functors.
* `arrowSummandsInclusion`: the inclusion.

## Main results

* `isDenseEmbedding_arrowSummandsInclusion`: the inclusion is a dense embedding.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion FurtherNotions TensorCat

namespace FurtherProofs.MultifusionClassification

open GrayCategories (Summand cell_eq_iff functor_ext)

variable {k : Type w} [Field k] {ι : Type}

section

variable {B : LinearTwoCat.{w, u} k} {P Q : Summand B}

/-- The proofs that a summand of an object is the whole object. -/
abbrev IsWhole (P : Summand B) : Type u := ULift (PLift (∃ x, P = Summand.whole x))

theorem IsWhole.heq (h : P = Q) (a : IsWhole P) (b : IsWhole Q) : a ≍ b := by
  subst h
  exact heq_of_eq (Subsingleton.elim a b)

end

variable {C D E : LinearGrayCat.{w, u} k ι}

variable (D) in
/-- The whole objects among the summands of objects. -/
def wholeLabels : PathGray.Labels (Summand.functor.obj D) where
  label := IsWhole
  unit i := ⟨⟨D.unit i, (Summand.inclusion.app D).obj_unit i⟩⟩
  tensor a b := ⟨⟨by
    obtain ⟨x, rfl⟩ := a.down.down
    obtain ⟨y, rfl⟩ := b.down.down
    exact ⟨D.tensor x y, ((Summand.inclusion.app D).obj_tensor x y).symm⟩⟩⟩
  tensor_assoc _ _ _ := IsWhole.heq ((Summand.functor.obj D).tensor_assoc _ _ _) _ _
  unit_tensor _ := IsWhole.heq ((Summand.functor.obj D).unit_tensor _) _ _
  tensor_unit _ := IsWhole.heq ((Summand.functor.obj D).tensor_unit _) _ _

/-- Strict functors carry whole objects to whole objects. -/
theorem exists_map_eq_whole (Φ : D ⟶ E) {i j : ι} {P : (Summand.functor.obj D).hom i j}
    (h : ∃ x, P = Summand.whole x) : ∃ x, (Summand.functor.map Φ).obj i j P = Summand.whole x := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨Φ.obj i j x, Summand.image_whole (Φ.fn i j) x⟩

/-- The linear Gray categories of summands of 1-morphisms, as a functor. -/
def arrowFunctor : LinearGrayCat.{w, u} k ι ⥤ LinearGrayCat.{w, u} k ι where
  obj D := PathGray.labelled (Summand.functor.obj D) (wholeLabels D)
  map Φ :=
    let Ψ := Summand.functor.map Φ
    { obj := fun i j P => ⟨Ψ.obj i j P.1, ⟨⟨exists_map_eq_whole Φ P.2.down.down⟩⟩⟩
      fn := fun i j =>
        { map := fun P Q => (Ψ.fn i j).map P.1 Q.1
          linear := fun P Q => (Ψ.fn i j).linear P.1 Q.1
          map_id := fun P => (Ψ.fn i j).map_id P.1
          map_comp := fun F G => (Ψ.fn i j).map_comp F G
          map_whiskerLeft := fun F _ _ θ => (Ψ.fn i j).map_whiskerLeft F θ
          map_whiskerRight := fun η G => (Ψ.fn i j).map_whiskerRight η G }
      obj_unit := fun i => Sigma.ext (Ψ.obj_unit i) (IsWhole.heq (Ψ.obj_unit i) _ _)
      obj_tensor := fun P Q => Sigma.ext (Ψ.obj_tensor P.1 Q.1)
        (IsWhole.heq (Ψ.obj_tensor P.1 Q.1) _ _)
      fn_left := fun R P Q => Ψ.fn_left R.1 P.1 Q.1
      fn_right := fun R P Q => Ψ.fn_right R.1 P.1 Q.1
      fn_interchange := fun F G => Ψ.fn_interchange F G }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 2-morphisms between whole objects are equal, with their ends, if they are equal as 2-morphisms
of summands. -/
theorem cell_labelled {i j : ι} {P Q P' Q' : (arrowFunctor.obj D).hom i j} {F G : P ⟶ Q}
    {F' G' : P' ⟶ Q'} {θ : F ⟶ G} {θ' : F' ⟶ G'}
    (h : GrayCategories.cell (B := (Summand.functor.obj D).hom i j) (x := P.1) (y := Q.1) θ =
      GrayCategories.cell (B := (Summand.functor.obj D).hom i j) (x := P'.1) (y := Q'.1) θ') :
    GrayCategories.cell θ = GrayCategories.cell θ' := by
  obtain ⟨P, p⟩ := P
  obtain ⟨Q, q⟩ := Q
  obtain ⟨P', p'⟩ := P'
  obtain ⟨Q', q'⟩ := Q'
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := cell_eq_iff.1 h
  dsimp only at h₁ h₂
  subst h₁ h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₄
  obtain rfl := eq_of_heq h₅
  obtain rfl := eq_of_heq (IsWhole.heq rfl p p')
  obtain rfl := eq_of_heq (IsWhole.heq rfl q q')
  rfl

/-- The inclusion in the summands of 1-morphisms. -/
def arrowInclusion : 𝟭 (LinearGrayCat.{w, u} k ι) ⟶ arrowFunctor where
  app D :=
    let Ψ := Summand.inclusion.app D
    { obj := fun _ _ x => ⟨Summand.whole x, ⟨⟨x, rfl⟩⟩⟩
      fn := fun i j =>
        { map := fun x y => (Ψ.fn i j).map x y
          linear := fun x y => (Ψ.fn i j).linear x y
          map_id := fun x => (Ψ.fn i j).map_id x
          map_comp := fun f g => (Ψ.fn i j).map_comp f g
          map_whiskerLeft := fun f _ _ θ => (Ψ.fn i j).map_whiskerLeft f θ
          map_whiskerRight := fun η g => (Ψ.fn i j).map_whiskerRight η g }
      obj_unit := fun i => Sigma.ext (Ψ.obj_unit i) (IsWhole.heq (Ψ.obj_unit i) _ _)
      obj_tensor := fun x y => Sigma.ext (Ψ.obj_tensor x y) (IsWhole.heq (Ψ.obj_tensor x y) _ _)
      fn_left := fun a x y => Ψ.fn_left a x y
      fn_right := fun b x y => Ψ.fn_right b x y
      fn_interchange := fun f g => Ψ.fn_interchange f g }
  naturality _ _ Φ := functor_ext fun {i j x y _ _} α => cell_labelled (congrArg
    (fun Ψ => GrayCategories.cell (((LinearGrayCat.Functor.fn Ψ i j).map x y).map α))
      (Summand.inclusion.naturality Φ))

theorem isDenseEmbedding_arrowInclusion (D : LinearGrayCat.{w, u} k ι) :
    IsDenseEmbedding (arrowInclusion.app D) where
  faithful := (Summand.isDenseEmbedding_inclusion D).faithful
  full := (Summand.isDenseEmbedding_inclusion D).full
  exists_retract := (Summand.isDenseEmbedding_inclusion D).exists_retract
  exists_retract_id {i j} P := by
    obtain ⟨x, hx⟩ := P.2.down.down
    obtain rfl : P = (arrowInclusion.app D).obj i j x := Sigma.ext hx (IsWhole.heq hx _ _)
    exact ⟨x, 𝟙 _, 𝟙 _, ⟨Retract.ofIso (λ_ _).symm⟩⟩

theorem isIdempotentComplete_arrowFunctor {i j : ι} (P Q : (arrowFunctor.obj D).hom i j) :
    IsIdempotentComplete (P ⟶ Q) :=
  Summand.isIdempotentComplete P.1 Q.1

section

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

theorem isAdditivelyDense_arrowInclusion (D : LinearGrayCat.{w, u} k ι) :
    IsAdditivelyDense (arrowInclusion.app D) :=
  (isDenseEmbedding_arrowInclusion D).isAdditivelyDense

/-- The linear Gray categories of summands of 1-morphisms, with their central functors. -/
noncomputable def arrowSummands : CentralCat.{w, u} k ι E ⥤ CentralCat.{w, u} k ι E :=
  centralLift arrowInclusion isAdditivelyDense_arrowInclusion

/-- The inclusion in the summands of 1-morphisms. -/
noncomputable def arrowSummandsInclusion : 𝟭 (CentralCat.{w, u} k ι E) ⟶ arrowSummands :=
  centralLiftInclusion arrowInclusion isAdditivelyDense_arrowInclusion

theorem isDenseEmbedding_arrowSummandsInclusion (X : CentralCat.{w, u} k ι E) :
    IsDenseEmbedding (arrowSummandsInclusion.app X).functor :=
  isDenseEmbedding_arrowInclusion X.toGrayCat

/-- The summands carry twists to twists. -/
theorem arrowSummands_map_twist (θ : MonoidalInvolution E) (X : CentralCat.{w, u} k ι E) :
    arrowSummands.map ((CentralCat.twist θ).app X) =
      (CentralCat.twist θ).app (arrowSummands.obj X) :=
  centralLift_map_twist _ _ θ X

end

end FurtherProofs.MultifusionClassification
