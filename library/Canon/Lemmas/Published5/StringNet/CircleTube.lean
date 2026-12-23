import Canon.Published5.StringNet.CircleCat

/-!
# The category of boundary values on the circle and the tube category

Cutting string nets on the annulus along a radius is an equivalence from the category of boundary
values on the circle to the tube category.

## Main definitions and results

* `Published5.StringNet.cutAnnulus`: string nets on the annulus as cut nets.
* `Published5.StringNet.cutCircle`: the functor.
* `Published5.StringNet.isEquivalence_cutCircle`: it is an equivalence.
-/

open CategoryTheory MonoidalCategory Autonomous Set TensorCat
open BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe w v u

namespace Published5.StringNet

section Pivotal

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] (hC : IsUnitCentral C)

/-- String nets on the annulus, cut along a radius. -/
noncomputable def cutAnnulus (V W : CircleValue C) : AnnulusSpace k V W ≃ₗ[k]
    Tube.Hom k (listObj (fun X => X) V.colours) (listObj (fun X => X) W.colours) :=
  cutEquiv k hC (exists_common_angle V W V V).choose_spec.2.1
    (exists_common_angle V W V V).choose_spec.2.2.1

/-- The angle at which the annulus is cut does not matter. -/
theorem cutAnnulus_eq {V W : CircleValue C} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hV : ∀ x ∈ V.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) (hW : ∀ x ∈ W.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) :
    cutAnnulus k hC V W = cutEquiv k hC hV hW :=
  cutEquiv_eq k hC _ _ hV hW (exists_common_angle V W V V).choose_spec.1 hδ

/-- Stacks go to composites. -/
theorem cutAnnulus_stackSpace {V W X : CircleValue C} (x : AnnulusSpace k V W)
    (y : AnnulusSpace k W X) : cutAnnulus k hC V X (stackSpace k x y) =
      Tube.comp k _ _ _ (cutAnnulus k hC V W x) (cutAnnulus k hC W X y) := by
  obtain ⟨δ, hδ, hV, hW, hX, -⟩ := exists_common_angle V W X V
  rw [cutAnnulus_eq k hC hδ hV hX, cutAnnulus_eq k hC hδ hV hW, cutAnnulus_eq k hC hδ hW hX,
    cutEquiv_stackSpace]

end Pivotal

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- Cutting along a radius, as a functor to the tube category. -/
noncomputable def cutCircle : CircleCat k C ⥤ TubeCat k C where
  obj V := TubeCat.obj k (CircleValue.colours V)
  map {V W} f := cutAnnulus k (isUnitCentral_of_isFusion k C) V W f
  map_id _ := cutEquiv_identityGraph k _ _
  map_comp f g := cutAnnulus_stackSpace k _ f g

instance : (cutCircle k C).Additive where
  map_add {V W f g} := map_add (cutAnnulus k (isUnitCentral_of_isFusion k C) V W) f g

instance : (cutCircle k C).Linear k where
  map_smul {V W} f r := map_smul (cutAnnulus k (isUnitCentral_of_isFusion k C) V W) r f

/-- **The category of boundary values on the circle is the tube category.** -/
instance isEquivalence_cutCircle : (cutCircle k C).IsEquivalence where
  faithful := ⟨fun {V W} _ _ h => (cutAnnulus k (isUnitCentral_of_isFusion k C) V W).injective h⟩
  full := ⟨fun {V W} f => (cutAnnulus k (isUnitCentral_of_isFusion k C) V W).surjective f⟩
  essSurj := ⟨fun L => by
    obtain ⟨V, rfl⟩ := exists_colours L
    exact ⟨(⟨V.points, V.pairwise, fun x hx => Ioo_subset_Ico_self (V.mem x hx)⟩ : CircleValue C),
      ⟨Iso.refl _⟩⟩⟩

end Published5.StringNet
