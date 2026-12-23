/-
A braided crossed extension as a graded extension with central structure.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CentralComponent
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.TensorCat.Picard.CrossedExtension

/-!
# From crossed extensions to central structures

Forgetting the action of a braided crossed extension leaves a graded extension in which the crossed
braiding of degree one, inverted, is a central structure.

* `TensorCat.BraidedGCrossedExtension.gradedExtension`: the graded extension.
* `TensorCat.BraidedGCrossedExtension.centralStructure`: its central structure.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

namespace BraidedGCrossedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] (X : BraidedGCrossedExtension k G C.carrier)

/-- The underlying finite tensor category of a crossed extension. -/
abbrev totalTensorCat : FinTensorCat.{w, w, w + 1} k where
  carrier := X.total.carrier
  isFiniteAbelian := inferInstance
  tensor_bilinear :=
    @isRightExactBilinear_curriedTensor_of_rigid k _ X.total.carrier _ _ _ _
      (IsMultitensor.monoidalPreadditiveB k) IsMultitensor.monoidalLinear (IsMultitensor.rigid k)
  rigid := IsMultitensor.rigid k

/-- A crossed extension without its action. -/
abbrev gradedExtension : GradedExtension C G where
  total := X.totalTensorCat
  isFusion := X.total.isFusion
  grading := X.total.crossed.grading
  isFaithful := X.isFaithful
  ι := X.emb
  ιMonoidal := X.monoidal
  ι_isTensorFunctor := X.isTensorFunctor
  ι_isEquivalence := X.isEquivalence

/-- The inverse crossed braiding with the objects of degree one, as a half-braiding. -/
def halfBraiding (Y : X.total.carrier) :
    RelativeHalfBraiding (X.total.crossed.grading.component 1) Y where
  β U hU := (X.total.crossed.trivialBraiding U hU Y).symm
  monoidal U V hU hV h := by
    have hr := X.total.crossed.trivialBraiding_hexagon_reverse U V hU hV h Y
    simp only [Iso.symm_hom]
    rw [← cancel_epi (X.total.crossed.trivialBraiding (U ⊗ V) h Y).hom, Iso.hom_inv_id,
      ← cancel_epi (α_ U V Y).inv, reassoc_of% hr, ← comp_whiskerRight_assoc, Iso.hom_inv_id]
    simp
  naturality {U V} hU hV f := by
    simp only [Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc,
      X.total.crossed.trivialBraiding_naturality_left hU hV f Y, Iso.inv_hom_id_assoc]

/-- The inverse crossed braiding with the objects of degree one is a central structure. -/
def centralStructure : X.gradedExtension.CentralStructure where
  σ Y := X.halfBraiding Y
  naturality {Y Z} f U hU := by
    change f ▷ U ≫ (X.total.crossed.trivialBraiding U hU Z).inv =
      (X.total.crossed.trivialBraiding U hU Y).inv ≫ U ◁ f
    rw [Iso.comp_inv_eq, Category.assoc,
      X.total.crossed.trivialBraiding_naturality_right U hU f, Iso.inv_hom_id_assoc]
  tensor Y Z U hU := by
    have h := X.total.crossed.trivialBraiding_hexagon_forward U hU Y Z
    change (X.total.crossed.trivialBraiding U hU (Y ⊗ Z)).inv =
      (α_ Y Z U).hom ≫ Y ◁ (X.total.crossed.trivialBraiding U hU Z).inv ≫ (α_ Y U Z).inv ≫
        (X.total.crossed.trivialBraiding U hU Y).inv ▷ Z ≫ (α_ U Y Z).hom
    symm
    apply Iso.inv_ext'
    rw [← cancel_mono (α_ U Y Z).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    rw [← cancel_epi (α_ U Y Z).hom, ← cancel_mono ((α_ U Y Z).hom)]
    simp only [Category.assoc, reassoc_of% h, Iso.inv_hom_id, Category.comp_id]
    simp
  braiding a b := by
    have h := congrArg (fun f => f.hom) (X.map_braiding b a)
    change (X.total.crossed.trivialBraiding (X.emb.obj b).obj (X.emb.obj b).property
        (X.emb.obj a).obj).inv = _
    apply Iso.inv_ext
    have hμ : ∀ x y : C.carrier,
        μ X.gradedExtension.incl x y = (μ X.emb x y).hom := fun x y => by
      rw [Functor.LaxMonoidal.comp_μ, ObjectProperty.ι_μ]
      exact Category.id_comp _
    change (μ X.emb b a).hom ≫ X.gradedExtension.incl.map (β_ b a).hom =
      (X.total.crossed.trivialBraiding (X.emb.obj b).obj (X.emb.obj b).property
        (X.emb.obj a).obj).hom ≫ (μ X.emb a b).hom at h
    rw [← hμ, ← hμ] at h
    rw [← Category.assoc (X.total.crossed.trivialBraiding _ _ _).hom, ← h, Category.assoc,
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Functor.Monoidal.μ_δ]
    rfl

end BraidedGCrossedExtension

end TensorCat

end
