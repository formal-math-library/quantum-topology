/-
A right trace on an ideal is already determined by its compatibility with the partial traces
over the objects of the ideal.
-/
import Canon.Lemmas.ModifiedTrace.Ribbon

/-!
# Right traces and partial traces over objects of the ideal

In the definition of a right trace on an ideal `I` the compatibility
`t_{V ⊗ W} (f) = t_V (tr_r^W (f))` is asked for every object `W` of the category.  It is enough
to ask it for the objects `W` of `I`: an object `V` is a retract of `V ⊗ (V^* ⊗ V)`, so that
`V ⊗ W` is a retract of `V ⊗ ((V^* ⊗ V) ⊗ W)`, and `V^* ⊗ V` and `(V^* ⊗ V) ⊗ W` belong to `I`
as soon as `V` does.

* `ModifiedTrace.retractTensorDual`: `V` as a retract of `V ⊗ (V^* ⊗ V)`.
* `ModifiedTrace.rightPartialTrace_retractTensor`: the partial trace over `Z ⊗ W` of an
  endomorphism transported along a retraction of `V` in `V ⊗ Z`.
* `ModifiedTrace.isRightTrace_of_mem`: a cyclic family on an ideal of a ribbon category that is
  compatible with the partial traces over the objects of the ideal is a right trace.
-/

universe w v u

namespace ModifiedTrace

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The object `V` is a retract of `V ⊗ (Vᘁ ⊗ V)`: the coevaluation creates the first two
factors and the evaluation closes the last two. -/
def retractTensorDual (V : C) : Retract V (V ⊗ (Vᘁ ⊗ V)) where
  i := (λ_ V).inv ≫ η_ V Vᘁ ▷ V ≫ (α_ V Vᘁ V).hom
  r := V ◁ ε_ V Vᘁ ≫ (ρ_ V).hom
  retract := by
    simp only [Category.assoc]
    rw [ExactPairing.evaluation_coevaluation_assoc]
    simp

/-- For a twist, the right partial trace over `Z ⊗ W` of an endomorphism of `V ⊗ W` transported
to `V ⊗ (Z ⊗ W)` along a retraction `ρ` of `V` in `V ⊗ Z` is the right partial trace over `Z`
of the right partial trace over `W`, transported along `ρ`. -/
theorem rightPartialTrace_retractTensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) {V Z : C}
    (ρ : Retract V (V ⊗ Z)) (W : C) (f : V ⊗ W ⟶ V ⊗ W) :
    rightPartialTrace θ (Z ⊗ W)
        ((α_ V Z W).inv ≫ ρ.r ▷ W ≫ f ≫ ρ.i ▷ W ≫ (α_ V Z W).hom) =
      rightPartialTrace θ Z (ρ.r ≫ rightPartialTrace θ W f ≫ ρ.i) := by
  let _ := fun X : C => TensorCat.twistedPairing θ X
  change Pivotal.rightPartialTrace (Z ⊗ W) (Z ⊗ W)ᘁ _ =
    Pivotal.rightPartialTrace Z Zᘁ (ρ.r ≫ Pivotal.rightPartialTrace W Wᘁ f ≫ ρ.i)
  rw [Pivotal.rightPartialTrace_eq_of_matesAgree (Z ⊗ W) (Z ⊗ W)ᘁ (Wᘁ ⊗ Zᘁ)
    (TensorCat.matesAgree_twistedPairing_tensor hθ Z W), Pivotal.rightPartialTrace_tensor]
  have h : (α_ V Z W).hom ≫ ((α_ V Z W).inv ≫ ρ.r ▷ W ≫ f ≫ ρ.i ▷ W ≫ (α_ V Z W).hom) ≫
      (α_ V Z W).inv = ρ.r ▷ W ≫ (f ≫ ρ.i ▷ W) := by
    simp
  rw [h, Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_comp_right]

variable {k : Type w} [CommRing k] [Preadditive C] [Linear k C]

/-- A family of linear forms on the endomorphisms of the objects of an ideal `I` of a ribbon
category that is cyclic and satisfies `t_{V ⊗ W} (f) = t_V (tr_r^W (f))` for the objects `V`
and `W` of `I` is a right trace on `I`: the same identity then holds for every object `W` of
the category. -/
theorem isRightTrace_of_mem {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} (hθ : TensorCat.IsRibbon θ)
    (hI : IsIdeal I)
    (hc : ∀ (V W : I.FullSubcategory) (f : V.obj ⟶ W.obj) (g : W.obj ⟶ V.obj),
      t V (f ≫ g) = t W (g ≫ f))
    (hp : ∀ (V W : I.FullSubcategory) (h : I (V.obj ⊗ W.obj))
      (f : V.obj ⊗ W.obj ⟶ V.obj ⊗ W.obj),
      t ⟨V.obj ⊗ W.obj, h⟩ f = t V (rightPartialTrace θ W.obj f)) :
    IsRightTrace θ I t := by
  refine ⟨hθ, hI, hc, fun V W h f => ?_⟩
  have hZ : I (V.objᘁ ⊗ V.obj) := (hI.2 V.obj V.objᘁ V.property).2
  have hZW : I ((V.objᘁ ⊗ V.obj) ⊗ W) := (hI.2 _ W hZ).1
  have hVZ : I (V.obj ⊗ (V.objᘁ ⊗ V.obj)) := (hI.2 V.obj _ V.property).1
  have hVZW : I (V.obj ⊗ ((V.objᘁ ⊗ V.obj) ⊗ W)) := (hI.2 V.obj _ V.property).1
  let ρ := retractTensorDual V.obj
  let a := (α_ V.obj (V.objᘁ ⊗ V.obj) W)
  have hir : (ρ.i ▷ W ≫ a.hom) ≫ a.inv ≫ ρ.r ▷ W = 𝟙 (V.obj ⊗ W) := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, ρ.retract, id_whiskerRight]
  calc t ⟨V.obj ⊗ W, h⟩ f
      = t ⟨V.obj ⊗ W, h⟩ ((f ≫ ρ.i ▷ W ≫ a.hom) ≫ a.inv ≫ ρ.r ▷ W) := by
        rw [Category.assoc, hir, Category.comp_id]
    _ = t ⟨V.obj ⊗ ((V.objᘁ ⊗ V.obj) ⊗ W), hVZW⟩
          ((a.inv ≫ ρ.r ▷ W) ≫ f ≫ ρ.i ▷ W ≫ a.hom) :=
        hc ⟨V.obj ⊗ W, h⟩ ⟨_, hVZW⟩ (f ≫ ρ.i ▷ W ≫ a.hom) (a.inv ≫ ρ.r ▷ W)
    _ = t V (rightPartialTrace θ ((V.objᘁ ⊗ V.obj) ⊗ W)
          ((a.inv ≫ ρ.r ▷ W) ≫ f ≫ ρ.i ▷ W ≫ a.hom)) := hp V ⟨_, hZW⟩ hVZW _
    _ = t V (rightPartialTrace θ (V.objᘁ ⊗ V.obj) (ρ.r ≫ rightPartialTrace θ W f ≫ ρ.i)) := by
        rw [Category.assoc, rightPartialTrace_retractTensor hθ.1]
    _ = t ⟨V.obj ⊗ (V.objᘁ ⊗ V.obj), hVZ⟩ (ρ.r ≫ rightPartialTrace θ W f ≫ ρ.i) :=
        (hp V ⟨_, hZ⟩ hVZ _).symm
    _ = t V ((rightPartialTrace θ W f ≫ ρ.i) ≫ ρ.r) :=
        hc ⟨_, hVZ⟩ V ρ.r (rightPartialTrace θ W f ≫ ρ.i)
    _ = t V (rightPartialTrace θ W f) := by
        rw [Category.assoc, ρ.retract, Category.comp_id]

end ModifiedTrace
