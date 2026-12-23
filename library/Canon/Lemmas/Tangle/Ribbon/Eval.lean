import Canon.Lemmas.Tangle.Ribbon.Valuation

/-!
# The evaluation of the presented ribbon category in a ribbon category

Let `θ` be a ribbon structure on a braided monoidal category `C` with duals and `X` an object
of `C`. The evaluation functor of the valuation `TangleB.RibbonCat.valuation θ X` respects the
relations of the presented ribbon category, so it descends to a monoidal functor
`TangleB.RibbonCat.eval hθ X : TangleB.RibbonCat ⥤ C`. Its value at the one-letter word `[s]` is
`X ⊗ 𝟙` or `Xᘁ ⊗ 𝟙`; it carries the crossing of two strands to the braiding of their images
(`TangleB.RibbonCat.μ_comp_eval_map_X`) and the positive curl of a strand to the twist of its
image (`TangleB.RibbonCat.eval_map_curlR`).
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous Autonomous.WordCat

universe v u

namespace TangleB.RibbonCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The monoidal functor from the presented ribbon category to a braided monoidal category
with duals and a ribbon structure `θ` determined by an object `X`: the strand `true` is sent
to `X ⊗ 𝟙`, the strand `false` to `Xᘁ ⊗ 𝟙`, the positive crossings to the braiding, the cups
and caps to the duality of `X` and to the pairing twisted by `θ`. -/
def eval (hθ : TensorCat.IsRibbon θ) (X : C) : RibbonCat ⥤ C :=
  MonoidalQuotient.lift (valuation θ X).functor (valuation_respects X hθ)

instance (hθ : TensorCat.IsRibbon θ) (X : C) : (eval hθ X).Monoidal :=
  inferInstanceAs (MonoidalQuotient.lift (valuation θ X).functor
    (valuation_respects X hθ)).Monoidal

variable (hθ : TensorCat.IsRibbon θ) (X : C)

/-- The value of the evaluation functor at a one-letter word. -/
theorem eval_obj_pt (s : Bool) : (eval hθ X).obj (pt s) = valuationObj X s ⊗ 𝟙_ C := rfl

/-- The evaluation functor on the class of a planar diagram. -/
theorem eval_map_proj {A B : Diag} (f : A ⟶ B) :
    (eval hθ X).map (proj.map f) = (valuation θ X).functor.map f := rfl

/-- The evaluation functor carries the crossing of two strands to the braiding of their
images. -/
theorem μ_comp_eval_map_X (s t : Bool) :
    Functor.LaxMonoidal.μ (eval hθ X) (pt s) (pt t) ≫ (eval hθ X).map (RibbonCat.X s t).hom =
      (β_ ((eval hθ X).obj (pt s)) ((eval hθ X).obj (pt t))).hom ≫
        Functor.LaxMonoidal.μ (eval hθ X) (pt t) (pt s) := by
  have hnat : (β_ (valuationObj X s ⊗ 𝟙_ C) (valuationObj X t ⊗ 𝟙_ C)).hom =
      ((ρ_ (valuationObj X s)).hom ⊗ₘ (ρ_ (valuationObj X t)).hom) ≫
        (β_ (valuationObj X s) (valuationObj X t)).hom ≫
        ((ρ_ (valuationObj X t)).inv ⊗ₘ (ρ_ (valuationObj X s)).inv) := by
    rw [braiding_naturality_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
      id_tensorHom_id, Category.comp_id]
  change (appIso (valuation θ X).obj [s] [t]).inv ≫
      (valuation θ X).functor.map (Diag.cross true s t) =
    (β_ (valuationObj X s ⊗ 𝟙_ C) (valuationObj X t ⊗ 𝟙_ C)).hom ≫
      (appIso (valuation θ X).obj [t] [s]).inv
  rw [valuation_map_cross_true, hnat]
  dsimp only [appIso_cons_inv, appIso_nil_inv, valuation_obj, listObj]
  monoidal

/-- The evaluation functor carries the positive right curl of a strand to the twist of its
image. -/
theorem eval_map_curlR (s : Bool) :
    (eval hθ X).map (proj.map (Diag.curlR true s)) = θ.hom.app ((eval hθ X).obj (pt s)) :=
  valuation_map_curlR_eq_twist X hθ s

end TangleB.RibbonCat
