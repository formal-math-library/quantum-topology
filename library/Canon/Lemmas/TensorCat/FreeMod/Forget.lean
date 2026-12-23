import Canon.Lemmas.Bimod.Regular
import Canon.Lemmas.TensorCat.FreeMod.Basic

/-!
# The underlying object of a free module, and regularity of morphisms of free modules

For an algebra `A` of a monoidal category `C`, the underlying object of the free module on `V`
is `V ⊗ A`, and a morphism `f : V ⟶ W ⊗ A` of free modules induces the morphism
`TensorCat.FreeMod.undMap f : V ⊗ A ⟶ W ⊗ A` of `C`.  This assignment respects composition and
is injective, and its image consists of the morphisms that commute with the actions of `A`.

If `A` is separable and every morphism of `C` is von Neumann regular (`f ≫ g ≫ f = f` for some
`g`), then every morphism of free `A`-modules is regular: average such a `g` over the action
of `A` (`TensorCat.FreeMod.exists_comp_comp_eq`).
-/

open CategoryTheory MonoidalCategory MonObj

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace FreeMod

variable {A : C} [MonObj A]

/-- The unit of `A` acts trivially on a free module, in the form of the unit law of a right
action. -/
theorem whiskerLeft_one_act (W : C) : (W ⊗ A) ◁ η[A] ≫ act A W = (ρ_ (W ⊗ A)).hom := by
  have h := unit_act (A := A) W
  rw [unit, Category.assoc] at h
  rw [← cancel_epi (ρ_ (W ⊗ A)).inv, h, Iso.inv_hom_id]

/-- The action of `A` on a free module is associative, in the form of the associativity law of
a right action. -/
theorem whiskerLeft_mul_act (W : C) :
    (W ⊗ A) ◁ μ[A] ≫ act A W = (α_ (W ⊗ A) A A).inv ≫ act A W ▷ A ≫ act A W := by
  rw [act_whiskerRight_act]
  simp only [act, Category.assoc, Iso.inv_hom_id_assoc]

/-- The morphism `V ⊗ A ⟶ W ⊗ A` of `C` between the underlying objects given by a morphism
`f : V ⟶ W ⊗ A` of free modules: `f ⊗ A` followed by the action of `A`. -/
def undMap {V W : FreeMod A} (f : V ⟶ W) : V.obj ⊗ A ⟶ W.obj ⊗ A :=
  f.hom ▷ A ≫ act A W.obj

/-- The morphism of underlying objects given by a composite is the composite. -/
theorem undMap_comp {V W U : FreeMod A} (f : V ⟶ W) (g : W ⟶ U) :
    undMap (f ≫ g) = undMap f ≫ undMap g := by
  simp only [undMap, comp_hom, comp_whiskerRight, Category.assoc, act_whiskerRight_act,
    act_naturality_assoc]

/-- A morphism of free modules is the restriction to the generating object of the morphism
of underlying objects. -/
theorem unit_comp_undMap {V W : FreeMod A} (f : V ⟶ W) : unit A V.obj ≫ undMap f = f.hom := by
  rw [undMap, ← unit_naturality_assoc, unit_act, Category.comp_id]

/-- A morphism of free modules is determined by the morphism of underlying objects. -/
theorem undMap_injective {V W : FreeMod A} : Function.Injective (undMap (V := V) (W := W)) := by
  intro f g h
  ext
  rw [← unit_comp_undMap f, ← unit_comp_undMap g, h]

/-- The morphism of underlying objects given by a morphism of free modules commutes with the
actions of `A`. -/
theorem act_comp_undMap {V W : FreeMod A} (f : V ⟶ W) :
    act A V.obj ≫ undMap f = undMap f ▷ A ≫ act A W.obj := by
  simp only [undMap, comp_whiskerRight, Category.assoc, act_whiskerRight_act,
    act_naturality_assoc]

/-- A morphism of `C` between the underlying objects of two free modules that commutes with
the actions of `A` is the morphism given by its restriction to the generating object. -/
theorem undMap_mk {V W : FreeMod A} (h : V.obj ⊗ A ⟶ W.obj ⊗ A)
    (hh : act A V.obj ≫ h = h ▷ A ≫ act A W.obj) :
    undMap (⟨unit A V.obj ≫ h⟩ : V ⟶ W) = h := by
  rw [undMap, comp_whiskerRight, Category.assoc, ← hh, unit_whiskerRight_act_assoc]

/-- Averaging over a separability idempotent: if every morphism of the ambient category is von
Neumann regular, so is every morphism of free modules over a separable algebra. -/
theorem exists_comp_comp_eq (hA : IsSeparableAlgebra A)
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) {V W : FreeMod A}
    (f : V ⟶ W) : ∃ g : W ⟶ V, f ≫ g ≫ f = f := by
  obtain ⟨s, hs1, hsL, hsR⟩ := hA
  obtain ⟨g₀, hg₀⟩ := hreg (undMap f)
  have hf := act_comp_undMap f
  have hg : act A W.obj ≫ Bimod.rightAverage s (act A W.obj) (act A V.obj) g₀ =
      Bimod.rightAverage s (act A W.obj) (act A V.obj) g₀ ▷ A ≫ act A V.obj :=
    Bimod.comp_rightAverage s hsL hsR _ _ (whiskerLeft_mul_act W.obj) (whiskerLeft_mul_act V.obj)
      g₀
  refine ⟨⟨unit A W.obj ≫ Bimod.rightAverage s (act A W.obj) (act A V.obj) g₀⟩, ?_⟩
  apply undMap_injective
  rw [undMap_comp, undMap_comp, undMap_mk _ hg,
    Bimod.comp_rightAverage_comp s (act A V.obj) (act A W.obj) (act A V.obj) (act A W.obj)
      (undMap f) hf (undMap f) hf, hg₀,
    Bimod.rightAverage_eq_self s hs1 _ _ (whiskerLeft_one_act V.obj) (whiskerLeft_mul_act V.obj)
      _ hf]

end FreeMod

end TensorCat
