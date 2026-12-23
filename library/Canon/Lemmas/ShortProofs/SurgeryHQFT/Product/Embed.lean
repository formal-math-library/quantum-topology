/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.GCentre.Hom
import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent

/-!
# A braided crossed category and its neutral component in the `G`-centre

An object `U` of a braided `G`-crossed category has a half-braiding relative to the neutral
component by the inverse of `c_{V,U}`, and an object `Y` of degree `1` by `c_{Y,V}`.  The two
double braidings of such objects with each other are trivial, so their products carry a graph
coloured twice.

## Main definitions

* `ShortProofs.SurgeryHQFT.ofCrossed`, `ShortProofs.SurgeryHQFT.ofNeutral`: the two objects.
* `ShortProofs.SurgeryHQFT.prodObj`, `ShortProofs.SurgeryHQFT.prodMap`: products of the two.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]
  (S : BraidedGCrossed k G C)

/-- An object with the half-braiding inverse to the braidings of the objects of degree `1`. -/
def ofCrossed (U : C) : S.grading.GCentre :=
  ⟨U,
    { β := fun V hV => (S.trivialBraiding V hV U).symm
      monoidal := fun V V' hV hV' h => by
        change (S.trivialBraiding (V ⊗ V') h U).inv = _
        apply Iso.inv_ext
        have e : (S.trivialBraiding (V ⊗ V') h U).hom = (α_ V V' U).hom ≫
            (V ◁ (S.trivialBraiding V' hV' U).hom ≫ (α_ V U V').inv ≫
              (S.trivialBraiding V hV U).hom ▷ V') ≫ (α_ U V V').hom := by
          rw [← S.trivialBraiding_hexagon_reverse V V' hV hV' h U]
          simp
        rw [e]
        simp
      naturality := fun {V V'} hV hV' f => by
        change U ◁ f ≫ (S.trivialBraiding V' hV' U).inv = (S.trivialBraiding V hV U).inv ≫ f ▷ U
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
          ← S.trivialBraiding_naturality_left hV hV' f U] }⟩

/-- An object of degree `1` with its own braidings as half-braiding. -/
def ofNeutral (Y : C) (hY : S.grading.component 1 Y) : S.grading.GCentre :=
  ⟨Y,
    { β := fun V _ => S.trivialBraiding Y hY V
      monoidal := fun V V' _ _ _ => by
        have e := S.trivialBraiding_hexagon_forward Y hY V V'
        rw [← cancel_epi (α_ Y V V').hom, ← cancel_mono (α_ V V' Y).hom]
        simp only [Category.assoc] at e ⊢
        rw [e]
        simp
      naturality := fun _ _ f => S.trivialBraiding_naturality_right Y hY f }⟩

@[simp]
theorem ofCrossed_fst (U : C) : (ofCrossed S U).1 = U :=
  rfl

@[simp]
theorem ofNeutral_fst (Y : C) (hY : S.grading.component 1 Y) : (ofNeutral S Y hY).1 = Y :=
  rfl

theorem ofNeutral_β_inv (Y V : C) (hY : S.grading.component 1 Y) (hV : S.grading.component 1 V) :
    ((ofNeutral S Y hY).2.β V hV).inv = (S.trivialBraiding Y hY V).inv :=
  rfl

/-- A morphism is one of the objects with inverse braidings. -/
def ofCrossedMap {U U' : C} (f : U ⟶ U') : ofCrossed S U ⟶ ofCrossed S U' :=
  ⟨f, fun V hV => by
    change f ▷ V ≫ (S.trivialBraiding V hV U').inv = (S.trivialBraiding V hV U).inv ≫ V ◁ f
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
      S.trivialBraiding_naturality_right V hV f]⟩

/-- A morphism of degree `1` is one of the objects with their own braidings. -/
def ofNeutralMap {Y Y' : C} (hY : S.grading.component 1 Y) (hY' : S.grading.component 1 Y')
    (f : Y ⟶ Y') : ofNeutral S Y hY ⟶ ofNeutral S Y' hY' :=
  ⟨f, fun V _ => S.trivialBraiding_naturality_left hY hY' f V⟩

/-- The product of an object and of an object of degree `1`, in the `G`-centre. -/
def prodObj (U Y : C) (hY : S.grading.component 1 Y) : S.grading.GCentre :=
  ofCrossed S U ⊗ ofNeutral S Y hY

@[simp]
theorem prodObj_fst (U Y : C) (hY : S.grading.component 1 Y) : (prodObj S U Y hY).1 = U ⊗ Y :=
  rfl

/-- The product of two morphisms. -/
def prodMap {U U' Y Y' : C} (hY : S.grading.component 1 Y) (hY' : S.grading.component 1 Y')
    (f : U ⟶ U') (g : Y ⟶ Y') : prodObj S U Y hY ⟶ prodObj S U' Y' hY' :=
  ofCrossedMap S f ⊗ₘ ofNeutralMap S hY hY' g

@[simp]
theorem prodMap_f {U U' Y Y' : C} (hY : S.grading.component 1 Y)
    (hY' : S.grading.component 1 Y') (f : U ⟶ U') (g : Y ⟶ Y') :
    (prodMap S hY hY' f g).f = f ⊗ₘ g :=
  rfl

/-- The product has the degree of its first factor. -/
theorem prodObj_mem {g : G} {U Y : C} (hU : S.grading.component g U)
    (hY : S.grading.component 1 Y) : S.grading.component g (prodObj S U Y hY).1 := by
  simpa using S.grading.tensor_mem hU hY

end ShortProofs.SurgeryHQFT

end
