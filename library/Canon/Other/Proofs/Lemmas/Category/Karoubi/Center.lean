import Canon.Other.Proofs.Lemmas.Category.Karoubi.Monoidal
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Half-braidings on objects of an idempotent completion

A summand `(X, p)` of an object `X` gets a half-braiding in the idempotent completion from
crossings `X ⊗ U ≅ U ⊗ X` that satisfy the hexagon and are natural after applying `p`.
-/

noncomputable section

universe v u

namespace Canon

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] karoubiMonoidal

variable (P : Karoubi C) (c : ∀ U : C, P.X ⊗ U ≅ U ⊗ P.X)
  (hnat : ∀ {U V : C} (f : U ⟶ V), (P.p ⊗ₘ f) ≫ (c V).hom = (c U).hom ≫ (f ⊗ₘ P.p))

include hnat in
/-- Crossings natural after the idempotent commute with it. -/
theorem crossing_inv_nat {U V : C} (f : U ⟶ V) :
    (f ⊗ₘ P.p) ≫ (c V).inv = (c U).inv ≫ (P.p ⊗ₘ f) := by
  rw [← cancel_epi (c U).hom, Iso.hom_inv_id_assoc, ← reassoc_of% (hnat f), Iso.hom_inv_id,
    Category.comp_id]

/-- The half-braiding of a summand given by crossings of the ambient object. -/
def karoubiHalfBraiding
    (hmon : ∀ U V : C, (c (U ⊗ V)).hom = (α_ _ _ _).inv ≫ (c U).hom ▷ V ≫ (α_ _ _ _).hom ≫
      U ◁ (c V).hom ≫ (α_ _ _ _).inv) : HalfBraiding P where
  β U :=
    { hom := ⟨(P.p ⊗ₘ U.p) ≫ (c U.X).hom, by
        change (P.p ⊗ₘ U.p) ≫ ((P.p ⊗ₘ U.p) ≫ (c U.X).hom) ≫ (U.p ⊗ₘ P.p) =
          (P.p ⊗ₘ U.p) ≫ (c U.X).hom
        rw [Category.assoc, ← hnat, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
          Karoubi.idem, Karoubi.idem, Karoubi.idem, Karoubi.idem]⟩
      inv := ⟨(U.p ⊗ₘ P.p) ≫ (c U.X).inv, by
        change (U.p ⊗ₘ P.p) ≫ ((U.p ⊗ₘ P.p) ≫ (c U.X).inv) ≫ (P.p ⊗ₘ U.p) =
          (U.p ⊗ₘ P.p) ≫ (c U.X).inv
        rw [Category.assoc, ← crossing_inv_nat P c hnat, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Karoubi.idem, Karoubi.idem, Karoubi.idem, Karoubi.idem]⟩
      hom_inv_id := Karoubi.hom_ext _ _ <| by
        change ((P.p ⊗ₘ U.p) ≫ (c U.X).hom) ≫ (U.p ⊗ₘ P.p) ≫ (c U.X).inv = P.p ⊗ₘ U.p
        rw [Category.assoc, ← reassoc_of% (hnat U.p), Iso.hom_inv_id, Category.comp_id,
          tensorHom_comp_tensorHom, Karoubi.idem, Karoubi.idem]
      inv_hom_id := Karoubi.hom_ext _ _ <| by
        change ((U.p ⊗ₘ P.p) ≫ (c U.X).inv) ≫ (P.p ⊗ₘ U.p) ≫ (c U.X).hom = U.p ⊗ₘ P.p
        rw [Category.assoc, ← reassoc_of% (crossing_inv_nat P c hnat U.p), Iso.inv_hom_id,
          Category.comp_id, tensorHom_comp_tensorHom, Karoubi.idem, Karoubi.idem] }
  monoidal U V := Karoubi.hom_ext _ _ <| by
    change (P.p ⊗ₘ (U.p ⊗ₘ V.p)) ≫ (c (U.X ⊗ V.X)).hom =
      ((P.p ⊗ₘ (U.p ⊗ₘ V.p)) ≫ (α_ _ _ _).inv) ≫ (((P.p ⊗ₘ U.p) ≫ (c U.X).hom) ⊗ₘ V.p) ≫
        (((U.p ⊗ₘ P.p) ⊗ₘ V.p) ≫ (α_ _ _ _).hom) ≫ (U.p ⊗ₘ ((P.p ⊗ₘ V.p) ≫ (c V.X).hom)) ≫
          ((U.p ⊗ₘ (V.p ⊗ₘ P.p)) ≫ (α_ _ _ _).inv)
    rw [hmon, ← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft]
    have h1 : (c U.X).hom ▷ V.X ≫ ((U.p ⊗ₘ P.p) ⊗ₘ V.p) =
        ((P.p ⊗ₘ U.p) ⊗ₘ V.p) ≫ (c U.X).hom ▷ V.X := by
      rw [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight, hnat]
    have h2 : U.X ◁ (c V.X).hom ≫ (U.p ⊗ₘ (V.p ⊗ₘ P.p)) =
        (U.p ⊗ₘ (P.p ⊗ₘ V.p)) ≫ U.X ◁ (c V.X).hom := by
      rw [whiskerLeft_comp_tensorHom, tensorHom_comp_whiskerLeft, hnat]
    simp only [Category.assoc]
    rw [reassoc_of% h2]
    simp only [← associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, Karoubi.idem]
    rw [← associator_inv_naturality_assoc]
    simp only [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Karoubi.idem]
    rw [reassoc_of% h1, ← associator_inv_naturality_assoc]
    simp only [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Karoubi.idem]
  naturality {U V} f := Karoubi.hom_ext _ _ <| by
    change (P.p ⊗ₘ f.f) ≫ (P.p ⊗ₘ V.p) ≫ (c V.X).hom =
      ((P.p ⊗ₘ U.p) ≫ (c U.X).hom) ≫ (f.f ⊗ₘ P.p)
    rw [Category.assoc, ← hnat, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      Karoubi.idem, Karoubi.comp_p, Karoubi.p_comp]

/-- The crossing of a summand, in the ambient category. -/
@[simp]
theorem karoubiHalfBraiding_hom_f
    (hmon : ∀ U V : C, (c (U ⊗ V)).hom = (α_ _ _ _).inv ≫ (c U).hom ▷ V ≫ (α_ _ _ _).hom ≫
      U ◁ (c V).hom ≫ (α_ _ _ _).inv) (U : Karoubi C) :
    ((karoubiHalfBraiding P c hnat hmon).β U).hom.f = (P.p ⊗ₘ U.p) ≫ (c U.X).hom :=
  rfl

/-- The inverse crossing of a summand, in the ambient category. -/
@[simp]
theorem karoubiHalfBraiding_inv_f
    (hmon : ∀ U V : C, (c (U ⊗ V)).hom = (α_ _ _ _).inv ≫ (c U).hom ▷ V ≫ (α_ _ _ _).hom ≫
      U ◁ (c V).hom ≫ (α_ _ _ _).inv) (U : Karoubi C) :
    ((karoubiHalfBraiding P c hnat hmon).β U).inv.f = (U.p ⊗ₘ P.p) ≫ (c U.X).inv :=
  rfl

end Canon
