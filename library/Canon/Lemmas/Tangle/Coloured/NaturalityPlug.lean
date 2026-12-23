/-
The value of a coloured class of framed tangles with a morphism from the unit put in at its
lower end, and naturality in the colour of a string that starts there.
-/
import Canon.Lemmas.Tangle.Coloured.Naturality

/-!
# Naturality of the value of a coloured class behind a morphism from the unit

Let `f` be a class of framed tangles without closed components in which one string joins a
letter of the lower word to a letter of the upper word, both of the sign `true`. If the lower
word reads as a word `wA` followed by a word into which a morphism `P` from the unit object is
put, and the letter of the string lies in the second word, then changing the colour of the
string along a morphism `g` after `P` is the same as changing it after the value of the class
(`TangleB.FramedHom.cval_plug_comp_letterMap`, and
`TangleB.FramedHom.cval_plug_comp_letterMap_of_eq` for words given up to equality). This is the
form in which the naturality of the value in the colour of a string is applied to a ribbon
diagram cut along the tails of its coupons.

* `TangleB.FramedHom.castIso_hom_comp_cval`: the value at a lower word given up to equality.
* `TangleB.FramedHom.cval_eq_of_isClassOf`: classes with a common member have the same values.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous

namespace TangleB

namespace FramedHom

open RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) {v w : List Bool}

/-- The value of a class at a lower word given up to equality. -/
@[reassoc]
theorem castIso_hom_comp_cval (f : FramedHom v w) {vb vb' : List (C × Bool)} (h : vb = vb')
    (vt : List (C × Bool)) :
    (castIso signedObj h).hom ≫ f.cval hθ vb' vt = f.cval hθ vb vt := by
  subst h
  simp

/-- Two classes with a common member have the same values. -/
theorem cval_eq_of_isClassOf {v' w' : List Bool} {f : FramedHom v w} {f' : FramedHom v' w'}
    {a c : ℕ} {T : FramedTangleB a c} (hT : f.IsClassOf T) (hT' : f'.IsClassOf T)
    (vb vt : List (C × Bool)) : f.cval hθ vb vt = f'.cval hθ vb vt := by
  obtain rfl : v = v' := hT.1.1.symm.trans hT'.1.1
  obtain rfl : w = w' := hT.1.2.symm.trans hT'.1.2
  rw [hT.eq hT']

/-- **Naturality in the colour of a string that starts behind a morphism from the unit.** Let a
class without closed components admit a fresh colour exactly at the letter after `wA ++ F₁` of
its lower word and at the letter after `r₁` of its upper word, both of the sign `true`. For a
morphism `P` from the unit object to the product of the word `F₁ ++ (X, true) :: F₂`, put in
behind the word `wA`, and a morphism `g : X ⟶ Y`: the value of the class at the colour `Y`
after `P` followed by `g` at that letter is the value at the colour `X` after `P`, followed by
`g` at the letter of the upper word. -/
theorem cval_plug_comp_letterMap {f : FramedHom v w} (hc : f.NoCircles)
    {wA F₁ F₂ r₁ r₂ : List (C × Bool)} {X Y : C} (g : X ⟶ Y)
    (hA : f.Admits (((wA ++ F₁).map Prod.fst).map some ++ none :: (F₂.map Prod.fst).map some)
      ((r₁.map Prod.fst).map some ++ none :: (r₂.map Prod.fst).map some))
    (hv : ((wA ++ F₁) ++ (X, true) :: F₂).map Prod.snd = v)
    (hw : (r₁ ++ (X, true) :: r₂).map Prod.snd = w)
    (P : 𝟙_ C ⟶ listObj signedObj (F₁ ++ (X, true) :: F₂)) :
    (ρ_ _).inv ≫ listObj signedObj wA ◁
        (P ≫ letterMap signedObj F₁ (x := (X, true)) (y := (Y, true)) g F₂) ≫
        (appIso signedObj wA (F₁ ++ (Y, true) :: F₂)).inv ≫
          f.cval hθ (wA ++ (F₁ ++ (Y, true) :: F₂)) (r₁ ++ (Y, true) :: r₂) =
      ((ρ_ _).inv ≫ listObj signedObj wA ◁ P ≫
        (appIso signedObj wA (F₁ ++ (X, true) :: F₂)).inv ≫
          f.cval hθ (wA ++ (F₁ ++ (X, true) :: F₂)) (r₁ ++ (X, true) :: r₂)) ≫
        letterMap signedObj r₁ (x := (X, true)) (y := (Y, true)) g r₂ := by
  have key := cval_comp_letterMap_true hθ hc g hA hv hw
  have h1 := whiskerLeft_letterMap_comp_appIso_inv signedObj wA F₁ (x := (X, true))
    (y := (Y, true)) g F₂
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h1, castIso_hom_comp_cval,
    ← key, castIso_hom_comp_cval_assoc]
  simp only [Category.assoc]

/-- Naturality in the colour of a string that starts behind a morphism from the unit, for words
given up to equality: if the morphisms `P` and `P'` from the unit differ by `g` at the letter of
the string, the values after them differ by `g` at the letter of the upper word. -/
theorem cval_plug_comp_letterMap_of_eq {f : FramedHom v w} (hc : f.NoCircles)
    {wA F₁ F₂ r₁ r₂ W W' R R' : List (C × Bool)} {X Y : C} (g : X ⟶ Y)
    (hW : W = F₁ ++ (Y, true) :: F₂) (hW' : W' = F₁ ++ (X, true) :: F₂)
    (hR : R = r₁ ++ (Y, true) :: r₂) (hR' : R' = r₁ ++ (X, true) :: r₂)
    (hA : f.Admits (((wA ++ F₁).map Prod.fst).map some ++ none :: (F₂.map Prod.fst).map some)
      ((r₁.map Prod.fst).map some ++ none :: (r₂.map Prod.fst).map some))
    (hv : ((wA ++ F₁) ++ (X, true) :: F₂).map Prod.snd = v)
    (hw : (r₁ ++ (X, true) :: r₂).map Prod.snd = w)
    (P : 𝟙_ C ⟶ listObj signedObj W) (P' : 𝟙_ C ⟶ listObj signedObj W')
    (hP : P ≫ (castIso signedObj hW).hom = P' ≫ (castIso signedObj hW').hom ≫
      letterMap signedObj F₁ (x := (X, true)) (y := (Y, true)) g F₂) :
    ((ρ_ _).inv ≫ listObj signedObj wA ◁ P ≫ (appIso signedObj wA W).inv ≫
        f.cval hθ (wA ++ W) R) ≫ (castIso signedObj hR).hom =
      ((ρ_ _).inv ≫ listObj signedObj wA ◁ P' ≫ (appIso signedObj wA W').inv ≫
        f.cval hθ (wA ++ W') R') ≫ (castIso signedObj hR').hom ≫
          letterMap signedObj r₁ (x := (X, true)) (y := (Y, true)) g r₂ := by
  subst hW hW' hR hR'
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp] at hP ⊢
  rw [hP]
  exact cval_plug_comp_letterMap hθ hc g hA hv hw P'

end FramedHom

end TangleB
