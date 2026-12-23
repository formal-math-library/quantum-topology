import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Composition
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Squares

/-!
# Closed sentences and their paths

A sentence from the unit to itself is isomorphic to its path in front of the empty list. The
isomorphisms turn cells that match into one another and respect composites.

## Main definitions

* `BicatSquare.endsCell`: a square whose ends are trivial, as an invertible 2-cell of its sides.
* `SymmetricMonoidalComputad.LayerReading.closedCell`: a closed sentence and its path.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u t g

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B] {a : B} {u : a ⟶ a} (i : u ≅ 𝟙 a)
  {f f₁ : a ⟶ a} {g g₁ : a ⟶ a}

/-- A square between two copies of a trivial 1-morphism, as a 2-cell between its sides. -/
def endsCell (s : BicatSquare u u f g) : f ≅ g :=
  (ρ_ f).symm ≪≫ whiskerLeftIso f i.symm ≪≫ s ≪≫ whiskerRightIso i g ≪≫ λ_ g

/-- Natural squares give commuting 2-cells. -/
theorem IsNatural.endsCell {s : BicatSquare u u f g} {t : BicatSquare u u f₁ g₁} {p : f ⟶ f₁}
    {q : g ⟶ g₁} (h : IsNatural s t p q) :
    p ≫ (t.endsCell i).hom = (s.endsCell i).hom ≫ q := by
  simp only [IsNatural] at h
  dsimp [BicatSquare.endsCell]
  simp only [Category.assoc, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, reassoc_of% h,
    whisker_exchange_assoc, leftUnitor_naturality]

/-- Changes of the sides are changes of the 2-cell. -/
theorem endsCell_changeSides (p : f ≅ f₁) (q : g ≅ g₁) (s : BicatSquare u u f g) :
    (BicatSquare.changeSides p q s).endsCell i = p.symm ≪≫ s.endsCell i ≪≫ q := by
  ext
  dsimp [endsCell, whiskerLeftIso, whiskerRightIso]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    ← rightUnitor_inv_naturality_assoc]

/-- A composite of squares gives the horizontal composite. -/
theorem endsCell_comp {f' g' : a ⟶ a} (s : BicatSquare u u f g) (t : BicatSquare u u f' g') :
    (BicatSquare.comp s t).endsCell i =
      whiskerRightIso (s.endsCell i) f' ≪≫ whiskerLeftIso g (t.endsCell i) := by
  ext
  dsimp [endsCell, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ f' ◁ i.inv ⊗≫ f ◁ t.hom ⊗≫ f ◁ (i.hom ≫ i.inv) ▷ g' ⊗≫ s.hom ▷ g' ⊗≫
          i.hom ▷ (g ≫ g') ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (f ◁ ((ρ_ f').inv ≫ f' ◁ i.inv ≫ t.hom ≫ i.hom ▷ g' ≫ (λ_ g').hom) ≫
          ((ρ_ f).inv ≫ f ◁ i.inv ≫ s.hom ≫ i.hom ▷ g ≫ (λ_ g).hom) ▷ g') ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The square with identity sides gives the identity. -/
theorem endsCell_idSides : (BicatSquare.idSides u).endsCell i = Iso.refl (𝟙 a) := by
  ext
  dsimp [endsCell, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (i.inv ≫ i.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end BicatSquare

namespace SymmetricMonoidalComputad.LayerReading

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  (R : LayerReading obj hom G layerHom)

/-- A closed sentence is isomorphic to its path. -/
def closedCell (f : Sentence H .unit .unit) :
    f.eval obj hom ≅ (R.layers f []).eval obj layerHom :=
  (BicatSquare.paste (rightUnitorNat (f.eval obj hom)) (R.square f [])).endsCell unitorsInverseIso

variable {R}

/-- A cell between closed sentences is carried to the cell of paths it matches. -/
theorem Matches.closedCell {f g : Sentence H .unit .unit}
    {η : f.eval obj hom ⟶ g.eval obj hom}
    {m : (R.layers f []).eval obj layerHom ⟶ (R.layers g []).eval obj layerHom}
    (h : R.Matches η [] m) : η ≫ (R.closedCell g).hom = (R.closedCell f).hom ≫ m :=
  ((SymmetricMonoidalBicategory.isNatural_rightUnitorNat η).paste h).endsCell unitorsInverseIso

/-- The isomorphism of a composite is that of its factors. -/
theorem closedCell_comp (f g : Sentence H .unit .unit) :
    R.closedCell (.comp f g) =
      whiskerRightIso (R.closedCell f) _ ≪≫ whiskerLeftIso _ (R.closedCell g) ≪≫
        (Layers.evalAppend obj layerHom (R.layers f []) (R.layers g [])).symm := by
  change BicatSquare.endsCell unitorsInverseIso (BicatSquare.paste
    (rightUnitorNat (f.eval obj hom ≫ g.eval obj hom))
    (BicatSquare.changeSides (compTensorRight (f.eval obj hom) (g.eval obj hom) (nest obj []))
      (Layers.evalAppend obj layerHom (R.layers f []) (R.layers g [])).symm
      (BicatSquare.comp (R.square f []) (R.square g [])))) = _
  rw [SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_comp',
    BicatSquare.paste_changeSides, BicatSquare.comp_paste, BicatSquare.endsCell_changeSides,
    BicatSquare.endsCell_comp]
  simp [closedCell, Iso.trans_assoc]

/-- The isomorphism of the identity sentence is the identity. -/
theorem closedCell_id : R.closedCell (.id .unit) = Iso.refl (𝟙 (unit : B)) := by
  change BicatSquare.endsCell unitorsInverseIso (BicatSquare.paste
    (rightUnitorNat (𝟙 (unit : B)))
    (BicatSquare.changeSides (tensorId (unit : B) (nest obj [])).symm (Iso.refl _)
      (BicatSquare.idSides (leftUnitor (unit : B)).hom))) = _
  rw [SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_id',
    BicatSquare.paste_changeSides, BicatSquare.changeSides_refl, BicatSquare.paste_idSides,
    BicatSquare.endsCell_idSides]

end SymmetricMonoidalComputad.LayerReading

end Canon
