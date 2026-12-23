import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.Splits

/-!
# The hexagonators are matched

The equation (SM4) contains one hexagonator `R` with a product in the first place; its other cells
are hexagonators with the factors there, hexagonators `S` and monoidal cells. So by induction on
the first word `R` is matched at all words.

## Main results

* `isMatchedClass_hexagonatorForward`.
-/

namespace Canon.SymmetricMonoidalComputad.LayerReading

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
open SymmetricMonoidalPresentation

universe w v u t

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {Q : SymmetricMonoidalPresentation.{t}} {I : Q.Model B} {G : List Q.Obj → List Q.Obj → Type t}
  {layerHom : ∀ {L L' : List Q.Obj}, G L L' → (nest I.obj L ⟶ nest I.obj L')}
  {P : ∀ {L L' : List Q.Obj} {p q : Layers G L L'},
    (p.eval I.obj layerHom ≅ q.eval I.obj layerHom) → Prop}
  {gen : ∀ {a b : Word Q.Obj}, Q.Hom a b → ∀ l : List Q.Obj, Layers G (a.flatten l) (b.flatten l)}
  {genSquare : ∀ {a b : Word Q.Obj} (h : Q.Hom a b) (l : List Q.Obj),
      BicatSquare (a.reading I.obj l) (b.reading I.obj l) (tensorHom (I.hom h) (𝟙 (nest I.obj l)))
        ((gen h l).eval I.obj layerHom)}
  [hR : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsSlidingReading P]

include hR

set_option synthInstance.maxHeartbeats 2000000 in
-- The cells of the long pasting (SM4) are found matched by instance search.
set_option synthInstance.maxSize 100000 in
set_option maxHeartbeats 4000000 in
/-- The hexagonator `R` with a product in the first place is matched when those of the factors
are. -/
theorem isMatchedClass_hexagonatorForward_tensor (a b c d : ModelWords I)
    (ha : ∀ c' d', (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (hexagonatorForward a c' d').hom)
    (hb : ∀ c' d', (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (hexagonatorForward b c' d').hom) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (hexagonatorForward (tensorObj a b) c d).hom := by
  have := ha c d
  have := hb c d
  have h := SymmetricMonoidalBicategory.sm4 a b c d
  simp only [SM4, bicategoricalComp, bicategoricalIsoComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Category.assoc, Category.id_comp] at h
  replace h := (congrArg (fun η => (LayerReading.ofGenerators
      (obj := I.obj) gen genSquare).IsMatchedClass P η) h).mpr inferInstance
  replace h := IsMatchedClass.of_comp_left (by infer_instance) h
  replace h := IsMatchedClass.of_comp_right (by infer_instance) h
  replace h := IsMatchedClass.of_whiskerLeft (hasMatchedInverse_associatorInv _ _ _) h
  replace h := IsMatchedClass.of_whiskerLeft
    ((hasMatchedInverse_associatorInv _ _ _).tensor (hasMatchedInverse_id _)) h
  exact h.inverse (hexagonatorForward (tensorObj a b) c d).inv_hom_id

/-- The hexagonator `R` is matched. -/
instance isMatchedClass_hexagonatorForward : ∀ a b c : ModelWords I,
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (hexagonatorForward a b c).hom
  | ⟨w⟩, b, c => by
    induction w generalizing b c with
    | unit => exact isMatchedClass_hexagonatorForward_unit b c
    | of x => exact isMatchedClass_hexagonatorForward_letter x b c
    | tensor p q hp hq =>
      exact isMatchedClass_hexagonatorForward_tensor (⟨p⟩ : ModelWords I) ⟨q⟩ b c hp hq

end Canon.SymmetricMonoidalComputad.LayerReading
