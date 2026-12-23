import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Homomorphism
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Pasting

/-!
# Homomorphisms read on the coherence cells alone

The presentation with the generating objects and 1-morphisms of `P`, no generating 2-morphisms
and no relations maps to `P.Free` by reading its paragraphs among all paragraphs of `P`. A
homomorphism out of `P.Free` composes with this inclusion to a homomorphism with the same values
and the same comparison cells.
-/

universe w v t u u'

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad

variable {P : SymmetricMonoidalPresentation.{u}}

variable (P) in
/-- The presentation with the generating objects and 1-morphisms of `P` alone. -/
@[reducible]
def coherencePresentation : SymmetricMonoidalPresentation.{u} where
  toSymmetricMonoidalComputad := restrictComputad (P := P) fun _ _ _ _ _ ↦ False
  Rel _ _ := False

/-- A model of `P` is a model of its objects and 1-morphisms. -/
def coherenceModel {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
    (I : P.Model M) : (coherencePresentation P).Model M where
  toInterpretation := restrictInterpretation I
  rel h := h.elim

/-- A word on the generators, as an object of `P.Free`. -/
abbrev includeObj (a : (coherencePresentation P).Free) : P.Free := Free.mk a.word

/-- A sentence on the generators, as a 1-morphism of `P.Free`. -/
abbrev includeHom {a b : (coherencePresentation P).Free} (f : a ⟶ b) :
    includeObj a ⟶ includeObj b :=
  f

/-- A class of coherence paragraphs, read in `P.Free`. -/
def includeHom₂ {a b : (coherencePresentation P).Free} {f g : a ⟶ b} (η : f ⟶ g) :
    includeHom f ⟶ includeHom g :=
  Quotient.lift (fun θ ↦ cellMk (P := P) (includeParagraph θ))
    (fun θ θ' h ↦ cell_eq fun _ _ _ I ↦ (eval₂_includeParagraph I θ).trans
      (Eq.trans (eval_eq h (coherenceModel I)) (eval₂_includeParagraph I θ').symm)) η

variable {C : Type u'} [Bicategory.{w, v} C] [SymmetricMonoidalBicategory C]

set_option maxHeartbeats 1000000 in
-- Each law is read through the inclusion of the structure cells.
/-- A pseudofunctor out of `P.Free`, read on the coherence cells alone. -/
abbrev includePseudofunctor (H : P.Free ⥤ᵖ C) : (coherencePresentation P).Free ⥤ᵖ C where
  obj a := H.obj (includeObj a)
  map f := H.map (includeHom f)
  map₂ η := H.map₂ (includeHom₂ η)
  map₂_id _ := H.map₂_id _
  map₂_comp {_ _ f g h} η θ := Quotient.inductionOn₂ η θ fun x y ↦
    H.map₂_comp (includeHom₂ (f := f) (g := g) (Quotient.mk _ x))
      (includeHom₂ (f := g) (g := h) (Quotient.mk _ y))
  mapId a := H.mapId (includeObj a)
  mapComp f g := H.mapComp (includeHom f) (includeHom g)
  map₂_whisker_left f g h η :=
    Quotient.inductionOn η fun θ ↦
      H.map₂_whisker_left (includeHom f) (includeHom₂ (f := g) (g := h) (Quotient.mk _ θ))
  map₂_whisker_right {_ _ _ f g} η h :=
    Quotient.inductionOn η fun θ ↦
      H.map₂_whisker_right (includeHom₂ (f := f) (g := g) (Quotient.mk _ θ)) (includeHom h)
  map₂_associator f g h :=
    H.map₂_associator (includeHom f) (includeHom g) (includeHom h)
  map₂_left_unitor f := H.map₂_left_unitor (includeHom f)
  map₂_right_unitor f := H.map₂_right_unitor (includeHom f)

set_option maxHeartbeats 4000000 in
-- Each law is read through the inclusion of the structure cells.
/-- Homomorphism data out of `P.Free`, read on the coherence cells alone. -/
abbrev includeData (H : SymmetricMonoidalHomomorphismData P.Free C) :
    SymmetricMonoidalHomomorphismData (coherencePresentation P).Free C where
  toPseudofunctor := includePseudofunctor H.toPseudofunctor
  tensorComparison a b := H.tensorComparison (includeObj a) (includeObj b)
  tensorComparisonNat f g := H.tensorComparisonNat (includeHom f) (includeHom g)
  unitComparison := H.unitComparison
  associativityCell a b c :=
    H.associativityCell (includeObj a) (includeObj b) (includeObj c)
  leftUnitCell a := H.leftUnitCell (includeObj a)
  rightUnitCell a := H.rightUnitCell (includeObj a)
  braidingCell a b := H.braidingCell (includeObj a) (includeObj b)
  tensorComparisonNat_natural {_ _ _ _ f f₁ g g₁} η θ :=
    Quotient.inductionOn₂ η θ fun x y ↦ H.tensorComparisonNat_natural
      (includeHom₂ (f := f) (g := f₁) (Quotient.mk _ x))
      (includeHom₂ (f := g) (g := g₁) (Quotient.mk _ y))
  tensorComparisonNat_id a b := H.tensorComparisonNat_id (includeObj a) (includeObj b)
  tensorComparisonNat_comp f f' g g' := H.tensorComparisonNat_comp (includeHom f)
    (includeHom f') (includeHom g) (includeHom g')
  associativityCell_natural f g h :=
    H.associativityCell_natural (includeHom f) (includeHom g) (includeHom h)
  leftUnitCell_natural f := H.leftUnitCell_natural (includeHom f)
  rightUnitCell_natural f := H.rightUnitCell_natural (includeHom f)
  braidingCell_natural f g := H.braidingCell_natural (includeHom f) (includeHom g)

set_option maxHeartbeats 4000000 in
-- Each equation is read through the inclusion of the structure cells.
/-- A homomorphism out of `P.Free`, read on the coherence cells alone. -/
abbrev includeHomomorphism (H : SymmetricMonoidalHomomorphism P.Free C) :
    SymmetricMonoidalHomomorphism (coherencePresentation P).Free C where
  toSymmetricMonoidalHomomorphismData := includeData H.toSymmetricMonoidalHomomorphismData
  hta1 a b c d :=
    H.hta1 (includeObj a) (includeObj b) (includeObj c) (includeObj d)
  hta2 a b := H.hta2 (includeObj a) (includeObj b)
  bha1 a b c := H.bha1 (includeObj a) (includeObj b) (includeObj c)
  bha2 a b c := H.bha2 (includeObj a) (includeObj b) (includeObj c)
  sha1 a b := H.sha1 (includeObj a) (includeObj b)

end Canon.SymmetricMonoidalPresentation.Free
