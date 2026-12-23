/-
The values of coherence paragraphs in the bordism bicategory are classes of diffeomorphisms.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Calculus
import Canon.CategoryTheory.Bicategory.Monoidal.Paragraph
import Canon.Lemmas.Bordism.CellLaws

/-!
# Coherence paragraphs as mapping cylinders

In the oriented bordism bicategory of surfaces every structure 2-cell is the class of the mapping
cylinder of an isomorphism of bordisms, and these classes are closed under the two compositions,
inverses and disjoint union.  So the value of a paragraph without generating 2-cells is one of
them, whatever the values of the generators are.

## Main definitions

* `IsDiffeoClass c`: the class `c` is that of the mapping cylinder of an isomorphism.

## Main results

* `isDiffeoClass_evalSymbol₂`: the values of the structure symbols.
* `exists_evalParagraph_eq_ofDiffeo`: the values of coherence paragraphs.
-/

universe u

open CategoryTheory Bicategory BordismB
open BordismB.BordismBicat (monoidalCells)
open BordismPresentation.Generation (valueBordism exists_collarDiffeo_of_isMappingCylinder)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

/-- The class is that of the mapping cylinder of an isomorphism of bordisms. -/
def IsDiffeoClass {X Y : (BordismBicat 1).carrier} {f g : X ⟶ Y} (c : f ⟶ g) : Prop :=
  ∃ q : CollarDiffeo (M := X.as) (N := Y.as) f g, c = Class.ofDiffeo q

namespace IsDiffeoClass

variable {X Y Z : (BordismBicat 1).carrier}

/-- The identity is one. -/
theorem id (f : X ⟶ Y) : IsDiffeoClass (𝟙 f) :=
  ⟨CollarDiffeo.refl _, (Class.ofDiffeo_refl _).symm⟩

/-- Vertical composites are composites of isomorphisms. -/
theorem comp {f g h : X ⟶ Y} {c : f ⟶ g} {d : g ⟶ h} (hc : IsDiffeoClass c)
    (hd : IsDiffeoClass d) : IsDiffeoClass (c ≫ d) := by
  obtain ⟨p, rfl⟩ := hc
  obtain ⟨q, rfl⟩ := hd
  exact ⟨p.trans q, Class.vcomp_ofDiffeo p q⟩

/-- Inverses are given by inverse isomorphisms. -/
theorem iso_inv {f g : X ⟶ Y} (e : f ≅ g) (h : IsDiffeoClass e.hom) : IsDiffeoClass e.inv :=
  let ⟨q, hq⟩ := h
  ⟨q.symm, Iso.inv_ext ((congrArg (Class.vcomp · (Class.ofDiffeo q.symm)) hq).trans
    (Class.vcomp_ofDiffeo_symm q))⟩

/-- A mapping cylinder is one. -/
theorem of_isMappingCylinder {f g : X ⟶ Y} {c : f ⟶ g}
    {Θ : BordismB.carrier (M := X.as) (N := Y.as) f → BordismB.carrier (M := X.as) (N := Y.as) g}
    (h : Class.IsMappingCylinder (M := X.as) (N := Y.as) c Θ) : IsDiffeoClass c :=
  let ⟨q, hq, _⟩ := exists_collarDiffeo_of_isMappingCylinder h
  ⟨q, hq⟩

/-- A class which follows lines is one. -/
theorem of_isLineClass {f g : X ⟶ Y} {c : f ⟶ g}
    {L : BordismB.carrier (M := X.as) (N := Y.as) f → X.as.carrier ⊕ Y.as.carrier → Prop}
    {L' : BordismB.carrier (M := X.as) (N := Y.as) g → X.as.carrier ⊕ Y.as.carrier → Prop}
    (h : Class.IsLineClass (M := X.as) (N := Y.as) L L' c) : IsDiffeoClass c :=
  let ⟨_, hc, _⟩ := h
  of_isMappingCylinder hc

/-- Horizontal composites are gluings of isomorphisms. -/
theorem hcomp {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {c : f ⟶ f'} {d : g ⟶ g'} (hc : IsDiffeoClass c)
    (hd : IsDiffeoClass d) : IsDiffeoClass (c ▷ g ≫ f' ◁ d) := by
  obtain ⟨p, rfl⟩ := hc
  obtain ⟨q, rfl⟩ := hd
  exact ⟨glueDiffeo p q, (Oriented.CobBicat.whiskerRight_comp_whiskerLeft_eq _ _).trans
    (Class.hglue_ofDiffeo p q)⟩

/-- Whiskering by a bordism before. -/
theorem whiskerLeft (f : X ⟶ Y) {g g' : Y ⟶ Z} {d : g ⟶ g'} (hd : IsDiffeoClass d) :
    IsDiffeoClass (f ◁ d) := by
  simpa using (IsDiffeoClass.id f).hcomp hd

/-- Whiskering by a bordism after. -/
theorem whiskerRight {f f' : X ⟶ Y} {c : f ⟶ f'} (hc : IsDiffeoClass c) (g : Y ⟶ Z) :
    IsDiffeoClass (c ▷ g) := by
  simpa using hc.hcomp (IsDiffeoClass.id g)

/-- Disjoint unions are sums of isomorphisms. -/
theorem tensor {X' Y' : (BordismBicat 1).carrier} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} {c : f ⟶ g}
    {d : f' ⟶ g'} (hc : IsDiffeoClass c) (hd : IsDiffeoClass d) :
    IsDiffeoClass (tensorMap₂ (BordismBicat 1).monoidal.tensor c d) := by
  obtain ⟨p, rfl⟩ := hc
  obtain ⟨q, rfl⟩ := hd
  exact ⟨p.sum q, Class.sum_ofDiffeo p q⟩

open Oriented.CobBicat in
/-- The cell of an isomorphism of relabelled bordisms is one. -/
theorem cell {X X' Y Y' : Oriented.CobBicat 1} (φ : Tight X X') (ψ : Tight Y Y') {f : X ⟶ Y}
    {g : X' ⟶ Y'} (p : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ)) :
    IsDiffeoClass (X := X) (Y := Y') (Oriented.CobBicat.cell φ ψ p).hom :=
  have h₁ : IsDiffeoClass (X := X) (Y := Y') (outUnit ψ f).hom := ⟨_, rfl⟩
  have h₂ : IsDiffeoClass (X := X) (Y := X') (companionCylinder φ).hom := ⟨_, rfl⟩
  have h₃ : IsDiffeoClass (X := X) (Y := Y') (mapCyl (X := X) (Y := Y') p).hom := ⟨p, rfl⟩
  h₁.comp (h₃.comp
    (iso_inv (inUnit φ g) ((h₂.whiskerRight g).comp ⟨_, rfl⟩)))

end IsDiffeoClass

variable {G₀ : Type u} {o : G₀ → (BordismBicat 1).carrier}

section Structure

open IsDiffeoClass

variable {X Y Z W : (BordismBicat 1).carrier}

/-- The associator of the composition. -/
theorem isDiffeoClass_associator (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    IsDiffeoClass (α_ f g h).hom :=
  let ⟨_, hΘ, _⟩ := (monoidalCells 1).associator f g h
  of_isMappingCylinder hΘ

/-- The left unitor of the composition. -/
theorem isDiffeoClass_leftUnitor (f : X ⟶ Y) : IsDiffeoClass (λ_ f).hom :=
  let ⟨_, hΘ, _⟩ := (monoidalCells 1).leftUnitor f
  of_isMappingCylinder hΘ

/-- The right unitor of the composition. -/
theorem isDiffeoClass_rightUnitor (f : X ⟶ Y) : IsDiffeoClass (ρ_ f).hom :=
  let ⟨_, hΘ, _⟩ := (monoidalCells 1).rightUnitor f
  of_isMappingCylinder hΘ

/-- The interchange of disjoint union and composition. -/
theorem isDiffeoClass_mapComp {A A' A'' : (BordismBicat 1).carrier} (f : A ⟶ A') (f' : A' ⟶ A'')
    (g : X ⟶ Y) (g' : Y ⟶ Z) :
    IsDiffeoClass ((BordismBicat 1).monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom :=
  let ⟨_, hΘ, _⟩ := (monoidalCells 1).tensorComp f f' g g'
  of_isMappingCylinder hΘ

/-- The unit of a structure equivalence. -/
theorem isDiffeoClass_symbolUnit {a b : FreeMonoidalCategory G₀}
    (x : BinaryWord₁.Symbol G₀ a b) :
    IsDiffeoClass
      ((BordismBicat 1).evalSymbolUnit o (fun _ => 𝟙 _) (fun _ => Iso.refl _) x).hom := by
  cases x with
  | id a => exact (IsDiffeoClass.id _).comp (iso_inv _ (isDiffeoClass_leftUnitor _))
  | assoc a b c => exact of_isLineClass ((monoidalCells 1).assocUnit _ _ _).1
  | leftUnitor a => exact of_isLineClass ((monoidalCells 1).leftUnitorUnit _).1
  | rightUnitor a =>
    exact iso_inv ((BordismBicat 1).monoidal.tensorUnit.rightUnitor.counitAppIso _)
      (of_isLineClass ((monoidalCells 1).rightUnitorUnit _).2)
  | braid a b => exact of_isLineClass ((monoidalCells 1).braidingUnit _ _).1

/-- The counit of a structure equivalence. -/
theorem isDiffeoClass_symbolCounit {a b : FreeMonoidalCategory G₀}
    (x : BinaryWord₁.Symbol G₀ a b) :
    IsDiffeoClass
      ((BordismBicat 1).evalSymbolCounit o (fun _ => 𝟙 _) (fun _ => Iso.refl _) x).hom := by
  cases x with
  | id a => exact (isDiffeoClass_rightUnitor _).comp (IsDiffeoClass.id _)
  | assoc a b c => exact of_isLineClass ((monoidalCells 1).assocUnit _ _ _).2
  | leftUnitor a => exact of_isLineClass ((monoidalCells 1).leftUnitorUnit _).2
  | rightUnitor a =>
    exact iso_inv ((BordismBicat 1).monoidal.tensorUnit.rightUnitor.unitAppIso _)
      (of_isLineClass ((monoidalCells 1).rightUnitorUnit _).1)
  | braid a b => exact of_isLineClass ((monoidalCells 1).braidingUnit _ _).2

/-- The middle 2-unitor, in the form of the presentation. -/
theorem isDiffeoClass_middleUnitorIso (A B : (BordismBicat 1).carrier) :
    IsDiffeoClass ((BordismBicat 1).middleUnitorIso A B).hom :=
  ((of_isLineClass ((monoidalCells 1).twoUnitors A B).2.1).whiskerLeft _).comp
    ((iso_inv _ (isDiffeoClass_mapComp _ _ _ _)).comp
      (((of_isLineClass ((monoidalCells 1).rightUnitorUnit _).2).tensor
          (isDiffeoClass_leftUnitor _)).comp
        (of_isLineClass ((monoidalCells 1).tensorId _ _))))

/-- The right 2-unitor, in the form of the presentation. -/
theorem isDiffeoClass_rightUnitorIso₂ (A B : (BordismBicat 1).carrier) :
    IsDiffeoClass ((BordismBicat 1).rightUnitorIso₂ A B).hom := by
  let N := BordismBicat 1
  have h₁ : IsDiffeoClass (N.monoidal.tensorUnit.rightUnitor.counitAppIso
      (N.monoidal.tensorObj A B)).inv :=
    iso_inv _ (of_isLineClass ((monoidalCells 1).rightUnitorUnit _).2)
  have h₂ : IsDiffeoClass (N.monoidal.twoUnitors.rightApp A B).inv :=
    iso_inv (N.monoidal.twoUnitors.rho A B).symm
      (of_isLineClass ((monoidalCells 1).twoUnitors A B).2.2)
  have h₃ : IsDiffeoClass (N.monoidal.tensorUnit.rightUnitor.unitAppIso B).inv :=
    iso_inv _ (of_isLineClass ((monoidalCells 1).rightUnitorUnit _).1)
  exact (iso_inv _ (isDiffeoClass_leftUnitor _)).comp ((h₁.whiskerRight _).comp
    (((h₂.whiskerLeft _).whiskerRight _).comp ((isDiffeoClass_associator _ _ _).comp
      (((isDiffeoClass_associator _ _ _).comp
        ((((iso_inv _ (isDiffeoClass_mapComp _ _ _ _)).comp
          (((isDiffeoClass_leftUnitor _).tensor h₃).comp
            (of_isLineClass ((monoidalCells 1).tensorId _ _)))).whiskerLeft _).comp
          (isDiffeoClass_rightUnitor _))).whiskerLeft _))))

end Structure

open IsDiffeoClass in
/-- The value of every structure symbol is the class of an isomorphism. -/
theorem isDiffeoClass_evalSymbol₂
    {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
    {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
      ((BordismBicat 1).evalWord o a ⟶ (BordismBicat 1).evalWord o b)}
    {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) :
    IsDiffeoClass ((BordismBicat 1).evalSymbol₂ o m x).hom := by
  cases x with
  | id => exact IsDiffeoClass.id _
  | assocComp f f' f'' => exact iso_inv _ (isDiffeoClass_associator _ _ _)
  | rightUnitComp f => exact isDiffeoClass_leftUnitor _
  | leftUnitComp f => exact isDiffeoClass_rightUnitor _
  | unit x => exact isDiffeoClass_symbolUnit x
  | counit x => exact isDiffeoClass_symbolCounit x
  | tensorator f g f' g' => exact iso_inv _ (isDiffeoClass_mapComp _ _ _ _)
  | tensorUnit a a' => exact iso_inv _ (of_isLineClass ((monoidalCells 1).tensorId _ _))
  | assocNat f g h =>
    obtain ⟨⟨_, hΘ, _⟩, -⟩ := (monoidalCells 1).assocNat ((BordismBicat 1).evalSentence o m f)
      ((BordismBicat 1).evalSentence o m g) ((BordismBicat 1).evalSentence o m h)
    exact iso_inv _ (of_isMappingCylinder hΘ)
  | leftUnitNat f =>
    obtain ⟨⟨_, hΘ, _⟩, -⟩ := (monoidalCells 1).leftUnitorNat ((BordismBicat 1).evalSentence o m f)
    exact iso_inv _ (of_isMappingCylinder hΘ)
  | rightUnitNat f =>
    exact iso_inv ((BordismBicat 1).monoidal.tensorUnit.rightUnitor.inv.naturality _)
      (IsDiffeoClass.cell _ _ _)
  | braidNat f g =>
    obtain ⟨⟨_, hΘ, _⟩, -⟩ := (monoidalCells 1).braidingNat ((BordismBicat 1).evalSentence o m f)
      ((BordismBicat 1).evalSentence o m g)
    exact iso_inv _ (of_isMappingCylinder hΘ)
  | pentagonator a b c d => exact of_isLineClass ((monoidalCells 1).pentagonator _ _ _ _)
  | middleUnitor a b => exact isDiffeoClass_middleUnitorIso _ _
  | leftUnitor₂ a b =>
    exact iso_inv ((BordismBicat 1).monoidal.twoUnitors.lambda _ _).symm
      (of_isLineClass ((monoidalCells 1).twoUnitors _ _).1)
  | rightUnitor₂ a b => exact isDiffeoClass_rightUnitorIso₂ _ _
  | hexR a b c => exact of_isLineClass ((monoidalCells 1).hexagonators _ _ _).1
  | hexS a b c => exact of_isLineClass ((monoidalCells 1).hexagonators _ _ _).2
  | syllepsis a b =>
    exact iso_inv _ (((of_isLineClass ((monoidalCells 1).syllepsis _ _)).whiskerRight _).comp
      (of_isLineClass ((monoidalCells 1).braidingUnit _ _).2))

variable {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat 1).evalWord o a ⟶ (BordismBicat 1).evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence o m f ⟶ (BordismBicat 1).evalSentence o m g))

mutual

/-- The value of a coherence paragraph is the class of an isomorphism. -/
theorem isDiffeoClass_evalParagraph : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g), p.IsCoherence →
      IsDiffeoClass ((BordismBicat 1).evalParagraph o m t p)
  | _, _, _, _, .single x, h => isDiffeoClass_evalAtom x h
  | _, _, _, _, .cons x p, h =>
    (isDiffeoClass_evalParagraph p h.2).comp (isDiffeoClass_evalAtom x h.1)

/-- The value of an atom without generating 2-cell is the class of an isomorphism. -/
theorem isDiffeoClass_evalAtom : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (x : Paragraph.Atom G₂ f g),
      (Paragraph.single x).IsCoherence →
      IsDiffeoClass ((BordismBicat 1).evalParagraph o m t (.single x))
  | _, _, _, _, .word (.gen _), h => False.elim h
  | _, _, _, _, .word (.sym x), _ => isDiffeoClass_evalSymbol₂ x
  | _, _, _, _, .word (.symInv x), _ => (isDiffeoClass_evalSymbol₂ x).iso_inv
  | _, _, _, _, .hcomp p p', h =>
    (isDiffeoClass_evalParagraph p' h.2).hcomp (isDiffeoClass_evalParagraph p h.1)
  | _, _, _, _, .tensor p p', h =>
    (isDiffeoClass_evalParagraph p h.1).tensor (isDiffeoClass_evalParagraph p' h.2)

end

/-- **The value of a coherence paragraph is the class of the mapping cylinder of an isomorphism
of the values of its sentences.** -/
theorem exists_evalParagraph_eq_ofDiffeo {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g) (h : p.IsCoherence) :
    ∃ q : CollarDiffeo (valueBordism o m f) (valueBordism o m g),
      (BordismBicat 1).evalParagraph o m t p = Class.ofDiffeo q :=
  isDiffeoClass_evalParagraph t p h

end ShortProofs.TuraevViroExtended.Pieces
