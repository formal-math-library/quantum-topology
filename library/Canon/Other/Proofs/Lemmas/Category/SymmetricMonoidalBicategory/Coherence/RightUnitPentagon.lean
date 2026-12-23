import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.RightUnitMatched
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Exchange

/-!
# The pentagonator with a unit in the last place

Cells between associators and unitors are matched with identifications of empty paths, so two
composites of them between the same sentences are equal. So the pentagonator with a unit in the
last place is the naturality of the associator at a right unitor, through the right unit 2-cells:
the equation (SM2.iv).

## Main results

* `LayerReading.IsMatched.cell_unique`: cells matched with identifications are determined by
  their sentences.
* `isCompatible_pentagonator_rightUnit`: the equation (SM2.iv).
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad

universe w v u t g

namespace SymmetricMonoidalBicategoryData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  {O : Type t} {obj : O → M} {G : List O → List O → Type g}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}

/-- The 2-cells which identify equal paths. -/
def IsIdentification {L L' : List O} {p q : Layers G L L'}
    (m : p.eval obj hom ≅ q.eval obj hom) : Prop :=
  ∃ e : p = q, m = eqToIso (congrArg (Layers.eval obj hom) e)

/-- The identifications form a congruence. -/
theorem isLayerCongruence_isIdentification :
    IsLayerCongruence (obj := obj) (hom := hom) (fun m => IsIdentification m) where
  refl _ := ⟨rfl, rfl⟩
  symm := by rintro L L' p q _ ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩
  trans := by rintro L L' p q r _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩
  prepend f := by rintro p q _ ⟨rfl, rfl⟩; exact ⟨rfl, by ext; simp⟩
  append r := by rintro ⟨rfl, rfl⟩; exact ⟨rfl, by ext; simp⟩
  lift x := by
    rintro L L' p q _ ⟨rfl, rfl⟩
    exact ⟨rfl, by simp [tensorIso_refl]⟩

end SymmetricMonoidalBicategoryData

namespace SymmetricMonoidalComputad.LayerReading

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {R : LayerReading obj hom G layerHom}

/-- Cells matched with identifications are determined by their sentences. -/
theorem IsMatched.cell_unique {x y : Word O} {f g : Sentence H x y}
    {η η' : f.eval obj hom ≅ g.eval obj hom}
    (h : R.IsMatched (fun m => IsIdentification m) η)
    (h' : R.IsMatched (fun m => IsIdentification m) η') : η = η' := by
  obtain ⟨m, ⟨e, rfl⟩, hm⟩ := h []
  obtain ⟨m', ⟨e', rfl⟩, hm'⟩ := h' []
  exact Iso.ext (Matches.cell_eq hm hm')

variable (B) in
/-- A reading of the sentences without generators, in which a braiding is a single layer. -/
def ofStructure : LayerReading (id : B → B) (H := fun _ _ => PEmpty) (fun h => h.elim)
    (fun L L' => nest id L ⟶ nest id L') (fun f => f) where
  gen h := h.elim
  genSquare h := h.elim
  braid a b l := .cons (.of ((Word.tensor a b).readingInv id l ≫
    tensorHom (braiding (a.eval id) (b.eval id)) (𝟙 (nest id l)) ≫
      (Word.tensor b a).reading id l)) (.nil _)
  braidSquare a b l :=
    (λ_ _).symm ≪≫ whiskerRightIso ((Word.tensor a b).readingInverse id l).unit _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (ρ_ _).symm

end SymmetricMonoidalComputad.LayerReading

namespace SymmetricMonoidalBicategoryData

open SymmetricMonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A right unitor past the bracketing of three factors and a unit is one in the last factor. -/
def chartTripleRightUnit (a b c : M) :
    (rightUnitor (tensorObj a (tensorObj b c))).hom ≫ chartTriple a b c unit ≅
      tensorHom (𝟙 a) (tensorHom (𝟙 b) (rightUnitor c).hom) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (rightUnit a (tensorObj b c)).symm _ ≪≫
    compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (rightUnit b c).symm

open SymmetricMonoidalComputad SymmetricMonoidalComputad.LayerReading in
/-- The pentagonator with a unit in the last place, behind the right unitors, is the square of the
associator at a right unitor: the equation (SM2.iv). -/
theorem isCompatible_pentagonator_rightUnit (a b c : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (rightUnitorNat (associator a b c).hom)
        (pentagonator a b c unit : BicatSquare (associator (tensorObj a b) c unit).hom
          (chartTriple a b c unit) (tensorHom (associator a b c).hom (𝟙 unit))
          (associator a b (tensorObj c unit)).hom))
      (associatorNatThird a b (rightUnitor c).hom).symm
      (rightUnit (tensorObj a b) c).symm (chartTripleRightUnit a b c) := by
  have h : IsLayerCongruence (obj := (id : M → M)) (hom := fun f => f)
      (fun m => IsIdentification m) := isLayerCongruence_isIdentification
  let A : Word M := .of a
  let B : Word M := .of b
  let C : Word M := .of c
  let R := ofStructure M
  have hu := fun x y : Word M => (isMatched_rightUnit (R := R) h x y).symm h
  have hc : R.IsMatched _ _ :=
    (((isMatched_tensorComp (R := R) h (f := .id A) (f' := .id A)
        (.rightUnitor (.tensor B C)) (.assoc B C .unit) (slides_id h A)).symm h).trans h
      ((isMatched_idComp (R := R) h (.id A)).tensor h (IsMatched.refl (R := R) h
        (.comp (.rightUnitor (.tensor B C)) (.assoc B C .unit)))))
  have hE : R.IsMatched _ _ :=
    ((isMatched_compAssoc (R := R) h (.rightUnitor (.tensor A (.tensor B C)))
        (.assoc A (.tensor B C) .unit) (.tensor (.id A) (.assoc B C .unit))).symm h).trans h
      (((hu A (.tensor B C)).whiskerRight h (.tensor (.id A) (.assoc B C .unit))).trans h
        (hc.trans h ((IsMatched.refl (R := R) h (.id A)).tensor h (hu B C))))
  have hT : R.IsMatched _ _ :=
    ((((isMatched_tensorId (R := R) h A B).symm h).tensor h
        (IsMatched.refl h (.rightUnitor C))).whiskerRight h (.assoc A B (.tensor C .unit))).trans h
      (isMatched_assocNat (R := R) h (.id A) (.id B) (.rightUnitor C))
  have hs : R.IsMatched _ _ :=
    ((isMatched_compAssoc (R := R) h (.assoc A B C) (.rightUnitor (.tensor A (.tensor B C)))
        (.comp (.assoc A (.tensor B C) .unit) (.tensor (.id A) (.assoc B C .unit)))).symm h).trans h
      (((isMatched_rightUnitorNat (R := R) h (.assoc A B C)).whiskerRight h _).trans h
        ((isMatched_compAssoc (R := R) h _ _ _).trans h
          (((isMatched_pentagonator (R := R) h A B C .unit).whiskerLeft h _).trans h
            ((isMatched_compAssoc (R := R) h (.rightUnitor (.tensor (.tensor A B) C))
              (.assoc (.tensor A B) C .unit) (.assoc A B (.tensor C .unit))).symm h))))
  have key := congrArg Iso.hom
    ((IsMatched.whiskerLeft h (.assoc A B C) hE).trans h (hT.symm h) |>.cell_unique
      (hs.trans h ((hu (.tensor A B) C).whiskerRight h (.assoc A B (.tensor C .unit)))))
  exact key

end SymmetricMonoidalBicategoryData

end Canon
