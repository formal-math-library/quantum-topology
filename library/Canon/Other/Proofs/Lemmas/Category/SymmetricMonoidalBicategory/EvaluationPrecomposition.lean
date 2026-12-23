import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.FunctorBicategory
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FreeEvaluation

/-!
# Precomposition with evaluation in a model

For a model `I` of a presentation `P` in `M`, evaluation `P.Free → M` respects the whole structure
strictly. So a symmetric monoidal homomorphism out of `M`, and every transformation and
modification between such homomorphisms, restricts along evaluation by evaluating its indices:
this is a pseudofunctor from the homomorphisms out of `M` to those out of `P.Free`.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u t v w t' v' w'

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData

section Identities

variable {C : Type t'} [Bicategory.{w', v'} C]

/-- A 2-cell commutes with identities whiskered on. -/
theorem comp_id₂_comm {a a' b b' : C} {u : a ⟶ a'} {y : a' ⟶ b'} {x : a ⟶ b} {v : b ⟶ b'}
    (N : u ≫ y ⟶ x ≫ v) : u ◁ 𝟙 y ≫ N = N ≫ 𝟙 x ▷ v := by
  simp

/-- A whiskered identity in front of a 2-cell is omitted. -/
theorem comp_whiskerLeft_id₂ {a b c : C} {e : a ⟶ b} {h : b ⟶ c} {k : a ⟶ c}
    (N : e ≫ h ⟶ k) : N = e ◁ 𝟙 h ≫ N := by
  simp

/-- Identities around a 2-cell are omitted. -/
theorem id_conj_eq {a b : C} {f g : a ⟶ b} (x : f ⟶ g) : x = 𝟙 f ≫ x ≫ 𝟙 g := by
  simp

/-- Identities around an associator are omitted. -/
theorem associator_conj_id {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom = 𝟙 _ ≫ 𝟙 (f ≫ g) ▷ h ≫ (α_ f g h).hom ≫ f ◁ 𝟙 (g ≫ h) ≫ 𝟙 _ := by
  simp

/-- Identities around a left unitor are omitted. -/
theorem leftUnitor_conj_id {a b : C} (f : a ⟶ b) :
    (λ_ f).hom = 𝟙 _ ≫ 𝟙 (𝟙 a) ▷ f ≫ (λ_ f).hom := by
  simp

/-- Identities around a right unitor are omitted. -/
theorem rightUnitor_conj_id {a b : C} (f : a ⟶ b) :
    (ρ_ f).hom = 𝟙 _ ≫ f ◁ 𝟙 (𝟙 b) ≫ (ρ_ f).hom := by
  simp

variable [SymmetricMonoidalBicategory C]

/-- A square on a tensor product commutes with identities whiskered on. -/
theorem comp_tensorHom₂_id_comm {a a' b b' c d : C} {x : a ⟶ a'} {y : b ⟶ b'}
    {e : tensorObj a b ⟶ c} {h : c ⟶ d} {e' : tensorObj a' b' ⟶ d}
    (N : tensorHom x y ≫ e' ⟶ e ≫ h) : N ≫ e ◁ 𝟙 h = tensorHom₂ (𝟙 x) (𝟙 y) ▷ e' ≫ N := by
  rw [show tensorHom₂ (𝟙 x) (𝟙 y) = 𝟙 (tensorHom x y) from tensor.map₂_id _]
  simp

end Identities

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] (I : P.Model M) {C : Type t'} [Bicategory.{w', v'} C]
  [SymmetricMonoidalBicategory C]

/-- A pseudofunctor out of `M`, restricted along evaluation. -/
abbrev restrictPseudofunctor (Z : M ⥤ᵖ C) : P.Free ⥤ᵖ C where
  obj a := Z.obj (I.evalObj a.word)
  map f := Z.map (I.evalHom f)
  map₂ η := Z.map₂ (evalCell I η)
  map₂_id _ := Z.map₂_id _
  map₂_comp η θ := Quotient.inductionOn₂ η θ fun _ _ ↦ Z.map₂_comp _ _
  mapId _ := Z.mapId _
  mapComp _ _ := Z.mapComp _ _
  map₂_whisker_left f _ _ η := Quotient.inductionOn η fun _ ↦ Z.map₂_whisker_left (I.evalHom f) _
  map₂_whisker_right η h := Quotient.inductionOn η fun _ ↦ Z.map₂_whisker_right _ (I.evalHom h)
  map₂_associator f g h := Z.map₂_associator (I.evalHom f) (I.evalHom g) (I.evalHom h)
  map₂_left_unitor f := Z.map₂_left_unitor (I.evalHom f)
  map₂_right_unitor f := Z.map₂_right_unitor (I.evalHom f)

set_option maxHeartbeats 2000000 in
-- Each law is read through the evaluation of the structure cells.
/-- Homomorphism data out of `M`, restricted along evaluation. -/
abbrev restrictData (Z : SymmetricMonoidalHomomorphismData M C) :
    SymmetricMonoidalHomomorphismData P.Free C where
  toPseudofunctor := restrictPseudofunctor I Z.toPseudofunctor
  tensorComparison a b := Z.tensorComparison (I.evalObj a.word) (I.evalObj b.word)
  tensorComparisonNat f g := Z.tensorComparisonNat (I.evalHom f) (I.evalHom g)
  unitComparison := Z.unitComparison
  associativityCell a b c :=
    Z.associativityCell (I.evalObj a.word) (I.evalObj b.word) (I.evalObj c.word)
  leftUnitCell a := Z.leftUnitCell (I.evalObj a.word)
  rightUnitCell a := Z.rightUnitCell (I.evalObj a.word)
  braidingCell a b := Z.braidingCell (I.evalObj a.word) (I.evalObj b.word)
  tensorComparisonNat_natural η θ :=
    Quotient.inductionOn₂ η θ fun _ _ ↦ Z.tensorComparisonNat_natural _ _
  tensorComparisonNat_id a b := Z.tensorComparisonNat_id (I.evalObj a.word) (I.evalObj b.word)
  tensorComparisonNat_comp f f' g g' :=
    Z.tensorComparisonNat_comp (I.evalHom f) (I.evalHom f') (I.evalHom g) (I.evalHom g')
  associativityCell_natural f g h :=
    Z.associativityCell_natural (I.evalHom f) (I.evalHom g) (I.evalHom h)
  leftUnitCell_natural f := Z.leftUnitCell_natural (I.evalHom f)
  rightUnitCell_natural f := Z.rightUnitCell_natural (I.evalHom f)
  braidingCell_natural f g := Z.braidingCell_natural (I.evalHom f) (I.evalHom g)

set_option maxHeartbeats 4000000 in
-- Each equation is read through the evaluation of the structure cells.
/-- A homomorphism out of `M`, restricted along evaluation. -/
abbrev restrict (Z : SymmetricMonoidalHomomorphism M C) :
    SymmetricMonoidalHomomorphism P.Free C where
  toSymmetricMonoidalHomomorphismData := restrictData I Z.toSymmetricMonoidalHomomorphismData
  hta1 a b c d :=
    Z.hta1 (I.evalObj a.word) (I.evalObj b.word) (I.evalObj c.word) (I.evalObj d.word)
  hta2 a b := Z.hta2 (I.evalObj a.word) (I.evalObj b.word)
  bha1 a b c := Z.bha1 (I.evalObj a.word) (I.evalObj b.word) (I.evalObj c.word)
  bha2 a b c := Z.bha2 (I.evalObj a.word) (I.evalObj b.word) (I.evalObj c.word)
  sha1 a b := Z.sha1 (I.evalObj a.word) (I.evalObj b.word)

variable {Z Z' : SymmetricMonoidalHomomorphism M C}

set_option maxHeartbeats 4000000 in
-- Each equation is read through the evaluation of the structure cells.
/-- A transformation of homomorphisms out of `M`, restricted along evaluation. -/
abbrev restrictTransformation (θ : SymmetricMonoidalTransformation Z Z') :
    SymmetricMonoidalTransformation (restrict I Z) (restrict I Z') where
  app a := θ.app (I.evalObj a.word)
  naturality f := θ.naturality (I.evalHom f)
  naturality_naturality η := Quotient.inductionOn η fun _ ↦ θ.naturality_naturality _
  naturality_id a := θ.naturality_id (I.evalObj a.word)
  naturality_comp f g := θ.naturality_comp (I.evalHom f) (I.evalHom g)
  tensorCell a b := θ.tensorCell (I.evalObj a.word) (I.evalObj b.word)
  unitCell := θ.unitCell
  tensorCell_natural f g := θ.tensorCell_natural (I.evalHom f) (I.evalHom g)
  mbta1 a b c := θ.mbta1 (I.evalObj a.word) (I.evalObj b.word) (I.evalObj c.word)
  mbta2 a := θ.mbta2 (I.evalObj a.word)
  mbta3 a := θ.mbta3 (I.evalObj a.word)
  bta1 a b := θ.bta1 (I.evalObj a.word) (I.evalObj b.word)

/-- A modification of transformations out of `M`, restricted along evaluation. -/
abbrev restrictModification {θ θ' : SymmetricMonoidalTransformation Z Z'}
    (m : SymmetricMonoidalModification θ θ') :
    SymmetricMonoidalModification (restrictTransformation I θ) (restrictTransformation I θ') where
  app a := m.app (I.evalObj a.word)
  naturality f := m.naturality (I.evalHom f)
  tensorCell_compatible a b := m.tensorCell_compatible (I.evalObj a.word) (I.evalObj b.word)
  unitCell_compatible := m.unitCell_compatible

variable (C)

set_option maxHeartbeats 2000000 in
-- The comparisons are identities up to unfolding of the composite transformations.
/-- Restriction along evaluation in a model, as a pseudofunctor from the bicategory of symmetric
monoidal homomorphisms out of `M` to that of those out of `P.Free`. -/
abbrev restrictionPseudofunctor :
    SymmetricMonoidalHomomorphism M C ⥤ᵖ SymmetricMonoidalHomomorphism P.Free C where
  obj Z := restrict I Z
  map θ := restrictTransformation I θ
  map₂ m := restrictModification I m
  map₂_id _ := SymmetricMonoidalModification.ext rfl
  map₂_comp _ _ := SymmetricMonoidalModification.ext rfl
  mapId _ := SymmetricMonoidalModification.isoMk (fun _ ↦ Iso.refl _) (fun _ ↦ comp_id₂_comm _)
    (fun _ _ ↦ comp_tensorHom₂_id_comm _) (comp_whiskerLeft_id₂ _)
  mapComp _ _ := SymmetricMonoidalModification.isoMk (fun _ ↦ Iso.refl _) (fun _ ↦ comp_id₂_comm _)
    (fun _ _ ↦ comp_tensorHom₂_id_comm _) (comp_whiskerLeft_id₂ _)
  map₂_whisker_left _ _ _ _ := SymmetricMonoidalModification.ext (funext fun _ ↦ id_conj_eq _)
  map₂_whisker_right _ _ := SymmetricMonoidalModification.ext (funext fun _ ↦ id_conj_eq _)
  map₂_associator _ _ _ :=
    SymmetricMonoidalModification.ext (funext fun _ ↦ associator_conj_id _ _ _)
  map₂_left_unitor _ := SymmetricMonoidalModification.ext (funext fun _ ↦ leftUnitor_conj_id _)
  map₂_right_unitor _ := SymmetricMonoidalModification.ext (funext fun _ ↦ rightUnitor_conj_id _)

end SymmetricMonoidalPresentation.Free

end Canon
