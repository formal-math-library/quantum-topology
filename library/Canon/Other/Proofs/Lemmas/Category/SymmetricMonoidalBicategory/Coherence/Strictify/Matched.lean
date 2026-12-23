import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Congruence

/-!
# Cells matched in a congruence

A 2-cell between sentences is matched in a congruence of paths when, in front of every list, it
matches a member. Such cells are closed under composition, inverses, whiskering and tensor
products.

## Main definitions

* `SymmetricMonoidalComputad.LayerReading.IsMatched`.
-/

namespace Canon.SymmetricMonoidalComputad.LayerReading

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u t g

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  (R : LayerReading obj hom G layerHom)
  (P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj layerHom ≅ q.eval obj layerHom) → Prop)

/-- An invertible 2-cell between sentences that matches a member of the congruence in front of
every list. -/
def IsMatched {x y : Word O} {f g : Sentence H x y} (η : f.eval obj hom ≅ g.eval obj hom) : Prop :=
  ∀ l : List O, ∃ m, P (p := R.layers f l) (q := R.layers g l) m ∧ R.Matches η.hom l m.hom

variable {R} {P} {x y z : Word O}

/-- An identity is matched. -/
theorem IsMatched.refl (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    (f : Sentence H x y) : R.IsMatched P (f := f) (g := f) (Iso.refl _) :=
  fun l => ⟨_, h.refl _, Matches.refl f l⟩

/-- An inverse of a matched cell is matched. -/
theorem IsMatched.symm (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    {f g : Sentence H x y} {η : f.eval obj hom ≅ g.eval obj hom} (hη : R.IsMatched P η) :
    R.IsMatched P (f := g) (g := f) η.symm := fun l =>
  let ⟨m, hm, hl⟩ := hη l
  ⟨m.symm, h.symm hm, Matches.inv hl⟩

/-- A composite of matched cells is matched. -/
theorem IsMatched.trans (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    {f g k : Sentence H x y} {η : f.eval obj hom ≅ g.eval obj hom}
    {θ : g.eval obj hom ≅ k.eval obj hom} (hη : R.IsMatched P η) (hθ : R.IsMatched P θ) :
    R.IsMatched P (f := f) (g := k) (η ≪≫ θ) := fun l =>
  let ⟨m, hm, hl⟩ := hη l
  let ⟨n, hn, hl'⟩ := hθ l
  ⟨m ≪≫ n, h.trans hm hn, Matches.trans hl hl'⟩

/-- A horizontal composite of matched cells is matched. -/
theorem IsMatched.hcomp (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    {f f' : Sentence H x y} {g g' : Sentence H y z} {η : f.eval obj hom ≅ f'.eval obj hom}
    {θ : g.eval obj hom ≅ g'.eval obj hom} (hη : R.IsMatched P η) (hθ : R.IsMatched P θ) :
    R.IsMatched P (f := .comp f g) (g := .comp f' g')
      (whiskerRightIso η _ ≪≫ whiskerLeftIso _ θ) := fun l => by
  obtain ⟨m, hm, hl⟩ := hη l
  obtain ⟨n, hn, hl'⟩ := hθ l
  refine ⟨_, h.trans (h.append (R.layers g l) hm) (h.prependPath (R.layers f' l) hn), ?_⟩
  convert Matches.hcomp hl hl' using 1
  all_goals simp

/-- A matched cell behind a sentence is matched. -/
theorem IsMatched.whiskerLeft (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    (f : Sentence H x y) {g g' : Sentence H y z} {θ : g.eval obj hom ≅ g'.eval obj hom}
    (hθ : R.IsMatched P θ) :
    R.IsMatched P (f := .comp f g) (g := .comp f g') (whiskerLeftIso _ θ) := by
  convert (IsMatched.refl h f).hcomp h hθ using 1
  ext
  all_goals simp

/-- A matched cell in front of a sentence is matched. -/
theorem IsMatched.whiskerRight (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    {f f' : Sentence H x y} {η : f.eval obj hom ≅ f'.eval obj hom} (hη : R.IsMatched P η)
    (g : Sentence H y z) :
    R.IsMatched P (f := .comp f g) (g := .comp f' g) (whiskerRightIso η _) := by
  convert hη.hcomp h (IsMatched.refl h g) using 1
  ext
  all_goals simp

/-- A tensor product of matched cells is matched. -/
theorem IsMatched.tensor (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    {x' y' : Word O} {f f' : Sentence H x x'} {g g' : Sentence H y y'}
    {η : f.eval obj hom ≅ f'.eval obj hom} {θ : g.eval obj hom ≅ g'.eval obj hom}
    (hη : R.IsMatched P η) (hθ : R.IsMatched P θ) :
    R.IsMatched P (f := .tensor f g) (g := .tensor f' g') (tensorIso η θ) := fun l => by
  obtain ⟨m, hm, hl⟩ := hη (y.flatten l)
  obtain ⟨n, hn, hl'⟩ := hθ l
  refine ⟨_, h.trans (h.append (x'.liftLayers (R.layers g l)) hm)
    (h.prependPath (R.layers f' (y.flatten l)) (x'.liftIso_mem h hn)), ?_⟩
  convert Matches.tensor hl hl' using 1
  all_goals simp [Word.liftIso_hom]

end Canon.SymmetricMonoidalComputad.LayerReading
