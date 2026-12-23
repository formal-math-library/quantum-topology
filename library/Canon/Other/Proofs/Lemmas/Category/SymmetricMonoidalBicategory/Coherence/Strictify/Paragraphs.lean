import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Computad
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.LeftUnitMatched
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.MiddleUnitMatched
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.RightUnitMatched
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.StructureMatched
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.TensorSlides

/-!
# Paragraphs are matched

When generators and braidings slide, every sentence slides; when moreover the cells of the
braidings and the generating 2-morphisms are matched, the value of every paragraph is matched.

## Main definitions

* `SymmetricMonoidalComputad.LayerReading.MatchesBraidings`: the cells of the braidings are
  matched.

## Main results

* `SymmetricMonoidalComputad.LayerReading.slides_sentence`.
* `SymmetricMonoidalComputad.LayerReading.exists_isMatched_eval₂`.
-/

namespace Canon.SymmetricMonoidalComputad.LayerReading

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u t g

section

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  (R : LayerReading obj hom G layerHom)
  (P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj layerHom ≅ q.eval obj layerHom) → Prop)

/-- The cells of the braidings of words are matched: naturality, both hexagonators and the
syllepsis, as unit and counit of the inverse braiding and as itself. -/
structure MatchesBraidings : Prop where
  /-- Naturality. -/
  braidingNat {a a' b b' : Word O} (f : Sentence H a a') (g : Sentence H b b') :
    R.IsMatched P (f := .comp (.tensor f g) (.braiding a' b'))
      (g := .comp (.braiding a b) (.tensor g f)) (braidingNat (f.eval obj hom) (g.eval obj hom))
  /-- The hexagonator `R`. -/
  hexagonatorForward (a b c : Word O) :
    R.IsMatched P (f := .comp (.assoc a b c) (.comp (.braiding a (.tensor b c)) (.assoc b c a)))
      (g := .comp (.tensor (.braiding a b) (.id c))
        (.comp (.assoc b a c) (.tensor (.id b) (.braiding a c))))
      (hexagonatorForward (a.eval obj) (b.eval obj) (c.eval obj))
  /-- The hexagonator `S`. -/
  hexagonatorReverse (a b c : Word O) :
    R.IsMatched P
      (f := .comp (.assocInv a b c) (.comp (.braiding (.tensor a b) c) (.assocInv c a b)))
      (g := .comp (.tensor (.id a) (.braiding b c))
        (.comp (.assocInv a c b) (.tensor (.braiding a c) (.id b))))
      (hexagonatorReverse (a.eval obj) (b.eval obj) (c.eval obj))
  /-- The syllepsis. -/
  syllepsis (a b : Word O) :
    R.IsMatched P (f := .id _) (g := .comp (.braiding a b) (.braiding b a))
      (syllepsis (a.eval obj) (b.eval obj))

variable {R} {P}

/-- When generators and braidings slide, every sentence slides. -/
theorem slides_sentence (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    (hH : ∀ {a b : Word O} (f : H a b), R.Slides P (.of f))
    (hb : ∀ a b : Word O, R.Slides P (.braiding a b)) :
    ∀ {x y : Word O} (f : Sentence H x y), R.Slides P f
  | _, _, .of f => hH f
  | _, _, .id x => slides_id h x
  | _, _, .idInv x => slides_id (R := R) h x
  | _, _, .assoc x y z => slides_assoc h x y z
  | _, _, .assocInv x y z => slides_assocInv h x y z
  | _, _, .leftUnitor x => slides_leftUnitor h x
  | _, _, .leftUnitorInv x => slides_leftUnitorInv h x
  | _, _, .rightUnitor x => slides_rightUnitor h x
  | _, _, .rightUnitorInv x => slides_rightUnitorInv h x
  | _, _, .braiding a b => hb a b
  | _, _, .braidingInv a b => hb b a
  | _, _, .comp f g => Slides.comp h (slides_sentence h hH hb f) (slides_sentence h hH hb g)
  | _, _, .tensor f g => Slides.tensor h (slides_sentence h hH hb f) (slides_sentence h hH hb g)

end

variable {C : SymmetricMonoidalComputad.{t}} {M : Type u} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] {I : C.Interpretation M} {G : List C.Obj → List C.Obj → Type g}
  {layerHom : ∀ {L L' : List C.Obj}, G L L' → (nest I.obj L ⟶ nest I.obj L')}
  {R : LayerReading I.obj I.hom G layerHom}
  {P : ∀ {L L' : List C.Obj} {p q : Layers G L L'},
    (p.eval I.obj layerHom ≅ q.eval I.obj layerHom) → Prop}

/-- The value of a coherence cell is matched. -/
theorem isMatched_evalCoherence (h : IsLayerCongruence (obj := I.obj) (hom := layerHom) P)
    (hs : ∀ {x y : Word C.Obj} (f : Sentence C.Hom x y), R.Slides P f)
    (hB : R.MatchesBraidings P) :
    ∀ {a b : Word C.Obj} {f g : Sentence C.Hom a b} (c : C.Coherence f g),
      R.IsMatched P (f := f) (g := g) (I.evalCoherence c)
  | _, _, _, _, .identity f => IsMatched.refl h f
  | _, _, _, _, .compAssoc f g k => IsMatched.symm h (isMatched_compAssoc h f g k)
  | _, _, _, _, .idComp f => isMatched_idComp h f
  | _, _, _, _, .compId f => isMatched_compId h f
  | _, _, _, _, .tensorId a b => IsMatched.symm h (isMatched_tensorId h a b)
  | _, _, _, _, .tensorComp f g f' g' => IsMatched.symm h (isMatched_tensorComp h f g g' (hs f'))
  | _, _, _, _, .idUnit a => isMatched_idUnit h a
  | _, _, _, _, .idCounit a => isMatched_idCounit h a
  | _, _, _, _, .assocUnit a b c => isMatched_assocUnit h a b c
  | _, _, _, _, .assocCounit a b c => isMatched_assocCounit h a b c
  | _, _, _, _, .leftUnitorUnit a => isMatched_leftUnitorUnit h a
  | _, _, _, _, .leftUnitorCounit a => isMatched_leftUnitorCounit h a
  | _, _, _, _, .rightUnitorUnit a => isMatched_rightUnitorUnit h a
  | _, _, _, _, .rightUnitorCounit a => isMatched_rightUnitorCounit h a
  | _, _, _, _, .braidingUnit a b => hB.syllepsis a b
  | _, _, _, _, .braidingCounit a b => (hB.syllepsis b a).symm h
  | _, _, _, _, .assocNat f g k => IsMatched.symm h (isMatched_assocNat h f g k)
  | _, _, _, _, .leftUnitorNat f => IsMatched.symm h (isMatched_leftUnitorNat h f)
  | _, _, _, _, .rightUnitorNat f => IsMatched.symm h (isMatched_rightUnitorNat h f)
  | _, _, _, _, .braidingNat f g => IsMatched.symm h (hB.braidingNat f g)
  | _, _, _, _, .pentagonator a b c d => isMatched_pentagonator h a b c d
  | _, _, _, _, .middleUnit a b => isMatched_middleUnit h a b
  | _, _, _, _, .leftUnit a b => isMatched_leftUnit h a b
  | _, _, _, _, .rightUnit a b => isMatched_rightUnit h a b
  | _, _, _, _, .hexagonatorForward a b c => hB.hexagonatorForward a b c
  | _, _, _, _, .hexagonatorReverse a b c => hB.hexagonatorReverse a b c
  | _, _, _, _, .syllepsis a b => hB.syllepsis a b

/-- When the generating 2-morphisms are matched, the value of every paragraph is invertible and
matched. -/
theorem exists_isMatched_eval₂ (h : IsLayerCongruence (obj := I.obj) (hom := layerHom) P)
    (hs : ∀ {x y : Word C.Obj} (f : Sentence C.Hom x y), R.Slides P f)
    (hB : R.MatchesBraidings P)
    (h₂ : ∀ {a b : Word C.Obj} {f g : Sentence C.Hom a b} (η : C.Hom₂ f g),
      ∃ θ : I.evalHom f ≅ I.evalHom g, θ.hom = I.hom₂ η ∧ R.IsMatched P (f := f) (g := g) θ) :
    ∀ {a b : Word C.Obj} {f g : Sentence C.Hom a b} (π : C.Paragraph f g),
      ∃ θ : I.evalHom f ≅ I.evalHom g, θ.hom = I.eval₂ π ∧ R.IsMatched P (f := f) (g := g) θ
  | _, _, _, _, .of η => h₂ η
  | _, _, _, _, .id f => ⟨_, rfl, IsMatched.refl h f⟩
  | _, _, _, _, .coh c => ⟨_, rfl, isMatched_evalCoherence h hs hB c⟩
  | _, _, _, _, .cohInv c => ⟨_, rfl, (isMatched_evalCoherence h hs hB c).symm h⟩
  | _, _, _, _, .comp η θ => by
      obtain ⟨i, hi, mi⟩ := exists_isMatched_eval₂ h hs hB h₂ η
      obtain ⟨j, hj, mj⟩ := exists_isMatched_eval₂ h hs hB h₂ θ
      exact ⟨i ≪≫ j, by simp [Interpretation.eval₂, hi, hj], mi.trans h mj⟩
  | _, _, _, _, .whiskerLeft f η => by
      obtain ⟨i, hi, mi⟩ := exists_isMatched_eval₂ h hs hB h₂ η
      exact ⟨_, by simp [Interpretation.eval₂, hi], mi.whiskerLeft h f⟩
  | _, _, _, _, .whiskerRight η f => by
      obtain ⟨i, hi, mi⟩ := exists_isMatched_eval₂ h hs hB h₂ η
      exact ⟨_, by simp [Interpretation.eval₂, hi], mi.whiskerRight h f⟩
  | _, _, _, _, .tensor η θ => by
      obtain ⟨i, hi, mi⟩ := exists_isMatched_eval₂ h hs hB h₂ η
      obtain ⟨j, hj, mj⟩ := exists_isMatched_eval₂ h hs hB h₂ θ
      exact ⟨_, by simp [Interpretation.eval₂, hi, hj], mi.tensor h mj⟩

end Canon.SymmetricMonoidalComputad.LayerReading
