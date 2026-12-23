import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory

/-!
# Symmetric monoidal computads and their interpretations

A computad gives generating objects, generating 1-morphisms between bracketed words in them,
generating 2-morphisms between composites of those, and relations between pastings. Words,
sentences and paragraphs are the formal composites in each dimension; an interpretation in a
symmetric monoidal bicategory evaluates them.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u w v t

namespace SymmetricMonoidalComputad

/-- A bracketed word with a unit symbol, in a set of generating objects.

-/
inductive Word (O : Type u) : Type u
  /-- The unit. -/
  | unit : Word O
  /-- A generator. -/
  | of (a : O) : Word O
  /-- A product of two words. -/
  | tensor (a b : Word O) : Word O

/-- A formal composite of generating 1-morphisms and of the five structure symbols (identities,
associators, unitors, braidings) and their five formal inverses, under composition and tensor
product.


-/
inductive Sentence {O : Type u} (H : Word O → Word O → Type u) : Word O → Word O → Type u
  /-- A generating 1-morphism. -/
  | of {a b} (f : H a b) : Sentence H a b
  /-- An identity. -/
  | id (a) : Sentence H a a
  /-- The inverse of an identity. -/
  | idInv (a) : Sentence H a a
  /-- An associator. -/
  | assoc (a b c) : Sentence H (.tensor (.tensor a b) c) (.tensor a (.tensor b c))
  /-- The inverse of an associator. -/
  | assocInv (a b c) : Sentence H (.tensor a (.tensor b c)) (.tensor (.tensor a b) c)
  /-- A left unitor. -/
  | leftUnitor (a) : Sentence H (.tensor .unit a) a
  /-- The inverse of a left unitor. -/
  | leftUnitorInv (a) : Sentence H a (.tensor .unit a)
  /-- A right unitor. -/
  | rightUnitor (a) : Sentence H a (.tensor a .unit)
  /-- The inverse of a right unitor. -/
  | rightUnitorInv (a) : Sentence H (.tensor a .unit) a
  /-- A braiding. -/
  | braiding (a b) : Sentence H (.tensor a b) (.tensor b a)
  /-- The inverse of the braiding of `a` and `b`. -/
  | braidingInv (a b) : Sentence H (.tensor b a) (.tensor a b)
  /-- A composite, in diagrammatic order. -/
  | comp {a b c} (f : Sentence H a b) (g : Sentence H b c) : Sentence H a c
  /-- A tensor product. -/
  | tensor {a a' b b'} (f : Sentence H a a') (g : Sentence H b b') :
      Sentence H (.tensor a b) (.tensor a' b')

end SymmetricMonoidalComputad

open SymmetricMonoidalComputad in
/-- A symmetric monoidal 2-computad: generating objects, generating 1-morphisms between words, and
generating 2-morphisms between parallel sentences.


-/
structure SymmetricMonoidalComputad where
  /-- The generating objects. -/
  Obj : Type u
  /-- The generating 1-morphisms from a word to a word. -/
  Hom : Word Obj → Word Obj → Type u
  /-- The generating 2-morphisms from a sentence to a parallel sentence. -/
  Hom₂ : ∀ {a b : Word Obj}, Sentence Hom a b → Sentence Hom a b → Type u

namespace SymmetricMonoidalComputad

variable (G : SymmetricMonoidalComputad.{u})

/-- The symbols of Table 2.5, each with its source and target. The binary words `(x)` and
`(x⁻¹)` made from a symbol `x` are the leaves `coh` and `cohInv` of `Paragraph`.


-/
inductive Coherence : ∀ {a b : Word G.Obj}, Sentence G.Hom a b → Sentence G.Hom a b → Type u
  /-- `id_f`, the identity symbol. -/
  | identity {a b} (f : Sentence G.Hom a b) : Coherence f f
  /-- Associativity of composition. -/
  | compAssoc {a b c d} (f : Sentence G.Hom a b) (g : Sentence G.Hom b c)
      (h : Sentence G.Hom c d) : Coherence (.comp f (.comp g h)) (.comp (.comp f g) h)
  /-- The left unit law of composition. -/
  | idComp {a b} (f : Sentence G.Hom a b) : Coherence (.comp (.id a) f) f
  /-- The right unit law of composition. -/
  | compId {a b} (f : Sentence G.Hom a b) : Coherence (.comp f (.id b)) f
  /-- The tensor product of identities. -/
  | tensorId (a b) : Coherence (.id (.tensor a b)) (.tensor (.id a) (.id b))
  /-- The tensorator. -/
  | tensorComp {a b a' b' a'' b''} (f : Sentence G.Hom a a') (g : Sentence G.Hom b b')
      (f' : Sentence G.Hom a' a'') (g' : Sentence G.Hom b' b'') :
      Coherence (.comp (.tensor f g) (.tensor f' g')) (.tensor (.comp f f') (.comp g g'))
  /-- The unit of an identity's adjoint equivalence. -/
  | idUnit (a) : Coherence (.id a) (.comp (.id a) (.idInv a))
  /-- The counit of an identity's adjoint equivalence. -/
  | idCounit (a) : Coherence (.comp (.idInv a) (.id a)) (.id a)
  /-- The unit of the associator's adjoint equivalence. -/
  | assocUnit (a b c) : Coherence (.id _) (.comp (.assoc a b c) (.assocInv a b c))
  /-- The counit of the associator's adjoint equivalence. -/
  | assocCounit (a b c) : Coherence (.comp (.assocInv a b c) (.assoc a b c)) (.id _)
  /-- The unit of the left unitor's adjoint equivalence. -/
  | leftUnitorUnit (a) : Coherence (.id _) (.comp (.leftUnitor a) (.leftUnitorInv a))
  /-- The counit of the left unitor's adjoint equivalence. -/
  | leftUnitorCounit (a) : Coherence (.comp (.leftUnitorInv a) (.leftUnitor a)) (.id _)
  /-- The unit of the right unitor's adjoint equivalence. -/
  | rightUnitorUnit (a) : Coherence (.id _) (.comp (.rightUnitor a) (.rightUnitorInv a))
  /-- The counit of the right unitor's adjoint equivalence. -/
  | rightUnitorCounit (a) : Coherence (.comp (.rightUnitorInv a) (.rightUnitor a)) (.id _)
  /-- The unit of the braiding's adjoint equivalence. -/
  | braidingUnit (a b) : Coherence (.id _) (.comp (.braiding a b) (.braidingInv a b))
  /-- The counit of the braiding's adjoint equivalence. -/
  | braidingCounit (a b) : Coherence (.comp (.braidingInv a b) (.braiding a b)) (.id _)
  /-- Naturality of the associator. -/
  | assocNat {a a' b b' c c'} (f : Sentence G.Hom a a') (g : Sentence G.Hom b b')
      (h : Sentence G.Hom c c') :
      Coherence (.comp (.assoc a b c) (.tensor f (.tensor g h)))
        (.comp (.tensor (.tensor f g) h) (.assoc a' b' c'))
  /-- Naturality of the left unitor. -/
  | leftUnitorNat {a a'} (f : Sentence G.Hom a a') :
      Coherence (.comp (.leftUnitor a) f) (.comp (.tensor (.id .unit) f) (.leftUnitor a'))
  /-- Naturality of the right unitor. -/
  | rightUnitorNat {a a'} (f : Sentence G.Hom a a') :
      Coherence (.comp (.rightUnitor a) (.tensor f (.id .unit))) (.comp f (.rightUnitor a'))
  /-- Naturality of the braiding. -/
  | braidingNat {a a' b b'} (f : Sentence G.Hom a a') (g : Sentence G.Hom b b') :
      Coherence (.comp (.braiding a b) (.tensor g f)) (.comp (.tensor f g) (.braiding a' b'))
  /-- `π`. -/
  | pentagonator (a b c d) :
      Coherence
        (.comp (.tensor (.assoc a b c) (.id d))
          (.comp (.assoc a (.tensor b c) d) (.tensor (.id a) (.assoc b c d))))
        (.comp (.assoc (.tensor a b) c d) (.assoc a b (.tensor c d)))
  /-- `μ`. -/
  | middleUnit (a b) :
      Coherence
        (.comp (.tensor (.rightUnitor a) (.id b))
          (.comp (.assoc a .unit b) (.tensor (.id a) (.leftUnitor b))))
        (.id (.tensor a b))
  /-- `λ`. -/
  | leftUnit (a b) :
      Coherence (.tensor (.leftUnitor a) (.id b))
        (.comp (.assoc .unit a b) (.leftUnitor (.tensor a b)))
  /-- `ρ`. -/
  | rightUnit (a b) :
      Coherence (.tensor (.id a) (.rightUnitor b))
        (.comp (.rightUnitor (.tensor a b)) (.assoc a b .unit))
  /-- `R`. -/
  | hexagonatorForward (a b c) :
      Coherence (.comp (.assoc a b c) (.comp (.braiding a (.tensor b c)) (.assoc b c a)))
        (.comp (.tensor (.braiding a b) (.id c))
          (.comp (.assoc b a c) (.tensor (.id b) (.braiding a c))))
  /-- `S`. -/
  | hexagonatorReverse (a b c) :
      Coherence (.comp (.assocInv a b c) (.comp (.braiding (.tensor a b) c) (.assocInv c a b)))
        (.comp (.tensor (.id a) (.braiding b c))
          (.comp (.assocInv a c b) (.tensor (.braiding a c) (.id b))))
  /-- `σ`. -/
  | syllepsis (a b) : Coherence (.id _) (.comp (.braiding a b) (.braiding b a))

/-- A formal pasting of generating 2-morphisms, coherence cells and their inverses, under vertical
composition, whiskering and tensor product.


-/
inductive Paragraph : ∀ {a b : Word G.Obj}, Sentence G.Hom a b → Sentence G.Hom a b → Type u
  /-- A generating 2-morphism. -/
  | of {a b} {f g : Sentence G.Hom a b} (η : G.Hom₂ f g) : Paragraph f g
  /-- An identity. -/
  | id {a b} (f : Sentence G.Hom a b) : Paragraph f f
  /-- A coherence cell. -/
  | coh {a b} {f g : Sentence G.Hom a b} (c : G.Coherence f g) : Paragraph f g
  /-- The inverse of a coherence cell. -/
  | cohInv {a b} {f g : Sentence G.Hom a b} (c : G.Coherence f g) : Paragraph g f
  /-- A vertical composite. -/
  | comp {a b} {f g h : Sentence G.Hom a b} (η : Paragraph f g) (θ : Paragraph g h) :
      Paragraph f h
  /-- Whiskering on the left. -/
  | whiskerLeft {a b c} (f : Sentence G.Hom a b) {g h : Sentence G.Hom b c}
      (η : Paragraph g h) : Paragraph (.comp f g) (.comp f h)
  /-- Whiskering on the right. -/
  | whiskerRight {a b c} {f g : Sentence G.Hom a b} (η : Paragraph f g)
      (h : Sentence G.Hom b c) : Paragraph (.comp f h) (.comp g h)
  /-- A tensor product. -/
  | tensor {a a' b b'} {f g : Sentence G.Hom a a'} {f' g' : Sentence G.Hom b b'}
      (η : Paragraph f g) (θ : Paragraph f' g') : Paragraph (.tensor f f') (.tensor g g')

section Eval

open SymmetricMonoidalBicategoryData

variable {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]

/-- The object named by a word. -/
@[reducible]
def Word.eval {O : Type u} (obj : O → M) : Word O → M
  | .unit => SymmetricMonoidalBicategoryData.unit
  | .of a => obj a
  | .tensor a b => tensorObj (Word.eval obj a) (Word.eval obj b)

/-- The 1-morphism named by a sentence: the inverse of an identity names the identity, and the
inverse of the braiding of `a` and `b` the braiding of `b` and `a`, its inverse by the syllepsis. -/
@[reducible]
def Sentence.eval {O : Type u} {H : Word O → Word O → Type u} (obj : O → M)
    (hom : ∀ {a b}, H a b → (a.eval obj ⟶ b.eval obj)) :
    ∀ {a b : Word O}, Sentence H a b → (a.eval obj ⟶ b.eval obj)
  | _, _, .of f => hom f
  | _, _, .id _ => 𝟙 _
  | _, _, .idInv _ => 𝟙 _
  | _, _, .assoc _ _ _ => (SymmetricMonoidalBicategoryData.associator _ _ _).hom
  | _, _, .assocInv _ _ _ => (SymmetricMonoidalBicategoryData.associator _ _ _).inv
  | _, _, .leftUnitor _ => (SymmetricMonoidalBicategoryData.leftUnitor _).hom
  | _, _, .leftUnitorInv _ => (SymmetricMonoidalBicategoryData.leftUnitor _).inv
  | _, _, .rightUnitor _ => (SymmetricMonoidalBicategoryData.rightUnitor _).hom
  | _, _, .rightUnitorInv _ => (SymmetricMonoidalBicategoryData.rightUnitor _).inv
  | _, _, .braiding _ _ => SymmetricMonoidalBicategoryData.braiding _ _
  | _, _, .braidingInv _ _ => SymmetricMonoidalBicategoryData.braiding _ _
  | _, _, .comp f g => Sentence.eval obj hom f ≫ Sentence.eval obj hom g
  | _, _, .tensor f g => tensorHom (Sentence.eval obj hom f) (Sentence.eval obj hom g)

end Eval

/-- An interpretation of a computad in a symmetric monoidal bicategory: an object, a 1-morphism or
a 2-morphism for each generator, between the values of its source and target.


-/
structure Interpretation (M : Type t) [Bicategory.{w, v} M]
    [SymmetricMonoidalBicategoryData M] where
  /-- The values of the generating objects. -/
  obj : G.Obj → M
  /-- The values of the generating 1-morphisms. -/
  hom : ∀ {a b : Word G.Obj}, G.Hom a b → (a.eval obj ⟶ b.eval obj)
  /-- The values of the generating 2-morphisms. -/
  hom₂ : ∀ {a b : Word G.Obj} {f g : Sentence G.Hom a b}, G.Hom₂ f g →
    (f.eval obj hom ⟶ g.eval obj hom)

namespace Interpretation

open SymmetricMonoidalBicategoryData

variable {G} {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  (I : G.Interpretation M)

/-- The value of a word. -/
abbrev evalObj (a : Word G.Obj) : M := a.eval I.obj

/-- The value of a sentence: the composite of the values of its generators and the structure
1-morphisms.


-/
abbrev evalHom {a b : Word G.Obj} (f : Sentence G.Hom a b) : I.evalObj a ⟶ I.evalObj b :=
  f.eval I.obj I.hom

/-- The value of a coherence cell. -/
@[reducible]
def evalCoherence : ∀ {a b : Word G.Obj} {f g : Sentence G.Hom a b}, G.Coherence f g →
    (I.evalHom f ≅ I.evalHom g)
  | _, _, _, _, .identity _ => Iso.refl _
  | _, _, _, _, .compAssoc _ _ _ => (α_ _ _ _).symm
  | _, _, _, _, .idComp _ => λ_ _
  | _, _, _, _, .compId _ => ρ_ _
  | _, _, _, _, .tensorId _ _ => (SymmetricMonoidalBicategoryData.tensorId _ _).symm
  | _, _, _, _, .tensorComp f g f' g' =>
      (tensor.mapComp (I.evalHom f ×ₘ I.evalHom g) (I.evalHom f' ×ₘ I.evalHom g')).symm
  | _, _, _, _, .idUnit _ => (λ_ _).symm
  | _, _, _, _, .idCounit _ => λ_ _
  | _, _, _, _, .assocUnit _ _ _ => (SymmetricMonoidalBicategoryData.associator _ _ _).unit
  | _, _, _, _, .assocCounit _ _ _ => (SymmetricMonoidalBicategoryData.associator _ _ _).counit
  | _, _, _, _, .leftUnitorUnit _ => (SymmetricMonoidalBicategoryData.leftUnitor _).unit
  | _, _, _, _, .leftUnitorCounit _ => (SymmetricMonoidalBicategoryData.leftUnitor _).counit
  | _, _, _, _, .rightUnitorUnit _ => (SymmetricMonoidalBicategoryData.rightUnitor _).unit
  | _, _, _, _, .rightUnitorCounit _ => (SymmetricMonoidalBicategoryData.rightUnitor _).counit
  | _, _, _, _, .braidingUnit _ _ => syllepsis _ _
  | _, _, _, _, .braidingCounit _ _ => (syllepsis _ _).symm
  | _, _, _, _, .assocNat _ _ _ => (associatorNat _ _ _).symm
  | _, _, _, _, .leftUnitorNat _ => (leftUnitorNat _).symm
  | _, _, _, _, .rightUnitorNat _ => (rightUnitorNat _).symm
  | _, _, _, _, .braidingNat _ _ => (braidingNat _ _).symm
  | _, _, _, _, .pentagonator _ _ _ _ => pentagonator _ _ _ _
  | _, _, _, _, .middleUnit _ _ => middleUnit _ _
  | _, _, _, _, .leftUnit _ _ => leftUnit _ _
  | _, _, _, _, .rightUnit _ _ => rightUnit _ _
  | _, _, _, _, .hexagonatorForward _ _ _ => hexagonatorForward _ _ _
  | _, _, _, _, .hexagonatorReverse _ _ _ => hexagonatorReverse _ _ _
  | _, _, _, _, .syllepsis _ _ => syllepsis _ _

/-- The value of a paragraph: the pasting of the values of its cells.


-/
@[reducible]
def eval₂ : ∀ {a b : Word G.Obj} {f g : Sentence G.Hom a b}, G.Paragraph f g →
    (I.evalHom f ⟶ I.evalHom g)
  | _, _, _, _, .of η => I.hom₂ η
  | _, _, _, _, .id _ => 𝟙 _
  | _, _, _, _, .coh c => (I.evalCoherence c).hom
  | _, _, _, _, .cohInv c => (I.evalCoherence c).inv
  | _, _, _, _, .comp η θ => eval₂ η ≫ eval₂ θ
  | _, _, _, _, .whiskerLeft f η => I.evalHom f ◁ eval₂ η
  | _, _, _, _, .whiskerRight η h => eval₂ η ▷ I.evalHom h
  | _, _, _, _, .tensor η θ => tensorHom₂ (eval₂ η) (eval₂ θ)

end Interpretation

end SymmetricMonoidalComputad

/-- A symmetric monoidal presentation, or 3-computad: a 2-computad with a set of relations between
parallel paragraphs.


-/
structure SymmetricMonoidalPresentation extends SymmetricMonoidalComputad.{u} where
  /-- The generating relations. -/
  Rel : ∀ {a b : SymmetricMonoidalComputad.Word Obj}
    {f g : SymmetricMonoidalComputad.Sentence Hom a b},
    toSymmetricMonoidalComputad.Paragraph f g → toSymmetricMonoidalComputad.Paragraph f g → Prop

namespace SymmetricMonoidalPresentation

open SymmetricMonoidalComputad

variable (P : SymmetricMonoidalPresentation.{u})

/-- A model of a presentation: an interpretation of its computad in which every relation holds.

-/
structure Model (M : Type t) [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M] extends
    P.toSymmetricMonoidalComputad.Interpretation M where
  /-- Related paragraphs have equal values. -/
  rel : ∀ {a b : Word P.Obj} {f g : Sentence P.Hom a b}
    {η θ : P.toSymmetricMonoidalComputad.Paragraph f g}, P.Rel η θ →
    toInterpretation.eval₂ η = toInterpretation.eval₂ θ

end SymmetricMonoidalPresentation

end Canon
