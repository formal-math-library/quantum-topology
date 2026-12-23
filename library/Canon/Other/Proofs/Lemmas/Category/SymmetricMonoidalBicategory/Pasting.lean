import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModel

/-!
# Pastings of a class of generating 2-morphisms

For a class of generating 2-morphisms of a presentation, the 2-morphisms of the presented
bicategory pasted from coherence cells and the generators of the class. The presentation with only
these generators, and the equations that hold between their pastings, presents this part of the
bicategory, so an isomorphism there gives an isomorphism pasted from the class.

## Main definitions

* `SymmetricMonoidalPresentation.GeneratorClass`, `Free.IsPastingOf`, `Free.IsPastingIso`.
* `SymmetricMonoidalPresentation.restrict`: the presentation on a class of generators.

## Main results

* `SymmetricMonoidalPresentation.Free.exists_isPastingIso`: isomorphic sentences of the restricted
  presentation are isomorphic by pastings of the class.
-/

namespace Canon.SymmetricMonoidalPresentation

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad

universe u

variable {P : SymmetricMonoidalPresentation.{u}}

variable (P) in
/-- A class of generating 2-morphisms. -/
abbrev GeneratorClass : Type u :=
  ∀ ⦃a b : Word P.Obj⦄ ⦃f g : Sentence P.Hom a b⦄, P.Hom₂ f g → Prop

/-- The computad with the 2-morphism generators of a class alone. -/
@[reducible]
def restrictComputad (p : GeneratorClass P) : SymmetricMonoidalComputad.{u} where
  Obj := P.Obj
  Hom := P.Hom
  Hom₂ f g := {η : P.Hom₂ f g // p η}

variable {p : GeneratorClass P}

/-- A coherence cell read among all generators. -/
def includeCoherence {a b : Word (restrictComputad p).Obj}
    {f g : Sentence (restrictComputad p).Hom a b} :
    (restrictComputad p).Coherence f g → P.toSymmetricMonoidalComputad.Coherence f g
  | .identity f => Coherence.identity (G := P.toSymmetricMonoidalComputad) f
  | .compAssoc f g h => Coherence.compAssoc (G := P.toSymmetricMonoidalComputad) f g h
  | .idComp f => Coherence.idComp (G := P.toSymmetricMonoidalComputad) f
  | .compId f => Coherence.compId (G := P.toSymmetricMonoidalComputad) f
  | .tensorId a b => Coherence.tensorId (G := P.toSymmetricMonoidalComputad) a b
  | .tensorComp f g f' g' => Coherence.tensorComp (G := P.toSymmetricMonoidalComputad) f g f' g'
  | .idUnit a => Coherence.idUnit (G := P.toSymmetricMonoidalComputad) a
  | .idCounit a => Coherence.idCounit (G := P.toSymmetricMonoidalComputad) a
  | .assocUnit a b c => Coherence.assocUnit (G := P.toSymmetricMonoidalComputad) a b c
  | .assocCounit a b c => Coherence.assocCounit (G := P.toSymmetricMonoidalComputad) a b c
  | .leftUnitorUnit a => Coherence.leftUnitorUnit (G := P.toSymmetricMonoidalComputad) a
  | .leftUnitorCounit a => Coherence.leftUnitorCounit (G := P.toSymmetricMonoidalComputad) a
  | .rightUnitorUnit a => Coherence.rightUnitorUnit (G := P.toSymmetricMonoidalComputad) a
  | .rightUnitorCounit a => Coherence.rightUnitorCounit (G := P.toSymmetricMonoidalComputad) a
  | .braidingUnit a b => Coherence.braidingUnit (G := P.toSymmetricMonoidalComputad) a b
  | .braidingCounit a b => Coherence.braidingCounit (G := P.toSymmetricMonoidalComputad) a b
  | .assocNat f g h => Coherence.assocNat (G := P.toSymmetricMonoidalComputad) f g h
  | .leftUnitorNat f => Coherence.leftUnitorNat (G := P.toSymmetricMonoidalComputad) f
  | .rightUnitorNat f => Coherence.rightUnitorNat (G := P.toSymmetricMonoidalComputad) f
  | .braidingNat f g => Coherence.braidingNat (G := P.toSymmetricMonoidalComputad) f g
  | .pentagonator a b c d => Coherence.pentagonator (G := P.toSymmetricMonoidalComputad) a b c d
  | .middleUnit a b => Coherence.middleUnit (G := P.toSymmetricMonoidalComputad) a b
  | .leftUnit a b => Coherence.leftUnit (G := P.toSymmetricMonoidalComputad) a b
  | .rightUnit a b => Coherence.rightUnit (G := P.toSymmetricMonoidalComputad) a b
  | .hexagonatorForward a b c =>
      Coherence.hexagonatorForward (G := P.toSymmetricMonoidalComputad) a b c
  | .hexagonatorReverse a b c =>
      Coherence.hexagonatorReverse (G := P.toSymmetricMonoidalComputad) a b c
  | .syllepsis a b => Coherence.syllepsis (G := P.toSymmetricMonoidalComputad) a b

/-- A paragraph read among all generators. -/
def includeParagraph {a b : Word (restrictComputad p).Obj}
    {f g : Sentence (restrictComputad p).Hom a b} :
    (restrictComputad p).Paragraph f g → P.toSymmetricMonoidalComputad.Paragraph f g
  | .of η => .of η.1
  | .id f => Paragraph.id (G := P.toSymmetricMonoidalComputad) f
  | .coh c => .coh (includeCoherence c)
  | .cohInv c => .cohInv (includeCoherence c)
  | .comp η θ => .comp (includeParagraph η) (includeParagraph θ)
  | .whiskerLeft f η =>
      Paragraph.whiskerLeft (G := P.toSymmetricMonoidalComputad) f (includeParagraph η)
  | .whiskerRight η h =>
      Paragraph.whiskerRight (G := P.toSymmetricMonoidalComputad) (includeParagraph η) h
  | .tensor η θ => .tensor (includeParagraph η) (includeParagraph θ)

/-- A coherence cell read among the generators of the class. -/
def restrictCoherence {a b : Word P.Obj} {f g : Sentence P.Hom a b} :
    P.toSymmetricMonoidalComputad.Coherence f g → (restrictComputad p).Coherence f g
  | .identity f => Coherence.identity (G := restrictComputad p) f
  | .compAssoc f g h => Coherence.compAssoc (G := restrictComputad p) f g h
  | .idComp f => Coherence.idComp (G := restrictComputad p) f
  | .compId f => Coherence.compId (G := restrictComputad p) f
  | .tensorId a b => Coherence.tensorId (G := restrictComputad p) a b
  | .tensorComp f g f' g' => Coherence.tensorComp (G := restrictComputad p) f g f' g'
  | .idUnit a => Coherence.idUnit (G := restrictComputad p) a
  | .idCounit a => Coherence.idCounit (G := restrictComputad p) a
  | .assocUnit a b c => Coherence.assocUnit (G := restrictComputad p) a b c
  | .assocCounit a b c => Coherence.assocCounit (G := restrictComputad p) a b c
  | .leftUnitorUnit a => Coherence.leftUnitorUnit (G := restrictComputad p) a
  | .leftUnitorCounit a => Coherence.leftUnitorCounit (G := restrictComputad p) a
  | .rightUnitorUnit a => Coherence.rightUnitorUnit (G := restrictComputad p) a
  | .rightUnitorCounit a => Coherence.rightUnitorCounit (G := restrictComputad p) a
  | .braidingUnit a b => Coherence.braidingUnit (G := restrictComputad p) a b
  | .braidingCounit a b => Coherence.braidingCounit (G := restrictComputad p) a b
  | .assocNat f g h => Coherence.assocNat (G := restrictComputad p) f g h
  | .leftUnitorNat f => Coherence.leftUnitorNat (G := restrictComputad p) f
  | .rightUnitorNat f => Coherence.rightUnitorNat (G := restrictComputad p) f
  | .braidingNat f g => Coherence.braidingNat (G := restrictComputad p) f g
  | .pentagonator a b c d => Coherence.pentagonator (G := restrictComputad p) a b c d
  | .middleUnit a b => Coherence.middleUnit (G := restrictComputad p) a b
  | .leftUnit a b => Coherence.leftUnit (G := restrictComputad p) a b
  | .rightUnit a b => Coherence.rightUnit (G := restrictComputad p) a b
  | .hexagonatorForward a b c => Coherence.hexagonatorForward (G := restrictComputad p) a b c
  | .hexagonatorReverse a b c => Coherence.hexagonatorReverse (G := restrictComputad p) a b c
  | .syllepsis a b => Coherence.syllepsis (G := restrictComputad p) a b

/-- Reading back a coherence cell of the class. -/
theorem includeCoherence_restrictCoherence {a b : Word P.Obj} {f g : Sentence P.Hom a b} :
    ∀ c : P.toSymmetricMonoidalComputad.Coherence f g,
      includeCoherence (restrictCoherence (p := p) c) = c
  | .identity f => rfl
  | .compAssoc f g h => rfl
  | .idComp f => rfl
  | .compId f => rfl
  | .tensorId a b => rfl
  | .tensorComp f g f' g' => rfl
  | .idUnit a => rfl
  | .idCounit a => rfl
  | .assocUnit a b c => rfl
  | .assocCounit a b c => rfl
  | .leftUnitorUnit a => rfl
  | .leftUnitorCounit a => rfl
  | .rightUnitorUnit a => rfl
  | .rightUnitorCounit a => rfl
  | .braidingUnit a b => rfl
  | .braidingCounit a b => rfl
  | .assocNat f g h => rfl
  | .leftUnitorNat f => rfl
  | .rightUnitorNat f => rfl
  | .braidingNat f g => rfl
  | .pentagonator a b c d => rfl
  | .middleUnit a b => rfl
  | .leftUnit a b => rfl
  | .rightUnit a b => rfl
  | .hexagonatorForward a b c => rfl
  | .hexagonatorReverse a b c => rfl
  | .syllepsis a b => rfl

variable (p) in
/-- The presentation on a class of generators, with the equations that hold between their
pastings. -/
@[reducible]
def restrict : SymmetricMonoidalPresentation.{u} where
  toSymmetricMonoidalComputad := restrictComputad p
  Rel {a b f g} η θ := Free.cellMk (P := P) (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g)
      (includeParagraph η) = Free.cellMk (includeParagraph θ)

namespace Free

universe w v t

variable {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The values of the generators of a class in a model. -/
@[reducible]
def restrictInterpretation (I : P.Model M) : (restrictComputad p).Interpretation M where
  obj := I.obj
  hom := I.hom
  hom₂ η := I.hom₂ η.1

/-- A paragraph of the class has the value of the paragraph among all generators. -/
theorem eval₂_includeParagraph (I : P.Model M) {a b : Word (restrictComputad p).Obj}
    {f g : Sentence (restrictComputad p).Hom a b}
    (η : (restrictComputad p).Paragraph f g) :
    I.toInterpretation.eval₂ (includeParagraph η) = (restrictInterpretation I).eval₂ η := by
  induction η with
  | coh c => cases c <;> rfl
  | cohInv c => cases c <;> rfl
  | comp η θ ihη ihθ => exact congrArg₂ (· ≫ ·) ihη ihθ
  | whiskerLeft f η ih => exact congrArg (I.toInterpretation.evalHom f ◁ ·) ih
  | whiskerRight η h ih => exact congrArg (· ▷ I.toInterpretation.evalHom h) ih
  | tensor η θ ihη ihθ => exact congrArg₂ (fun x y ↦ tensorHom₂ x y) ihη ihθ
  | _ => rfl

/-- A model restricts to the presentation on a class. -/
def restrictModel (I : P.Model M) : (restrict p).Model M where
  toInterpretation := restrictInterpretation I
  rel h := (eval₂_includeParagraph I _).symm.trans
    ((congrArg (evalCell I) h).trans (eval₂_includeParagraph I _))

/-- A class of paragraphs read among all generators. -/
def includeCell {a b : Free P} {f g : a ⟶ b}
    (η : @Quiver.Hom ((Free.mk (P := restrict p) a.word) ⟶ Free.mk b.word) _ f g) : f ⟶ g :=
  Quotient.lift (fun θ => cellMk (includeParagraph θ))
    (fun θ θ' h => cell_eq fun _ _ _ I => (eval₂_includeParagraph I θ).trans
      (Eq.trans (eval_eq (P := restrict p) (a := Free.mk a.word) (b := Free.mk b.word) (f := f)
        (g := g) h (restrictModel I)) (eval₂_includeParagraph I θ').symm)) η

variable (p) in
/-- The 2-morphisms pasted from coherence cells and the generators of a class. -/
inductive IsPastingOf : ∀ {a b : Free P} {f g : a ⟶ b}, (f ⟶ g) → Prop
  /-- A generator of the class. -/
  | of {a b : Free P} {f g : a ⟶ b} {η : P.Hom₂ f g} (h : p η) : IsPastingOf (ofHom₂ η)
  /-- A coherence cell. -/
  | coh {a b : Free P} {f g : a ⟶ b} (c : P.toSymmetricMonoidalComputad.Coherence f g) :
      IsPastingOf (cohIso c).hom
  /-- The inverse of a coherence cell. -/
  | cohInv {a b : Free P} {f g : a ⟶ b} (c : P.toSymmetricMonoidalComputad.Coherence f g) :
      IsPastingOf (cohIso c).inv
  /-- An identity. -/
  | id {a b : Free P} (f : a ⟶ b) : IsPastingOf (𝟙 f)
  /-- A composite. -/
  | comp {a b : Free P} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h} (hη : IsPastingOf η)
      (hθ : IsPastingOf θ) : IsPastingOf (η ≫ θ)
  /-- Whiskering on the left. -/
  | whiskerLeft {a b c : Free P} (f : a ⟶ b) {g h : b ⟶ c} {η : g ⟶ h} (hη : IsPastingOf η) :
      IsPastingOf (f ◁ η)
  /-- Whiskering on the right. -/
  | whiskerRight {a b c : Free P} {f g : a ⟶ b} {η : f ⟶ g} (hη : IsPastingOf η) (h : b ⟶ c) :
      IsPastingOf (η ▷ h)
  /-- A tensor product. -/
  | tensor {a a' b b' : Free P} {f g : a ⟶ a'} {f' g' : b ⟶ b'} {η : f ⟶ g} {θ : f' ⟶ g'}
      (hη : IsPastingOf η) (hθ : IsPastingOf θ) : IsPastingOf (tensorHom₂ η θ)

/-- A paragraph of the class gives a pasting of the class. -/
theorem isPastingOf_includeParagraph {a b : Word (restrictComputad p).Obj}
    {f g : Sentence (restrictComputad p).Hom a b}
    (η : (restrictComputad p).Paragraph f g) :
    IsPastingOf p (cellMk (P := P) (a := ⟨a⟩) (b := ⟨b⟩) (f := f) (g := g) (includeParagraph η)) :=
        by
  induction η with
  | of η => exact .of η.2
  | id f => exact .id _
  | coh c => exact .coh _
  | cohInv c => exact .cohInv _
  | comp η θ ihη ihθ => exact ihη.comp ihθ
  | whiskerLeft f η ih => exact ih.whiskerLeft _
  | whiskerRight η h ih => exact ih.whiskerRight _
  | tensor η θ ihη ihθ => exact ihη.tensor ihθ

/-- A pasting of the class is the class of a paragraph of it. -/
theorem IsPastingOf.exists_paragraph {a b : Free P} {f g : a ⟶ b} {η : f ⟶ g}
    (h : IsPastingOf p η) : ∃ θ : (restrictComputad p).Paragraph f g,
      η = cellMk (includeParagraph θ) := by
  induction h with
  | of h => exact ⟨.of ⟨_, h⟩, rfl⟩
  | id f => exact ⟨Paragraph.id (G := restrictComputad p) f, rfl⟩
  | coh c =>
    exact ⟨.coh (restrictCoherence c), congrArg cellMk (congrArg _
      (includeCoherence_restrictCoherence c).symm)⟩
  | cohInv c =>
    exact ⟨.cohInv (restrictCoherence c), congrArg cellMk (congrArg _
      (includeCoherence_restrictCoherence c).symm)⟩
  | comp _ _ ihη ihθ =>
    obtain ⟨η, rfl⟩ := ihη; obtain ⟨θ, rfl⟩ := ihθ
    exact ⟨.comp η θ, rfl⟩
  | whiskerLeft f _ ih =>
    obtain ⟨η, rfl⟩ := ih
    exact ⟨Paragraph.whiskerLeft (G := restrictComputad p) f η, rfl⟩
  | whiskerRight _ h ih =>
    obtain ⟨η, rfl⟩ := ih
    exact ⟨Paragraph.whiskerRight (G := restrictComputad p) η h, rfl⟩
  | tensor _ _ ihη ihθ =>
    obtain ⟨η, rfl⟩ := ihη; obtain ⟨θ, rfl⟩ := ihθ
    exact ⟨.tensor η θ, rfl⟩

/-- A 2-morphism of the restricted presentation gives a pasting of the class. -/
theorem isPastingOf_includeCell {a b : Free P} {f g : a ⟶ b}
    (η : @Quiver.Hom ((Free.mk (P := restrict p) a.word) ⟶ Free.mk b.word) _ f g) :
    IsPastingOf p (includeCell η) :=
  Quotient.inductionOn η fun θ => isPastingOf_includeParagraph θ

variable (p) in
/-- The isomorphisms pasted, with their inverses, from a class. -/
structure IsPastingIso {a b : Free P} {f g : a ⟶ b} (i : f ≅ g) : Prop where
  /-- The isomorphism. -/
  hom : IsPastingOf p i.hom
  /-- Its inverse. -/
  inv : IsPastingOf p i.inv

/-- Isomorphic sentences of the restricted presentation are isomorphic by pastings of the class. -/
theorem exists_isPastingIso {a b : Free P} {f g : a ⟶ b}
    (i : @Iso ((Free.mk (P := restrict p) a.word) ⟶ Free.mk b.word) _ f g) :
    ∃ j : f ≅ g, IsPastingIso p j := by
  obtain ⟨η, hη⟩ := Quotient.exists_rep i.hom
  obtain ⟨θ, hθ⟩ := Quotient.exists_rep i.inv
  have h₁ := congrArg (includeCell (a := a) (b := b) (f := f) (g := f)) i.hom_inv_id
  have h₂ := congrArg (includeCell (a := a) (b := b) (f := g) (g := g)) i.inv_hom_id
  rw [← hη, ← hθ] at h₁ h₂
  exact ⟨⟨cellMk (includeParagraph η), cellMk (includeParagraph θ), h₁, h₂⟩,
    isPastingOf_includeParagraph η, isPastingOf_includeParagraph θ⟩

end Free

end Canon.SymmetricMonoidalPresentation
