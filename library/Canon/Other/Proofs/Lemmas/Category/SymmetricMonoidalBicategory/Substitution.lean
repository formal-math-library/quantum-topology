import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Computad
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# Substitution of sentences for generators

Replacing each generating 1-morphism of a computad by a sentence over other generators turns
sentences and coherence cells into sentences and coherence cells. When the values of the
generators are isomorphic to those of the sentences replacing them, so are the values of all
sentences, and the isomorphisms commute with the values of coherence cells, hence with the values
of paragraphs as soon as they do so with the generating 2-morphisms.

## Main definitions

* `SymmetricMonoidalComputad.Sentence.substitute`,
  `SymmetricMonoidalComputad.substituteCoherence`,
  `SymmetricMonoidalComputad.substituteIso`.

## Main results

* `SymmetricMonoidalComputad.exists_substitute`: each paragraph has a substituted one whose value
  is conjugate to its own.
-/

namespace Canon.SymmetricMonoidalComputad

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe u w v t

variable {O : Type u} {H H' : Word O → Word O → Type u}
  (s : ∀ {a b : Word O}, H a b → Sentence H' a b)

/-- A sentence with each generator replaced by a sentence over other generators. -/
@[reducible]
def Sentence.substitute : ∀ {a b : Word O}, Sentence H a b → Sentence H' a b
  | _, _, .of f => s f
  | _, _, .id a => .id a
  | _, _, .idInv a => .idInv a
  | _, _, .assoc a b c => .assoc a b c
  | _, _, .assocInv a b c => .assocInv a b c
  | _, _, .leftUnitor a => .leftUnitor a
  | _, _, .leftUnitorInv a => .leftUnitorInv a
  | _, _, .rightUnitor a => .rightUnitor a
  | _, _, .rightUnitorInv a => .rightUnitorInv a
  | _, _, .braiding a b => .braiding a b
  | _, _, .braidingInv a b => .braidingInv a b
  | _, _, .comp f g => .comp (Sentence.substitute f) (Sentence.substitute g)
  | _, _, .tensor f g => .tensor (Sentence.substitute f) (Sentence.substitute g)

variable {C : ∀ {a b : Word O}, Sentence H a b → Sentence H a b → Type u}
  {C' : ∀ {a b : Word O}, Sentence H' a b → Sentence H' a b → Type u}

/-- A coherence cell with the generators replaced. -/
def substituteCoherence : ∀ {a b : Word O} {f g : Sentence H a b},
    (SymmetricMonoidalComputad.mk O H C).Coherence f g →
      (SymmetricMonoidalComputad.mk O H' C').Coherence (f.substitute s) (g.substitute s)
  | _, _, _, _, .identity _ => Coherence.identity (G := .mk O H' C') _
  | _, _, _, _, .compAssoc _ _ _ => Coherence.compAssoc (G := .mk O H' C') _ _ _
  | _, _, _, _, .idComp _ => Coherence.idComp (G := .mk O H' C') _
  | _, _, _, _, .compId _ => Coherence.compId (G := .mk O H' C') _
  | _, _, _, _, .tensorId a b => Coherence.tensorId (G := .mk O H' C') a b
  | _, _, _, _, .tensorComp _ _ _ _ => Coherence.tensorComp (G := .mk O H' C') _ _ _ _
  | _, _, _, _, .idUnit a => Coherence.idUnit (G := .mk O H' C') a
  | _, _, _, _, .idCounit a => Coherence.idCounit (G := .mk O H' C') a
  | _, _, _, _, .assocUnit a b c => Coherence.assocUnit (G := .mk O H' C') a b c
  | _, _, _, _, .assocCounit a b c => Coherence.assocCounit (G := .mk O H' C') a b c
  | _, _, _, _, .leftUnitorUnit a => Coherence.leftUnitorUnit (G := .mk O H' C') a
  | _, _, _, _, .leftUnitorCounit a => Coherence.leftUnitorCounit (G := .mk O H' C') a
  | _, _, _, _, .rightUnitorUnit a => Coherence.rightUnitorUnit (G := .mk O H' C') a
  | _, _, _, _, .rightUnitorCounit a => Coherence.rightUnitorCounit (G := .mk O H' C') a
  | _, _, _, _, .braidingUnit a b => Coherence.braidingUnit (G := .mk O H' C') a b
  | _, _, _, _, .braidingCounit a b => Coherence.braidingCounit (G := .mk O H' C') a b
  | _, _, _, _, .assocNat _ _ _ => Coherence.assocNat (G := .mk O H' C') _ _ _
  | _, _, _, _, .leftUnitorNat _ => Coherence.leftUnitorNat (G := .mk O H' C') _
  | _, _, _, _, .rightUnitorNat _ => Coherence.rightUnitorNat (G := .mk O H' C') _
  | _, _, _, _, .braidingNat _ _ => Coherence.braidingNat (G := .mk O H' C') _ _
  | _, _, _, _, .pentagonator a b c d => Coherence.pentagonator (G := .mk O H' C') a b c d
  | _, _, _, _, .middleUnit a b => Coherence.middleUnit (G := .mk O H' C') a b
  | _, _, _, _, .leftUnit a b => Coherence.leftUnit (G := .mk O H' C') a b
  | _, _, _, _, .rightUnit a b => Coherence.rightUnit (G := .mk O H' C') a b
  | _, _, _, _, .hexagonatorForward a b c => Coherence.hexagonatorForward (G := .mk O H' C') a b c
  | _, _, _, _, .hexagonatorReverse a b c => Coherence.hexagonatorReverse (G := .mk O H' C') a b c
  | _, _, _, _, .syllepsis a b => Coherence.syllepsis (G := .mk O H' C') a b

variable {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {obj : O → M}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)}
  {hom' : ∀ {a b : Word O}, H' a b → (a.eval obj ⟶ b.eval obj)}
  (κ : ∀ {a b : Word O} (f : H a b), hom f ≅ (s f).eval obj hom')

/-- The values of a sentence before and after substitution, isomorphic when those of the
generators are. -/
@[reducible]
def substituteIso : ∀ {a b : Word O} (f : Sentence H a b),
    f.eval obj hom ≅ (f.substitute s).eval obj hom'
  | _, _, .of f => κ f
  | _, _, .id _ => Iso.refl _
  | _, _, .idInv _ => Iso.refl _
  | _, _, .assoc _ _ _ => Iso.refl _
  | _, _, .assocInv _ _ _ => Iso.refl _
  | _, _, .leftUnitor _ => Iso.refl _
  | _, _, .leftUnitorInv _ => Iso.refl _
  | _, _, .rightUnitor _ => Iso.refl _
  | _, _, .rightUnitorInv _ => Iso.refl _
  | _, _, .braiding _ _ => Iso.refl _
  | _, _, .braidingInv _ _ => Iso.refl _
  | _, _, .comp f g =>
    whiskerRightIso (substituteIso f) _ ≪≫ whiskerLeftIso _ (substituteIso g)
  | _, _, .tensor f g => tensorIso (substituteIso f) (substituteIso g)

variable {hom₂ : ∀ {a b : Word O} {f g : Sentence H a b}, C f g →
    (f.eval obj hom ⟶ g.eval obj hom)}
  {hom₂' : ∀ {a b : Word O} {f g : Sentence H' a b}, C' f g →
    (f.eval obj hom' ⟶ g.eval obj hom')}

/-- The tensor product of two identity 2-morphisms, written by the functor, is an identity. -/
theorem map₂_id_prod {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b') :
    tensor.map₂ (𝟙 f ×ₘ 𝟙 g) = 𝟙 (tensorHom f g) :=
  HomFunctor.tensorHom₂_id f g

/-- The comparison of composites of tensor products is natural. -/
theorem mapComp_natural {a₁ a₂ a₃ b₁ b₂ b₃ : M} {f f₁ : a₁ ⟶ a₂} {g g₁ : b₁ ⟶ b₂}
    {f' f₁' : a₂ ⟶ a₃} {g' g₁' : b₂ ⟶ b₃} (η : f ⟶ f₁) (θ : g ⟶ g₁) (η' : f' ⟶ f₁')
    (θ' : g' ⟶ g₁') :
    (tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom ≫
        (tensorHom₂ η θ ▷ tensorHom f' g' ≫ tensorHom f₁ g₁ ◁ tensorHom₂ η' θ') =
      tensorHom₂ (η ▷ f' ≫ f₁ ◁ η') (θ ▷ g' ≫ g₁ ◁ θ') ≫
        (tensor.mapComp (f₁ ×ₘ g₁) (f₁' ×ₘ g₁')).hom := by
  have h := HomFunctor.tensorComp_natural η θ η' θ'
  simp only [Iso.symm_hom] at h
  rw [← cancel_mono (tensor.mapComp (f₁ ×ₘ g₁) (f₁' ×ₘ g₁')).inv, Category.assoc]
  simp only [Category.assoc, h]
  simp

/-- Only the second factor of a composite need be changed. -/
theorem refl_whiskerRight_trans {B : Type*} [Bicategory B] {a b c : B} (f : a ⟶ b)
    {g g' : b ⟶ c} (i : g ≅ g') :
    whiskerRightIso (Iso.refl f) g ≪≫ whiskerLeftIso f i = whiskerLeftIso f i := by
  ext; simp

/-- Only the first factor of a composite need be changed. -/
theorem trans_whiskerLeft_refl {B : Type*} [Bicategory B] {a b c : B} {f f' : a ⟶ b}
    (i : f ≅ f') (g : b ⟶ c) :
    whiskerRightIso i g ≪≫ whiskerLeftIso f' (Iso.refl g) = whiskerRightIso i g := by
  ext; simp

set_option maxHeartbeats 1000000 in
-- Each case unfolds the values of a coherence cell.
/-- The isomorphisms of substitution commute with coherence cells. -/
theorem substituteIso_coherence : ∀ {a b : Word O} {f g : Sentence H a b}
    (c : (SymmetricMonoidalComputad.mk O H C).Coherence f g),
    ((Interpretation.mk (G := .mk O H C) obj hom hom₂).evalCoherence c).hom ≫
        (substituteIso s κ g).hom =
      (substituteIso s κ f).hom ≫ ((Interpretation.mk (G := .mk O H' C') obj hom'
        hom₂').evalCoherence (substituteCoherence s c)).hom
  | _, _, _, _, .identity _ => by simp [substituteCoherence]
  | _, _, _, _, .compAssoc _ _ _ => by simp [substituteCoherence]
  | _, _, _, _, .idComp _ => by simp [substituteCoherence]
  | _, _, _, _, .compId _ => by simp [substituteCoherence]
  | _, _, _, _, .tensorId _ _ => by
      simp [substituteCoherence]
      repeat erw [map₂_id_prod]
      simp
  | _, _, _, _, .tensorComp f g f' g' => by
    exact (CommSq.horiz_inv ⟨mapComp_natural (substituteIso s κ f).hom (substituteIso s κ g).hom
      (substituteIso s κ f').hom (substituteIso s κ g').hom⟩).w
  | _, _, _, _, .idUnit _ => by simp [substituteCoherence]
  | _, _, _, _, .idCounit _ => by simp [substituteCoherence]
  | _, _, _, _, .assocUnit _ _ _ => by simp [substituteCoherence]
  | _, _, _, _, .assocCounit _ _ _ => by simp [substituteCoherence]
  | _, _, _, _, .leftUnitorUnit _ => by simp [substituteCoherence]
  | _, _, _, _, .leftUnitorCounit _ => by simp [substituteCoherence]
  | _, _, _, _, .rightUnitorUnit _ => by simp [substituteCoherence]
  | _, _, _, _, .rightUnitorCounit _ => by simp [substituteCoherence]
  | _, _, _, _, .braidingUnit _ _ => by simp [substituteCoherence]
  | _, _, _, _, .braidingCounit _ _ => by simp [substituteCoherence]
  | _, _, _, _, .assocNat f g h => by
    have := SymmetricMonoidalBicategory.isTransformation.associatorNat_natural
      (substituteIso s κ f).hom (substituteIso s κ g).hom (substituteIso s κ h).hom
    simpa [substituteCoherence] using (CommSq.horiz_inv ⟨this.symm⟩).w
  | _, _, _, _, .leftUnitorNat f => by
    have := SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_natural
      (substituteIso s κ f).hom
    simpa [substituteCoherence] using (CommSq.horiz_inv ⟨this.symm⟩).w
  | _, _, _, _, .rightUnitorNat f => by
    have := SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_natural
      (substituteIso s κ f).hom
    simpa [substituteCoherence] using (CommSq.horiz_inv ⟨this.symm⟩).w
  | _, _, _, _, .braidingNat f g => by
    have := SymmetricMonoidalBicategory.isTransformation.braidingNat_natural
      (substituteIso s κ f).hom (substituteIso s κ g).hom
    simpa [substituteCoherence] using (CommSq.horiz_inv ⟨this.symm⟩).w
  | _, _, _, _, .pentagonator _ _ _ _ => by
      simp [substituteCoherence]
      repeat erw [map₂_id_prod]
      simp
  | _, _, _, _, .middleUnit _ _ => by
      simp [substituteCoherence]
      repeat erw [map₂_id_prod]
      simp
  | _, _, _, _, .leftUnit _ _ => by
      simp [substituteCoherence]
      repeat erw [map₂_id_prod]
      simp
  | _, _, _, _, .rightUnit _ _ => by
      simp [substituteCoherence]
      repeat erw [map₂_id_prod]
      simp
  | _, _, _, _, .hexagonatorForward _ _ _ => by
      simp [substituteCoherence]
      repeat erw [map₂_id_prod]
      simp
  | _, _, _, _, .hexagonatorReverse _ _ _ => by
      simp [substituteCoherence]
      repeat erw [map₂_id_prod]
      simp
  | _, _, _, _, .syllepsis _ _ => by simp [substituteCoherence]

variable (t : ∀ {a b : Word O} {f g : Sentence H a b}, C f g →
  (SymmetricMonoidalComputad.mk O H' C').Paragraph (f.substitute s) (g.substitute s))

/-- A paragraph with the generators replaced by sentences and paragraphs. -/
def substituteParagraph : ∀ {a b : Word O} {f g : Sentence H a b},
    (SymmetricMonoidalComputad.mk O H C).Paragraph f g →
      (SymmetricMonoidalComputad.mk O H' C').Paragraph (f.substitute s) (g.substitute s)
  | _, _, _, _, .of η => t η
  | _, _, _, _, .id f => .id _
  | _, _, _, _, .coh c => .coh (substituteCoherence s c)
  | _, _, _, _, .cohInv c => .cohInv (substituteCoherence s c)
  | _, _, _, _, .comp η θ => .comp (substituteParagraph η) (substituteParagraph θ)
  | _, _, _, _, .whiskerLeft f η =>
    Paragraph.whiskerLeft (G := .mk O H' C') (f.substitute s) (substituteParagraph η)
  | _, _, _, _, .whiskerRight η h =>
    Paragraph.whiskerRight (G := .mk O H' C') (substituteParagraph η) (h.substitute s)
  | _, _, _, _, .tensor η θ => .tensor (substituteParagraph η) (substituteParagraph θ)

/-- If the values of the generating 2-morphisms are conjugate to those of the paragraphs replacing
them, so are the values of all paragraphs. -/
theorem eval₂_substituteParagraph (hgen : ∀ {a b : Word O} {f g : Sentence H a b} (η : C f g),
      hom₂ η ≫ (substituteIso s κ g).hom = (substituteIso s κ f).hom ≫
        (Interpretation.mk (G := .mk O H' C') obj hom' hom₂').eval₂ (t η)) :
    ∀ {a b : Word O} {f g : Sentence H a b}
      (P : (SymmetricMonoidalComputad.mk O H C).Paragraph f g),
    (Interpretation.mk (G := .mk O H C) obj hom hom₂).eval₂ P ≫ (substituteIso s κ g).hom =
      (substituteIso s κ f).hom ≫
        (Interpretation.mk (G := .mk O H' C') obj hom' hom₂').eval₂ (substituteParagraph s t P)
  | _, _, _, _, .of η => hgen η
  | _, _, _, _, .id f => by simp [substituteParagraph]
  | _, _, _, _, .coh c => substituteIso_coherence s κ c
  | _, _, _, _, .cohInv c => by
    have h := substituteIso_coherence s κ (hom₂ := hom₂) (hom₂' := hom₂') c
    simp only [substituteParagraph]
    rw [← cancel_epi ((Interpretation.mk (G := .mk O H C) obj hom hom₂).evalCoherence c).hom,
      Iso.hom_inv_id_assoc, reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  | _, _, _, _, .comp η θ => by
    simp only [substituteParagraph, Category.assoc, eval₂_substituteParagraph hgen θ,
      reassoc_of% eval₂_substituteParagraph hgen η]
  | _, _, _, _, .whiskerLeft f η => by
    simp only [substituteParagraph, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc]
    rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp, eval₂_substituteParagraph hgen η,
      Bicategory.whiskerLeft_comp]
  | _, _, _, _, .whiskerRight η h => by
    simp only [substituteParagraph, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc]
    rw [← comp_whiskerRight_assoc, eval₂_substituteParagraph hgen η, comp_whiskerRight_assoc,
      ← whisker_exchange]
  | _, _, _, _, .tensor η θ =>
    ((HomFunctor.tensorHom₂_comp _ _ _ _).symm.trans
      ((congrArg₂ (fun x y => tensorHom₂ x y) (eval₂_substituteParagraph hgen η)
        (eval₂_substituteParagraph hgen θ)).trans (HomFunctor.tensorHom₂_comp _ _ _ _)))

omit t in
/-- If the generating 2-morphisms have substituted paragraphs with conjugate values, so has every
paragraph. -/
theorem exists_substitute (hgen : ∀ {a b : Word O} {f g : Sentence H a b} (η : C f g),
      ∃ π : (SymmetricMonoidalComputad.mk O H' C').Paragraph (f.substitute s) (g.substitute s),
        hom₂ η ≫ (substituteIso s κ g).hom = (substituteIso s κ f).hom ≫
          (Interpretation.mk (G := .mk O H' C') obj hom' hom₂').eval₂ π)
    {a b : Word O} {f g : Sentence H a b}
    (P : (SymmetricMonoidalComputad.mk O H C).Paragraph f g) :
    ∃ π : (SymmetricMonoidalComputad.mk O H' C').Paragraph (f.substitute s) (g.substitute s),
      (Interpretation.mk (G := .mk O H C) obj hom hom₂).eval₂ P ≫ (substituteIso s κ g).hom =
        (substituteIso s κ f).hom ≫
          (Interpretation.mk (G := .mk O H' C') obj hom' hom₂').eval₂ π :=
  ⟨_, eval₂_substituteParagraph s κ (fun η => (hgen η).choose) (fun η => (hgen η).choose_spec) P⟩

/-- Isomorphic values of the generators give isomorphic values of a sentence. -/
def evalHomIso {hom₀ hom₁ : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)}
    (ι : ∀ {a b : Word O} (f : H a b), hom₀ f ≅ hom₁ f) {a b : Word O} (f : Sentence H a b) :
    f.eval obj hom₀ ≅ f.eval obj hom₁ :=
  substituteIso (hom' := hom₁) (fun f => Sentence.of f) ι f ≪≫
    (substituteIso (hom := hom₁) (hom' := hom₁) (fun f => Sentence.of f)
      (fun _ => Iso.refl _) f).symm

omit t in
/-- The isomorphism of values of a generator is the given one. -/
theorem evalHomIso_of {hom₀ hom₁ : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)}
    (ι : ∀ {a b : Word O} (f : H a b), hom₀ f ≅ hom₁ f) {a b : Word O} (f : H a b) :
    evalHomIso ι (.of f) = ι f :=
  Iso.trans_refl _

omit t in
/-- The isomorphism of values of a composite is made of those of its factors. -/
theorem evalHomIso_comp {hom₀ hom₁ : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)}
    (ι : ∀ {a b : Word O} (f : H a b), hom₀ f ≅ hom₁ f) {a b c : Word O} (f : Sentence H a b)
    (g : Sentence H b c) :
    evalHomIso ι (.comp f g) =
      whiskerRightIso (evalHomIso ι f) _ ≪≫ whiskerLeftIso _ (evalHomIso ι g) := by
  ext
  simp only [evalHomIso, substituteIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv,
    Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp]
  congr 1
  rw [← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.whiskerLeft_comp, whisker_exchange]

omit t in
/-- The isomorphism of values of a tensor product is the tensor product of those of its factors. -/
theorem evalHomIso_tensor {hom₀ hom₁ : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)}
    (ι : ∀ {a b : Word O} (f : H a b), hom₀ f ≅ hom₁ f) {a a' b b' : Word O}
    (f : Sentence H a a') (g : Sentence H b b') :
    evalHomIso ι (.tensor f g) = tensorIso (evalHomIso ι f) (evalHomIso ι g) := by
  ext
  exact (HomFunctor.tensorHom₂_comp _ _ _ _).symm

omit t in
/-- The isomorphisms of values of sentences commute with pastings of coherence cells. -/
theorem eval₂_natural {hom₀ hom₁ : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)}
    (ι : ∀ {a b : Word O} (f : H a b), hom₀ f ≅ hom₁ f) {a b : Word O} {f g : Sentence H a b}
    (P : (SymmetricMonoidalComputad.mk O H fun _ _ => PEmpty).Paragraph f g) :
    (Interpretation.mk (G := .mk O H fun _ _ => PEmpty) obj hom₀ fun η => η.elim).eval₂ P ≫
        (evalHomIso ι g).hom =
      (evalHomIso ι f).hom ≫
        (Interpretation.mk (G := .mk O H fun _ _ => PEmpty) obj hom₁ fun η => η.elim).eval₂ P := by
  have h₀ := eval₂_substituteParagraph (fun f => Sentence.of f) (hom' := hom₁) ι
    (C := fun _ _ => PEmpty) (C' := fun _ _ => PEmpty) (hom₂ := fun η => η.elim)
    (hom₂' := fun η => η.elim) (fun η => η.elim) (fun η => η.elim) P
  have h₁ := eval₂_substituteParagraph (fun f => Sentence.of f) (hom := hom₁) (hom' := hom₁)
    (fun _ => Iso.refl _) (C := fun _ _ => PEmpty) (C' := fun _ _ => PEmpty)
    (hom₂ := fun η => η.elim) (hom₂' := fun η => η.elim) (fun η => η.elim) (fun η => η.elim) P
  simp only [evalHomIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h₀, cancel_epi, Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]

end Canon.SymmetricMonoidalComputad
