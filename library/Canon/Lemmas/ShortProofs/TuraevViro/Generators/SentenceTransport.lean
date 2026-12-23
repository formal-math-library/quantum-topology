/-
A homomorphism carries the values of one model to those of another, sentence by sentence.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Classification.ParagraphTransfer

/-!
# Sentence by sentence comparison of a homomorphism with a model

Let `φ₀` and `φ` be models of a presentation and `Z` a homomorphism with the composite of the
homomorphism of `φ₀` and `Z` equivalent to the homomorphism of `φ`.  Then equivalences at the
words and invertible squares at the sentences compare the images under `Z` of the values in
`φ₀` with the values in `φ`; they commute with the values of all paragraphs and respect
composition of sentences.  On tensor products of words and on the unit word the equivalences
are, up to isomorphism, those of the factors and the identity.

## Main definitions

* `ShortProofs.TuraevViroExtended.SentenceTransport`: the comparison.

## Main results

* `ShortProofs.TuraevViroExtended.nonempty_sentenceTransport`: it exists.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ u

open CategoryTheory Bicategory BordismPresentation

namespace ShortProofs.TuraevViroExtended

variable {B : SymMonBicat.{w₂, v₂, u₂}} {N : SymMonBicat.{w₃, v₃, u₃}}
  (Z : SymmetricMonoidalHomomorphism B N) {P : SymmetricMonoidalPresentation.{u}}

/-- The comparison of the images under `Z` of the values in `φ₀` with the values in `φ`. -/
structure SentenceTransport (φ₀ : P.Model B) (φ : P.Model N) where
  /-- The equivalence at a word. -/
  app (a : FreeMonoidalCategory P.gen₀) : Z.obj (φ₀.word a) ⟶ φ.word a
  /-- It is an equivalence. -/
  isEquivalence_app (a : FreeMonoidalCategory P.gen₀) : Bicategory.IsEquivalence (app a)
  /-- The square at a sentence. -/
  nat {a b : FreeMonoidalCategory P.gen₀} (f : BinarySentence P.gen₁ a b) :
    Z.map (φ₀.sentence f) ≫ app b ≅ app a ≫ φ.sentence f
  /-- The squares commute with paragraphs. -/
  nat_paragraph {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p : Paragraph P.gen₂ f g) :
    Z.map₂ (φ₀.paragraph p) ▷ app b ≫ (nat g).hom = (nat f).hom ≫ app a ◁ φ.paragraph p
  /-- The square at a composite is the composite of the squares. -/
  nat_comp {a b d : FreeMonoidalCategory P.gen₀} (f : BinarySentence P.gen₁ a b)
    (h : BinarySentence P.gen₁ b d) :
    (nat (h.comp f)).hom = (Z.mapComp (φ₀.sentence f) (φ₀.sentence h)).hom ▷ app d ≫
      (α_ _ _ _).hom ≫ Z.map (φ₀.sentence f) ◁ (nat h).hom ≫ (α_ _ _ _).inv ≫
        (nat f).hom ▷ φ.sentence h ≫ (α_ _ _ _).hom
  /-- The equivalence at a tensor product of words is that of the factors. -/
  nonempty_app_tensor (a b : FreeMonoidalCategory P.gen₀) :
    Nonempty (Z.χApp (φ₀.word a) (φ₀.word b) ≫ app (a.tensor b) ≅
      N.monoidal.tensorHom (app a) (app b))
  /-- The equivalence at the unit word is the identity. -/
  nonempty_app_unit : Nonempty (Z.ι.hom ≫ app .unit ≅ 𝟙 _)

variable {F : SymMonBicat.{w₁, v₁, u₁}} {G : SymmetricMonoidalHomomorphism F B}
  {H : SymmetricMonoidalHomomorphism F N}

/-- The comparison for values given as families. -/
theorem exists_squares_of_isEquivalentTo {κ : P.Model F}
    (hG : G.IsStrict) (hH : H.IsStrict) (h : (G.comp Z).IsEquivalentTo H)
    (W : FreeMonoidalCategory P.gen₀ → B.carrier) (W' : FreeMonoidalCategory P.gen₀ → N.carrier)
    (S : ∀ a b, BinarySentence P.gen₁ a b → (W a ⟶ W b))
    (S' : ∀ a b, BinarySentence P.gen₁ a b → (W' a ⟶ W' b))
    (Q : ∀ a b (f g : BinarySentence P.gen₁ a b), Paragraph P.gen₂ f g → (S a b f ⟶ S a b g))
    (Q' : ∀ a b (f g : BinarySentence P.gen₁ a b), Paragraph P.gen₂ f g → (S' a b f ⟶ S' a b g))
    (hW : ∀ a, G.obj (κ.word a) = W a) (hW' : ∀ a, H.obj (κ.word a) = W' a)
    (hS : ∀ a b f, G.map (κ.sentence f) ≍ S a b f) (hS' : ∀ a b f, H.map (κ.sentence f) ≍ S' a b f)
    (hQ : ∀ a b f g p, G.map₂ (κ.paragraph p) ≍ Q a b f g p)
    (hQ' : ∀ a b f g p, H.map₂ (κ.paragraph p) ≍ Q' a b f g p)
    (hc : ∀ a b d f h, S a d (BinarySentence.comp h f) = S a b f ≫ S b d h)
    (hc' : ∀ a b d f h, S' a d (BinarySentence.comp h f) = S' a b f ≫ S' b d h)
    (ht : ∀ a b, B.monoidal.tensorObj (W a) (W b) = W (a.tensor b))
    (ht' : ∀ a b, N.monoidal.tensorObj (W' a) (W' b) = W' (a.tensor b))
    (hu : B.monoidal.tensorUnit.unit = W .unit) (hu' : N.monoidal.tensorUnit.unit = W' .unit) :
    ∃ (app : ∀ a, Z.obj (W a) ⟶ W' a) (nat : ∀ a b f, Z.map (S a b f) ≫ app b ≅ app a ≫ S' a b f),
      (∀ a, Bicategory.IsEquivalence (app a)) ∧
      (∀ a b f g (p : Paragraph P.gen₂ f g),
        Z.map₂ (Q a b f g p) ▷ app b ≫ (nat a b g).hom =
          (nat a b f).hom ≫ app a ◁ Q' a b f g p) ∧
      (∀ a b d f h, (nat a d (BinarySentence.comp h f)).hom ≫ app a ◁ eqToHom (hc' a b d f h) =
        Z.map₂ (eqToHom (hc a b d f h)) ▷ app d ≫ (Z.mapComp (S a b f) (S b d h)).hom ▷ app d ≫
          (α_ _ _ _).hom ≫ Z.map (S a b f) ◁ (nat b d h).hom ≫ (α_ _ _ _).inv ≫
            (nat a b f).hom ▷ S' b d h ≫ (α_ _ _ _).hom) ∧
      (∀ a b, Nonempty (Z.χApp (W a) (W b) ≫ Z.map (eqToHom (ht a b)) ≫ app (a.tensor b) ≅
        N.monoidal.tensorHom (app a) (app b) ≫ eqToHom (ht' a b))) ∧
      Nonempty (Z.ι.hom ≫ Z.map (eqToHom hu) ≫ app .unit ≅ eqToHom hu') := by
  obtain rfl : W = fun a => G.obj (κ.word a) := funext fun a => (hW a).symm
  obtain rfl : W' = fun a => H.obj (κ.word a) := funext fun a => (hW' a).symm
  obtain rfl : S = fun a b f => G.map (κ.sentence f) :=
    funext fun a => funext fun b => funext fun f => (eq_of_heq (hS a b f)).symm
  obtain rfl : S' = fun a b f => H.map (κ.sentence f) :=
    funext fun a => funext fun b => funext fun f => (eq_of_heq (hS' a b f)).symm
  obtain rfl : Q = fun a b f g p => G.map₂ (κ.paragraph p) :=
    funext fun a => funext fun b => funext fun f => funext fun g => funext fun p =>
      (eq_of_heq (hQ a b f g p)).symm
  obtain rfl : Q' = fun a b f g p => H.map₂ (κ.paragraph p) :=
    funext fun a => funext fun b => funext fun f => funext fun g => funext fun p =>
      (eq_of_heq (hQ' a b f g p)).symm
  obtain ⟨θ, hθ⟩ := h
  refine ⟨fun a => θ.app (κ.word a), fun a b f => θ.naturality (κ.sentence f),
    fun a => Classification.isEquivalence_app hθ _,
    fun a b f g p => θ.naturality_naturality (κ.paragraph p), fun a b d f h => ?_,
    fun a b => ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso _
      (eqToIso (congrArg Z.map (hG.χ_app (κ.word a) (κ.word b)).symm))) _ ≪≫
      (θ.tensorMod (κ.word a) (κ.word b)).symm ≪≫
        whiskerLeftIso _ (eqToIso (hH.χ_app (κ.word a) (κ.word b)))⟩,
    ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso _
      (eqToIso (congrArg Z.map hG.ι_hom.symm))) _ ≪≫ θ.unitMod ≪≫ eqToIso hH.ι_hom⟩⟩
  obtain ⟨eG, hGc⟩ := hG.mapComp_eq (κ.sentence f) (κ.sentence h)
  obtain ⟨eH, hHc⟩ := hH.mapComp_eq (κ.sentence f) (κ.sentence h)
  have e := θ.naturality_comp (κ.sentence f) (κ.sentence h)
  change _ = (Z.map₂ (G.mapComp (κ.sentence f) (κ.sentence h)).hom ≫
    (Z.mapComp _ _).hom) ▷ _ ≫ _ at e
  rw [hGc, hHc] at e
  exact e.trans ((congrArg (· ≫ _) (comp_whiskerRight _ _ _)).trans (Category.assoc _ _ _))

/-- The comparison exists. -/
theorem nonempty_sentenceTransport {κ : P.Model F} {φ₀ : P.Model B} {φ : P.Model N}
    (hG : CarriesComposites G κ φ₀) (hH : CarriesComposites H κ φ)
    (h : (G.comp Z).IsEquivalentTo H) : Nonempty (SentenceTransport Z φ₀ φ) := by
  obtain ⟨app, nat, h₁, h₂, h₃, h₄, ⟨i⟩⟩ := exists_squares_of_isEquivalentTo Z hG.strict hH.strict h
    φ₀.word φ.word (fun _ _ f => φ₀.sentence f) (fun _ _ f => φ.sentence f)
    (fun _ _ _ _ p => φ₀.paragraph p) (fun _ _ _ _ p => φ.paragraph p) hG.word hH.word
    (fun _ _ f => hG.sentence f) (fun _ _ f => hH.sentence f)
    (fun _ _ _ _ p => hG.paragraph p) (fun _ _ _ _ p => hH.paragraph p)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl
  refine ⟨⟨app, h₁, fun f => nat _ _ f, fun p => h₂ _ _ _ _ p, fun {a b d} f h => ?_,
    fun a b => (h₄ a b).map fun j => whiskerLeftIso _ ((λ_ _).symm ≪≫
      whiskerRightIso (Z.mapId _).symm _) ≪≫ j ≪≫ ρ_ _,
    ⟨whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (Z.mapId _).symm _) ≪≫ i⟩⟩⟩
  refine (((congrArg (_ ≫ ·) (whiskerLeft_id _ _)).trans (Category.comp_id _)).symm.trans
    (h₃ a b d f h)).trans ?_
  exact (congrArg (· ≫ _) ((congrArg (· ▷ _) (Z.toPseudofunctor.map₂_id _)).trans
    (id_whiskerRight _ _))).trans (Category.id_comp _)

end ShortProofs.TuraevViroExtended
