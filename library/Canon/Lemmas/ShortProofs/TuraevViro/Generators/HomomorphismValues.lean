/-
Values of a homomorphism at sentences out of the unit as values in a model of its image.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.SentenceTransport
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.Bend

/-!
# From values under a homomorphism to values in a model

A comparison of a homomorphism `Z` on a model `φ₀` with a model `φ` turns 2-cells between the
images of the values of sentences in `φ₀` into 2-cells between the values in `φ`, bijectively and
compatibly with composition, paragraphs and whiskering by sentences applied afterwards.

## Main definitions

* `ShortProofs.TuraevViroExtended.SentenceTransport.cellEquiv`: the bijection.

## Main results

* `ShortProofs.TuraevViroExtended.SentenceTransport.cellEquiv_paragraph`,
  `cellEquiv_whiskerRight`: paragraphs and whiskering afterwards are kept.
-/

universe w₂ v₂ u₂ w₃ v₃ u₃ u

open CategoryTheory Bicategory BordismPresentation

namespace ShortProofs.TuraevViroExtended

section Equivalence

variable {C : Type*} [Bicategory C] {p q r : C}

/-- Whiskering by an equivalence before is bijective. -/
theorem bijective_whiskerLeft_of_isEquivalence {i : p ⟶ q} (hi : Bicategory.IsEquivalence i)
    (f g : q ⟶ r) : Function.Bijective fun η : f ⟶ g => i ◁ η := by
  obtain ⟨j, ⟨η⟩, ⟨ε⟩⟩ := hi
  have two {s t : C} (a : s ⟶ t) (b : t ⟶ s) (e : b ≫ a ≅ 𝟙 t) (f g : t ⟶ r) :
      Function.Bijective fun z : f ⟶ g => b ◁ a ◁ z := by
    have h : (fun z : f ⟶ g => b ◁ a ◁ z) =
        Iso.homCongr (α_ b a f) (α_ b a g) ∘ fun z : f ⟶ g => (b ≫ a) ◁ z :=
      funext fun z => by simp
    rw [h]
    exact (Equiv.bijective _).comp (bijective_whiskerLeft_of_iso e)
  refine ⟨Function.Injective.of_comp (f := fun z => j ◁ z) (two i j ε f g).injective, fun y => ?_⟩
  obtain ⟨x, hx⟩ := (two i j ε f g).surjective (j ◁ y)
  exact ⟨x, Function.Injective.of_comp (f := fun z => i ◁ z)
    (g := fun z => j ◁ z) (two j i η.symm (i ≫ f) (i ≫ g)).injective hx⟩

/-- Whiskering by an equivalence after is bijective. -/
theorem bijective_whiskerRight_of_isEquivalence {i : q ⟶ r} (hi : Bicategory.IsEquivalence i)
    (f g : p ⟶ q) : Function.Bijective fun η : f ⟶ g => η ▷ i := by
  obtain ⟨j, ⟨η⟩, ⟨ε⟩⟩ := hi
  have two {s t : C} (a : s ⟶ t) (b : t ⟶ s) (e : a ≫ b ≅ 𝟙 s) (f g : p ⟶ s) :
      Function.Bijective fun z : f ⟶ g => z ▷ a ▷ b := by
    have h : (fun z : f ⟶ g => z ▷ a ▷ b) =
        Iso.homCongr (α_ f a b).symm (α_ g a b).symm ∘ fun z : f ⟶ g => z ▷ (a ≫ b) :=
      funext fun z => by simp
    rw [h]
    exact (Equiv.bijective _).comp (bijective_whiskerRight_of_iso e)
  refine ⟨Function.Injective.of_comp (f := fun z => z ▷ j) (two i j η.symm f g).injective,
    fun y => ?_⟩
  obtain ⟨x, hx⟩ := (two i j η.symm f g).surjective (y ▷ j)
  exact ⟨x, Function.Injective.of_comp (f := fun z => z ▷ i)
    (g := fun z => z ▷ j) (two j i ε (f ≫ i) (g ≫ i)).injective hx⟩

/-- A square between pasted squares at composites, from one at the first factors. -/
theorem square_whiskerRight {p' q' r' : C} {f g : p ⟶ q} {h : q ⟶ r} {f' g' : p' ⟶ q'}
    {h' : q' ⟶ r'} {A : p ⟶ p'} {A₁ : q ⟶ q'} {A₂ : r ⟶ r'} {fh gh : p ⟶ r} (mf : fh ≅ f ≫ h)
    (mg : gh ≅ g ≫ h) (nf : f ≫ A₁ ⟶ A ≫ f') (ng : g ≫ A₁ ⟶ A ≫ g') (nh : h ≫ A₂ ⟶ A₁ ≫ h')
    {x : f ⟶ g} {z : f' ⟶ g'} (e : x ▷ A₁ ≫ ng = nf ≫ A ◁ z) :
    (mf.hom ≫ x ▷ h ≫ mg.inv) ▷ A₂ ≫ (mg.hom ▷ A₂ ≫ (α_ _ _ _).hom ≫ g ◁ nh ≫
        (α_ _ _ _).inv ≫ ng ▷ h' ≫ (α_ _ _ _).hom) =
      (mf.hom ▷ A₂ ≫ (α_ _ _ _).hom ≫ f ◁ nh ≫ (α_ _ _ _).inv ≫ nf ▷ h' ≫ (α_ _ _ _).hom) ≫
        A ◁ z ▷ h' := by
  simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc,
    associator_naturality_left_assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    e, comp_whiskerRight, Category.assoc, associator_naturality_middle]

end Equivalence

namespace SentenceTransport

variable {B : SymMonBicat.{w₂, v₂, u₂}} {N : SymMonBicat.{w₃, v₃, u₃}}
  {Z : SymmetricMonoidalHomomorphism B N} {P : SymmetricMonoidalPresentation.{u}}
  {φ₀ : P.Model B} {φ : P.Model N} (T : SentenceTransport Z φ₀ φ)
  {a b d : FreeMonoidalCategory P.gen₀}

/-- The bijection between 2-cells at the images under `Z` and at the values in `φ`. -/
noncomputable def cellEquiv (f g : BinarySentence P.gen₁ a b) :
    (Z.map (φ₀.sentence f) ⟶ Z.map (φ₀.sentence g)) ≃ (φ.sentence f ⟶ φ.sentence g) :=
  (Equiv.ofBijective _ (bijective_whiskerRight_of_isEquivalence (T.isEquivalence_app b)
    (Z.map (φ₀.sentence f)) (Z.map (φ₀.sentence g)))).trans
    ((Iso.homCongr (T.nat f) (T.nat g)).trans
      (Equiv.ofBijective _ (bijective_whiskerLeft_of_isEquivalence (T.isEquivalence_app a)
        (φ.sentence f) (φ.sentence g))).symm)

/-- The square of a 2-cell and its transport. -/
theorem whiskerRight_nat {f g : BinarySentence P.gen₁ a b}
    (x : Z.map (φ₀.sentence f) ⟶ Z.map (φ₀.sentence g)) :
    x ▷ T.app b ≫ (T.nat g).hom = (T.nat f).hom ≫ T.app a ◁ T.cellEquiv f g x := by
  have h : T.app a ◁ T.cellEquiv f g x = (T.nat f).inv ≫ x ▷ T.app b ≫ (T.nat g).hom :=
    (Equiv.ofBijective _ (bijective_whiskerLeft_of_isEquivalence (T.isEquivalence_app a)
        (φ.sentence f) (φ.sentence g))).apply_symm_apply _
  rw [h, Iso.hom_inv_id_assoc]

/-- The transport is determined by the square. -/
theorem cellEquiv_eq {f g : BinarySentence P.gen₁ a b}
    {x : Z.map (φ₀.sentence f) ⟶ Z.map (φ₀.sentence g)} {z : φ.sentence f ⟶ φ.sentence g}
    (h : x ▷ T.app b ≫ (T.nat g).hom = (T.nat f).hom ≫ T.app a ◁ z) : T.cellEquiv f g x = z :=
  (bijective_whiskerLeft_of_isEquivalence (T.isEquivalence_app a) _ _).injective
    ((cancel_epi (T.nat f).hom).1 ((T.whiskerRight_nat x).symm.trans h))

/-- Composition is kept. -/
theorem cellEquiv_comp {f g h : BinarySentence P.gen₁ a b}
    (x : Z.map (φ₀.sentence f) ⟶ Z.map (φ₀.sentence g))
    (y : Z.map (φ₀.sentence g) ⟶ Z.map (φ₀.sentence h)) :
    T.cellEquiv f h (x ≫ y) = T.cellEquiv f g x ≫ T.cellEquiv g h y :=
  T.cellEquiv_eq (by
    rw [comp_whiskerRight, Category.assoc, T.whiskerRight_nat y, ← Category.assoc,
      T.whiskerRight_nat x, Category.assoc, ← Bicategory.whiskerLeft_comp])

/-- Identities are kept. -/
theorem cellEquiv_id (f : BinarySentence P.gen₁ a b) : T.cellEquiv f f (𝟙 _) = 𝟙 _ :=
  T.cellEquiv_eq (by simp)

/-- The image of the value of a paragraph goes to its value. -/
theorem cellEquiv_paragraph {f g : BinarySentence P.gen₁ a b} (p : Paragraph P.gen₂ f g) :
    T.cellEquiv f g (Z.map₂ (φ₀.paragraph p)) = φ.paragraph p :=
  T.cellEquiv_eq (T.nat_paragraph p)

/-- Whiskering by a sentence applied afterwards is kept. -/
theorem cellEquiv_whiskerRight {f g : BinarySentence P.gen₁ a b}
    (x : Z.map (φ₀.sentence f) ⟶ Z.map (φ₀.sentence g)) (h : BinarySentence P.gen₁ b d) :
    T.cellEquiv (h.comp f) (h.comp g) ((Z.mapComp (φ₀.sentence f) (φ₀.sentence h)).hom ≫
        x ▷ Z.map (φ₀.sentence h) ≫ (Z.mapComp (φ₀.sentence g) (φ₀.sentence h)).inv) =
      T.cellEquiv f g x ▷ φ.sentence h :=
  T.cellEquiv_eq (((congrArg (_ ≫ ·) (T.nat_comp g h)).trans
    (square_whiskerRight (Z.mapComp (φ₀.sentence f) (φ₀.sentence h))
      (Z.mapComp (φ₀.sentence g) (φ₀.sentence h)) (T.nat f).hom (T.nat g).hom (T.nat h).hom
      (T.whiskerRight_nat x))).trans (congrArg (· ≫ _) (T.nat_comp f h).symm))

end SentenceTransport

end ShortProofs.TuraevViroExtended
