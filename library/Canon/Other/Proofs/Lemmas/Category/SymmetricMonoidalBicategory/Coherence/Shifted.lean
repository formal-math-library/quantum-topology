import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowSlide
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Words

/-!
# Elbows moved to the head of a layer

A layer is a word of exchanges, or an elbow at the head between two words of exchanges: letters in
front of an elbow slide past its pair.

## Main definitions

* `ShiftedLayer`: a word, or an elbow at the head between two words.
* `Layer.shifted`, `Layer.shiftedIso`: a layer in this form.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]

/-- A factor in front of an inserted pair is a factor behind it, exchanged to the front. -/
def coevHeadShift {a b : M} (c : unit ⟶ tensorObj a b) (x z : M) :
    tensorHom (𝟙 x) (coevHead c z) ≅
      coevHead c (tensorObj x z) ≫ tensorHom (𝟙 a) (swapHead b x z) ≫
        swapHead a x (tensorObj b z) :=
  Iso.symm <|
    whiskerRightIso (coevHeadSlide c x z).symm _ ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 x) (coevHead c z) ≫ swapHead x a (tensorObj b z))
      (whiskerRightIso
        (compTensorLeft a (swapHead x b z) (swapHead b x z) ≪≫
          tensorIso (Iso.refl _) (swapHeadInvolution x b z) ≪≫ tensorId a _)
        (swapHead a x (tensorObj b z))) ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 x) (coevHead c z)) (swapHeadInvolution x a (tensorObj b z)) ≪≫
    ρ_ _

variable {O : Type o}

/-- A word of exchanges, or an elbow at the head between two such words. -/
inductive ShiftedLayer (a b : O) : List O → List O → Type o
  /-- A word of exchanges. -/
  | word {L L' : List O} (w : SwapWord L L') : ShiftedLayer a b L L'
  /-- A pair removed at the head between two words. -/
  | ev {L K L' : List O} (pre : SwapWord L (a :: b :: K)) (post : SwapWord K L') :
      ShiftedLayer a b L L'
  /-- A pair inserted at the head between two words. -/
  | coev {L K L' : List O} (pre : SwapWord L K) (post : SwapWord (a :: b :: K) L') :
      ShiftedLayer a b L L'

variable (obj : O → M) {a b : O} (e : tensorObj (obj a) (obj b) ⟶ unit)
  (c : unit ⟶ tensorObj (obj a) (obj b))

/-- The 1-morphism named by a shifted layer. -/
@[reducible]
def ShiftedLayer.eval : ∀ {L L' : List O}, ShiftedLayer a b L L' → (nest obj L ⟶ nest obj L')
  | _, _, .word w => w.eval obj
  | _, _, .ev (K := K) pre post => pre.eval obj ≫ evHead e (nest obj K) ≫ post.eval obj
  | _, _, .coev (K := K) pre post => pre.eval obj ≫ coevHead c (nest obj K) ≫ post.eval obj

/-- A shifted layer with a letter put in front. -/
@[reducible]
def ShiftedLayer.cons (x : O) :
    ∀ {L L' : List O}, ShiftedLayer a b L L' → ShiftedLayer a b (x :: L) (x :: L')
  | _, _, .word w => .word (.lift x w)
  | _, _, .ev (K := K) pre post =>
      .ev (.comp (.lift x pre) (.comp (.swap x a (b :: K)) (.lift a (.swap x b K)))) (.lift x post)
  | _, _, .coev (K := K) pre post =>
      .coev (.lift x pre)
          (.comp (.comp (.lift a (.swap b x K)) (.swap a x (b :: K))) (.lift x post))

/-- A letter in front of a shifted layer slides past its pair. -/
def ShiftedLayer.consIso (x : O) : ∀ {L L' : List O} (s : ShiftedLayer a b L L'),
    tensorHom (𝟙 (obj x)) (s.eval obj e c) ≅ (s.cons x).eval obj e c
  | _, _, .word _ => Iso.refl _
  | _, _, .ev (K := K) pre post =>
      (comp₃TensorLeft (obj x) _ _ _).symm ≪⊗≫
        whiskerLeftIso (tensorHom (𝟙 (obj x)) (pre.eval obj))
          (whiskerRightIso (evHeadSlide e (obj x) (nest obj K)).symm
            (tensorHom (𝟙 (obj x)) (post.eval obj))) ≪⊗≫ Iso.refl _
  | _, _, .coev (K := K) pre post =>
      (comp₃TensorLeft (obj x) _ _ _).symm ≪⊗≫
        whiskerLeftIso (tensorHom (𝟙 (obj x)) (pre.eval obj))
          (whiskerRightIso (coevHeadShift c (obj x) (nest obj K))
            (tensorHom (𝟙 (obj x)) (post.eval obj))) ≪⊗≫ Iso.refl _

/-- An elbow layer as a shifted layer. -/
@[reducible]
def ElbowLayer.shifted {L L' : List O} : ElbowLayer a b L L' → ShiftedLayer a b L L'
  | .ev L => .ev (.id _) (.id L)
  | .coev L => .coev (.id L) (.id _)

/-- An elbow layer names the 1-morphism of its shifted form. -/
def ElbowLayer.shiftedIso {L L' : List O} : ∀ f : ElbowLayer a b L L',
    f.eval obj e c ≅ f.shifted.eval obj e c
  | .ev _ => (λ_ _).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ (evHead e _)).symm
  | .coev _ => (λ_ _).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ (coevHead c _)).symm

/-- A layer as a shifted layer. -/
@[reducible]
def Layer.shifted : ∀ {L L' : List O}, Layer (ElbowLayer a b) L L' → ShiftedLayer a b L L'
  | _, _, .swap x y L => .word (.swap x y L)
  | _, _, .of g => g.shifted
  | _, _, .cons x f => (Layer.shifted f).cons x

/-- A layer names the 1-morphism of its shifted form. -/
def Layer.shiftedIso : ∀ {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
    f.eval obj (ElbowLayer.eval obj e c) ≅ f.shifted.eval obj e c
  | _, _, .swap _ _ _ => Iso.refl _
  | _, _, .of g => g.shiftedIso obj e c
  | _, _, .cons x f =>
      tensorIso (Iso.refl _) (Layer.shiftedIso f) ≪≫ f.shifted.consIso obj e c x

end Canon.SymmetricMonoidalBicategoryData
