import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.BraidSlides
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Elbows
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.MatchedClasses
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Paragraphs

/-!
# The presentation of one pair of elbows

An evaluation and a coevaluation between two letters, without 2-morphisms, form a presentation.
In a model, its sentences are read as paths of exchanges and elbow layers, and they slide in every
congruence containing the slides of exchanges and the interchanges of elbows with layers.

## Main definitions

* `SymmetricMonoidalComputad.pairPresentation`, `pairModel`, `pairReading`.

## Main results

* `SymmetricMonoidalComputad.isSlidingReading_pairReading`.
-/

namespace Canon.SymmetricMonoidalComputad

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalPresentation

universe w v u t

variable {O : Type t}

/-- The evaluation and the coevaluation of a pair of letters. -/
inductive PairGen (a b : O) : Word O → Word O → Type t
  /-- The evaluation. -/
  | ev : PairGen a b (.tensor (.of a) (.of b)) .unit
  /-- The coevaluation. -/
  | coev : PairGen a b .unit (.tensor (.of a) (.of b))

/-- The presentation of one pair of elbows. -/
@[reducible]
def pairPresentation (a b : O) : SymmetricMonoidalPresentation.{t} where
  Obj := O
  Hom := PairGen a b
  Hom₂ _ _ := PEmpty
  Rel _ _ := False

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] (obj : O → M)
  {a b : O} (e : tensorObj (obj a) (obj b) ⟶ unit) (c : unit ⟶ tensorObj (obj a) (obj b))

/-- The model of given elbows. -/
@[reducible]
def pairModel : (pairPresentation a b).Model M where
  obj := obj
  hom := fun h => match h with
    | .ev => e
    | .coev => c
  hom₂ η := η.elim
  rel h := h.elim

/-- The path and square of each elbow. -/
@[reducible]
def pairGenReading : ∀ {v w : Word O} (h : PairGen a b v w),
    PathReading obj (ElbowLayer a b) (ElbowLayer.eval obj e c) v w ((pairModel obj e c).hom h)
  | _, _, .ev => PathReading.ev obj e c
  | _, _, .coev => PathReading.coev obj e c

/-- The reading of sentences as paths of exchanges and elbow layers. -/
@[reducible]
def pairReading :
    LayerReading (pairModel obj e c).obj (pairModel obj e c).hom (ElbowLayer a b)
      (ElbowLayer.eval obj e c) :=
  LayerReading.ofGenerators (fun h l => (pairGenReading obj e c h).path l)
    (fun h l => (pairGenReading obj e c h).square l)

variable {obj e c}
  {P : ∀ {L L' : List O} {p q : Layers (ElbowLayer a b) L L'},
    (p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)) → Prop}

/-- Every sentence slides in a congruence containing the slides and the interchanges of elbows. -/
theorem isSlidingReading_pairReading
    (h : IsLayerCongruence (obj := obj) (hom := ElbowLayer.eval obj e c) P)
    (d : ElbowIsos obj a b e c)
    (hslide : ∀ (x y : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      P ((Move.slide x y f).eval obj (ElbowLayer.eval obj e c)))
    (hev : ∀ {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      P ((ElbowMove.natEv f).eval d))
    (hcoev : ∀ {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      P ((ElbowMove.natCoev f).eval d)) :
    (pairReading obj e c).IsSlidingReading P :=
  ⟨h, LayerReading.slides_sentence h
    (fun g => match g with
      | .ev => fun q => PathReading.mem_exchange_ev h d hev q
      | .coev => fun q => PathReading.mem_exchange_coev h d hcoev q)
    (LayerReading.slides_braiding h hslide)⟩

end Canon.SymmetricMonoidalComputad
