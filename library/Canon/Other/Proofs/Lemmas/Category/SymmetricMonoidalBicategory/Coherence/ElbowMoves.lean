import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchange
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Moves

/-!
# Moves between paths with elbow layers

Besides the moves of exchanges, a path with elbows changes by interchanging an elbow at the head
with a layer further to the right, by sliding a letter past a pair, and by straightening a zigzag on
either letter of the pair. The invertible 2-cells of the last two kinds are given as data.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  {O : Type o} (obj : O → M) (a b : O)

/-- The invertible 2-cells for sliding a letter past an elbow and for straightening zigzags. -/
structure ElbowIsos (e : tensorObj (obj a) (obj b) ⟶ unit)
    (c : unit ⟶ tensorObj (obj a) (obj b)) where
  /-- A letter slides past a pair that is removed. -/
  slideEv (x : O) (L : List O) :
    swapHead (obj x) (obj a) (nest obj (b :: L)) ≫
        tensorHom (𝟙 (obj a)) (swapHead (obj x) (obj b) (nest obj L)) ≫
        evHead e (nest obj (x :: L)) ≅
      tensorHom (𝟙 (obj x)) (evHead e (nest obj L))
  /-- A letter slides past a pair that is inserted. -/
  slideCoev (x : O) (L : List O) :
    tensorHom (𝟙 (obj x)) (coevHead c (nest obj L)) ≫
        swapHead (obj x) (obj a) (nest obj (b :: L)) ≫
        tensorHom (𝟙 (obj a)) (swapHead (obj x) (obj b) (nest obj L)) ≅
      coevHead c (nest obj (x :: L))
  /-- The zigzag on the first letter of the pair is straightened. -/
  zigzagFst (L : List O) :
    tensorHom (𝟙 (obj a)) (coevHead c (nest obj L)) ≫
        tensorHom (𝟙 (obj a)) (swapHead (obj a) (obj b) (nest obj L)) ≫
        evHead e (nest obj (a :: L)) ≅
      𝟙 (nest obj (a :: L))
  /-- The zigzag on the second letter of the pair is straightened. -/
  zigzagSnd (L : List O) :
    coevHead c (nest obj (b :: L)) ≫ swapHead (obj a) (obj b) (nest obj (b :: L)) ≫
        tensorHom (𝟙 (obj b)) (evHead e (nest obj L)) ≅
      𝟙 (nest obj (b :: L))

variable {a b}

/-- A composite of moves between parallel paths with elbow layers. -/
inductive ElbowMove (a b : O) : ∀ {L L' : List O},
    Layers (ElbowLayer a b) L L' → Layers (ElbowLayer a b) L L' → Type o
  /-- A move of exchanges. -/
  | ofMove {L L' : List O} {p q : Layers (ElbowLayer a b) L L'} (m : Move p q) : ElbowMove a b p q
  /-- The removal of a pair at the head commutes with a layer further to the right. -/
  | natEv {L L' : List O} (f : Layer (ElbowLayer a b) L L') :
      ElbowMove a b (.cons (.cons a (.cons b f)) (.single (.of (.ev L'))))
        (.cons (.of (.ev L)) (.single f))
  /-- The insertion of a pair at the head commutes with a layer further to the right. -/
  | natCoev {L L' : List O} (f : Layer (ElbowLayer a b) L L') :
      ElbowMove a b (.cons f (.single (.of (.coev L'))))
        (.cons (.of (.coev L)) (.single (.cons a (.cons b f))))
  /-- A letter slides past a pair that is removed. -/
  | slideEv (x : O) (L : List O) :
      ElbowMove a b
        (.cons (.swap x a (b :: L))
          (.cons (.cons a (.swap x b L)) (.single (.of (.ev (x :: L))))))
        (.single (.cons x (.of (.ev L))))
  /-- A letter slides past a pair that is inserted. -/
  | slideCoev (x : O) (L : List O) :
      ElbowMove a b
        (.cons (.cons x (.of (.coev L)))
          (.cons (.swap x a (b :: L)) (.single (.cons a (.swap x b L)))))
        (.single (.of (.coev (x :: L))))
  /-- The zigzag on the first letter of the pair is straightened. -/
  | zigzagFst (L : List O) :
      ElbowMove a b
        (.cons (.cons a (.of (.coev L)))
          (.cons (.cons a (.swap a b L)) (.single (.of (.ev (a :: L))))))
        (.nil _)
  /-- The zigzag on the second letter of the pair is straightened. -/
  | zigzagSnd (L : List O) :
      ElbowMove a b
        (.cons (.of (.coev (b :: L)))
          (.cons (.swap a b (b :: L)) (.single (.cons b (.of (.ev L))))))
        (.nil _)
  /-- A move undone. -/
  | symm {L L' : List O} {p q : Layers (ElbowLayer a b) L L'} (m : ElbowMove a b p q) :
      ElbowMove a b q p
  /-- One move after another. -/
  | trans {L L' : List O} {p q r : Layers (ElbowLayer a b) L L'} (m : ElbowMove a b p q)
      (n : ElbowMove a b q r) : ElbowMove a b p r
  /-- A move behind a further layer. -/
  | prepend {L L' L'' : List O} (f : Layer (ElbowLayer a b) L L')
      {p q : Layers (ElbowLayer a b) L' L''} (m : ElbowMove a b p q) :
      ElbowMove a b (.cons f p) (.cons f q)
  /-- A move in front of a further path. -/
  | append {L L' L'' : List O} {p q : Layers (ElbowLayer a b) L L'} (m : ElbowMove a b p q)
      (r : Layers (ElbowLayer a b) L' L'') : ElbowMove a b (p.append r) (q.append r)
  /-- A move with a letter put in front. -/
  | lift (x : O) {L L' : List O} {p q : Layers (ElbowLayer a b) L L'} (m : ElbowMove a b p q) :
      ElbowMove a b (p.lift x) (q.lift x)

variable {obj} {e : tensorObj (obj a) (obj b) ⟶ unit} {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- The invertible 2-cell named by a move with elbows. -/
def ElbowMove.eval (d : ElbowIsos obj a b e c) : ∀ {L L' : List O}
    {p q : Layers (ElbowLayer a b) L L'}, ElbowMove a b p q →
    (p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c))
  | _, _, _, _, .ofMove m => m.eval obj _
  | _, _, _, _, .natEv f =>
    whiskerLeftIso _ (ρ_ _) ≪≫ evHeadNat e (f.eval obj (ElbowLayer.eval obj e c)) ≪≫
      whiskerLeftIso _ (ρ_ _).symm
  | _, _, _, _, .natCoev f =>
    whiskerLeftIso _ (ρ_ _) ≪≫ coevHeadNat c (f.eval obj (ElbowLayer.eval obj e c)) ≪≫
      whiskerLeftIso _ (ρ_ _).symm
  | _, _, _, _, .slideEv x L =>
    whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ d.slideEv x L ≪≫ (ρ_ _).symm
  | _, _, _, _, .slideCoev x L =>
    whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ d.slideCoev x L ≪≫ (ρ_ _).symm
  | _, _, _, _, .zigzagFst L => whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ d.zigzagFst L
  | _, _, _, _, .zigzagSnd L => whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ d.zigzagSnd L
  | _, _, _, _, .symm m => (ElbowMove.eval d m).symm
  | _, _, _, _, .trans m n => ElbowMove.eval d m ≪≫ ElbowMove.eval d n
  | _, _, _, _, .prepend _ m => whiskerLeftIso _ (ElbowMove.eval d m)
  | _, _, _, _, .append (p := p) (q := q) m r =>
    p.evalAppend obj _ r ≪≫ whiskerRightIso (ElbowMove.eval d m) _ ≪≫ (q.evalAppend obj _ r).symm
  | _, _, _, _, .lift x (p := p) (q := q) m =>
    p.evalLift obj _ x ≪≫ tensorIso (Iso.refl _) (ElbowMove.eval d m) ≪≫ (q.evalLift obj _ x).symm

end Canon.SymmetricMonoidalBicategoryData
