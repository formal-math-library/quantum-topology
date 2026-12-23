import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Exchange

/-!
# Moves between paths of layers

The elementary moves of exchanges are the cancellation of two opposite exchanges, the slide of an
exchange past a layer further to the right, and the braid move. A move is a composite of these and
their inverses inside longer paths, and names an invertible 2-cell.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u o g

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  {O : Type o} {G : List O → List O → Type g}

/-- The path of a single layer. -/
abbrev Layers.single {L L' : List O} (f : Layer G L L') : Layers G L L' :=
  .cons f (.nil _)

/-- A composite of elementary moves between parallel paths. -/
inductive Move : ∀ {L L' : List O}, Layers G L L' → Layers G L L' → Type (max o g)
  /-- Two opposite exchanges cancel. -/
  | involution (x y : O) (L : List O) :
      Move (.cons (.swap x y L) (.single (.swap y x L))) (.nil _)
  /-- An exchange slides past a layer further to the right. -/
  | slide (x y : O) {L L' : List O} (f : Layer G L L') :
      Move (.cons (.swap x y L) (.single (.cons y (.cons x f))))
        (.cons (.cons x (.cons y f)) (.single (.swap x y L')))
  /-- The braid move. -/
  | braid (x y z : O) (L : List O) :
      Move (.cons (.swap x y (z :: L))
          (.cons (.cons y (.swap x z L)) (.single (.swap y z (x :: L)))))
        (.cons (.cons x (.swap y z L))
            (.cons (.swap x z (y :: L)) (.single (.cons z (.swap x y L)))))
  /-- No move. -/
  | refl {L L' : List O} (p : Layers G L L') : Move p p
  /-- A move undone. -/
  | symm {L L' : List O} {p q : Layers G L L'} (m : Move p q) : Move q p
  /-- One move after another. -/
  | trans {L L' : List O} {p q r : Layers G L L'} (m : Move p q) (n : Move q r) : Move p r
  /-- A move behind a further layer. -/
  | prepend {L L' L'' : List O} (f : Layer G L L') {p q : Layers G L' L''} (m : Move p q) :
      Move (.cons f p) (.cons f q)
  /-- A move in front of a further path. -/
  | append {L L' L'' : List O} {p q : Layers G L L'} (m : Move p q) (r : Layers G L' L'') :
      Move (p.append r) (q.append r)
  /-- A move with a letter put in front. -/
  | lift (x : O) {L L' : List O} {p q : Layers G L L'} (m : Move p q) : Move (p.lift x) (q.lift x)

variable (obj : O → M) (hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L'))

/-- The invertible 2-cell named by a move. -/
def Move.eval : ∀ {L L' : List O} {p q : Layers G L L'}, Move p q →
    (p.eval obj hom ≅ q.eval obj hom)
  | _, _, _, _, .involution x y L =>
    whiskerLeftIso _ (ρ_ _) ≪≫ swapHeadInvolution (obj x) (obj y) (nest obj L)
  | _, _, _, _, .slide x y f =>
    whiskerLeftIso _ (ρ_ _) ≪≫ (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (f.eval obj hom)).symm ≪≫
      whiskerLeftIso _ (ρ_ _).symm
  | _, _, _, _, .braid x y z L =>
    whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫
      swapHeadBraid (obj x) (obj y) (obj z) (nest obj L) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _).symm)
  | _, _, _, _, .refl _ => Iso.refl _
  | _, _, _, _, .symm m => (Move.eval m).symm
  | _, _, _, _, .trans m n => Move.eval m ≪≫ Move.eval n
  | _, _, _, _, .prepend _ m => whiskerLeftIso _ (Move.eval m)
  | _, _, _, _, .append (p := p) (q := q) m r =>
    p.evalAppend obj hom r ≪≫ whiskerRightIso (Move.eval m) _ ≪≫ (q.evalAppend obj hom r).symm
  | _, _, _, _, .lift x (p := p) (q := q) m =>
    p.evalLift obj hom x ≪≫ tensorIso (Iso.refl _) (Move.eval m) ≪≫ (q.evalLift obj hom x).symm

end Canon.SymmetricMonoidalBicategoryData
