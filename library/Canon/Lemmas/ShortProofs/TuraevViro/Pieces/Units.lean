/-
Unit laws and structure vectors of a system of pieces from moved units.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.System

/-!
# Units of systems of pieces

Wrapping a piece by unit vectors at both ends is the identity as soon as it is injective and the
inner unit vectors of iterated wrappings can be erased; each one-sided wrapping is then the
identity too.  A family of vectors of the sentences of structure symbols which is closed under
gluing and union consists of the vectors of these sentences, so the structure symbols of 2-cells
carry the vectors to one another when they carry the family to itself.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.PieceSystem.rightUnitComp_of_wrap`,
  `PieceSystem.leftUnitComp_of_wrap`: the unit laws.
* `ShortProofs.TuraevViroExtended.Pieces.PieceSystem.canon_eq_of_units`,
  `PieceSystem.act_canon_of_units`: the vectors of structural sentences.
-/

universe v u

open CategoryTheory Bicategory

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {I : Type u} {k : Type*} [CommRing k]
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}

namespace PieceSystem

variable (S : PieceSystem.{v} I k G₂)

section Wrap

variable {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b) (X : WordColour I a)
  (Y : WordColour I b)

/-- Gluing the unit vector of the source, read in the space of the sentence. -/
def wrapRight : S.space f X Y →ₗ[k] S.space f X Y :=
  S.act (.ofSym (.rightUnitComp f)) X Y ∘ₗ
    S.glue f (BinarySentence.id a) X X Y (S.symVec (.id a) X)

/-- Gluing the unit vector of the target, read in the space of the sentence. -/
def wrapLeft : S.space f X Y →ₗ[k] S.space f X Y :=
  S.act (.ofSym (.leftUnitComp f)) X Y ∘ₗ
    (S.glue (BinarySentence.id b) f X Y Y).flip (S.symVec (.id b) Y)

/-- Gluing unit vectors at both ends. -/
def wrap : S.space f X Y →ₗ[k] S.space f X Y :=
  S.wrapLeft f X Y ∘ₗ S.wrapRight f X Y

variable (hwrap : Function.Injective (S.wrap f X Y))

include hwrap in
/-- **The right unit law**: if wrapping is injective and two wrappings absorb a unit at the
source, gluing the unit at the source is the identity. -/
theorem rightUnitComp_of_wrap
    (h : ∀ v, S.wrap f X Y (S.wrap f X Y (S.wrapRight f X Y v)) = S.wrap f X Y (S.wrap f X Y v))
    (v : S.space f X Y) :
    S.act (.ofSym (.rightUnitComp f)) X Y
      (S.glue f (BinarySentence.id a) X X Y (S.symVec (.id a) X) v) = v :=
  hwrap (hwrap (h v))

include hwrap in
/-- **The left unit law**: if wrapping is injective and two wrappings absorb a unit at the
target, gluing the unit at the target is the identity. -/
theorem leftUnitComp_of_wrap
    (h : ∀ v, S.wrap f X Y (S.wrap f X Y (S.wrapLeft f X Y v)) = S.wrap f X Y (S.wrap f X Y v))
    (v : S.space f X Y) :
    S.act (.ofSym (.leftUnitComp f)) X Y
      (S.glue (BinarySentence.id b) f X Y Y v (S.symVec (.id b) Y)) = v :=
  hwrap (hwrap (h v))

end Wrap

variable
  (T : ∀ {a b : FreeMonoidalCategory G₀} (s : BinarySentence G₁ a b) (h : IsStructural s)
    (X : WordColour I a), S.space s X (structuralPerm s h X))
  (hsym : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) (X : WordColour I a),
    T (.word (.sym x)) trivial X = S.symVec x X)
  (hsymInv : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b)
    (Y : WordColour I b), T (.word (.symInv x)) trivial Y = S.symInvVec x Y)
  (hglue : ∀ {a b c : FreeMonoidalCategory G₀} (f : BinarySentence G₁ b c)
    (g : BinarySentence G₁ a b) (hf : IsStructural f) (hg : IsStructural g) (X : WordColour I a),
    S.glue f g X _ _ (T g hg X) (T f hf (structuralPerm g hg X)) = T (f.comp g) ⟨hf, hg⟩ X)
  (hunion : ∀ {a b a' b' : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b)
    (g : BinarySentence G₁ a' b') (hf : IsStructural f) (hg : IsStructural g)
    (X : WordColour I a) (X' : WordColour I a'),
    S.union f g _ _ _ _ (T f hf X) (T g hg X') = T (f.tensor g) ⟨hf, hg⟩ (X, X'))

include hsym hsymInv hglue hunion in
/-- A family of vectors closed under gluing and union which starts at the vectors of the structure
symbols consists of the vectors of the sentences of structure symbols. -/
theorem canon_eq_of_units : ∀ {a b : FreeMonoidalCategory G₀} (s : BinarySentence G₁ a b)
    (h : IsStructural s) (X : WordColour I a), S.canon s h X = T s h X
  | _, _, .word (.gen _), h, _ => False.elim h
  | _, _, .word (.sym x), _, X => (hsym x X).symm
  | _, _, .word (.symInv x), _, Y => (hsymInv x Y).symm
  | _, _, .comp f g, h, X => by
    rw [PieceSystem.canon, canon_eq_of_units f, canon_eq_of_units g]
    exact hglue f g h.1 h.2 X
  | _, _, .tensor f g, h, X => by
    rw [PieceSystem.canon, canon_eq_of_units f, canon_eq_of_units g]
    exact hunion f g h.1 h.2 X.1 X.2

include hsym hsymInv hglue hunion in
/-- A structure symbol of 2-cells which carries the family to itself carries the vectors of its
source to those of its target. -/
theorem act_canon_of_units {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) (hf : IsStructural f) (hg : IsStructural g)
    (X : WordColour I a)
    (hact : (⟨structuralPerm f hf X, S.act (.ofSym x) X _ (T f hf X)⟩ : Σ Y, S.space g X Y) =
      ⟨structuralPerm g hg X, T g hg X⟩) :
    (⟨structuralPerm f hf X, S.act (.ofSym x) X _ (S.canon f hf X)⟩ : Σ Y, S.space g X Y) =
      ⟨structuralPerm g hg X, S.canon g hg X⟩ := by
  rw [canon_eq_of_units S T hsym hsymInv hglue hunion f,
    canon_eq_of_units S T hsym hsymInv hglue hunion g]
  exact hact

end PieceSystem

end ShortProofs.TuraevViroExtended.Pieces

end
