/-
The classes of framed tangles that the diagram of a Kirby tangle draws without its dots.
-/
import Canon.Kirby.CobordismCategory
import Canon.Tangle.FramedRibbon

/-!
# The classes of framed tangles drawn by a diagram without its dots

The diagram of a Kirby tangle, with any directions of its strands and with its dotted unknots taken
as undotted ones of framing `0`, is a diagram of a framed oriented tangle.

## Main definitions

* `StatementNotions.DrawsClass D F`: without its dots, the diagram `D` draws members of the class `F`.
-/

open CategoryTheory MonoidalCategory TangleB Kirby

noncomputable section

namespace StatementNotions

/-- Without its dots, the diagram `D` of a Kirby tangle draws members of the class `F` of framed
oriented tangles: `F` is composed as `D` is, of strands, crossings, minima and maxima with the
blackboard framing, with any directions that fit together, and of undotted circles without curls in
the places of the dotted ones. -/
inductive DrawsClass : {a b : ℕ} → KirbyDiagram a b → {v w : FT} → (v ⟶ w) → Prop
  | id (v : List Bool) : DrawsClass (KirbyDiagram.id v.length) (𝟙 (FT.of v))
  | comp {a b c : ℕ} {D : KirbyDiagram a b} {E : KirbyDiagram b c} {u v w : FT} {F : u ⟶ v}
      {G : v ⟶ w} : DrawsClass D F → DrawsClass E G → DrawsClass (D.comp E) (F ≫ G)
  | tensor {a b c d : ℕ} {D : KirbyDiagram a b} {E : KirbyDiagram c d} {v w v' w' : FT}
      {F : v ⟶ w} {G : v' ⟶ w'} :
      DrawsClass D F → DrawsClass E G → DrawsClass (D.tensor E) (F ⊗ₘ G)
  | crossing (v w : List Bool) :
      DrawsClass (KirbyDiagram.crossing v.length w.length) (β_ (FT.of v) (FT.of w)).hom
  | crossingInv (v w : List Bool) :
      DrawsClass (KirbyDiagram.crossingInv v.length w.length) (β_ (FT.of v) (FT.of w)).inv
  | cup (s : Bool) : DrawsClass KirbyDiagram.cup (FramedHom.cup s : FT.of [] ⟶ FT.of [s, !s])
  | cap (s : Bool) : DrawsClass KirbyDiagram.cap (FramedHom.cap s : FT.of [!s, s] ⟶ FT.of [])
  | ring {n : ℕ} {v w : FT} {F : v ⟶ w} :
      DrawsClass (KirbyDiagram.meridianCircle n) F → DrawsClass (KirbyDiagram.ring n) F

end StatementNotions

end
