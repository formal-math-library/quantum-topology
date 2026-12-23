/-
Dotted unknots may be traded for undotted circles in the diagrams that present cobordisms.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugClass

/-!
# Trading dotted unknots

Replacing a dotted unknot round strands by an undotted circle without curls round the same strands
changes neither the framed tangles drawn without dots nor the cobordisms presented.

## Main definitions and results

* `StatementNotions.DrawsMore D E`: the diagram `E` draws every class that `D` draws.
* `StatementNotions.DrawsMore.presentsCobordism`: then `E` presents every cobordism that `D` presents.
* `StatementNotions.drawsMore_ring`, `StatementNotions.drawsMore_meridianCircle`: the trade.
-/

open CategoryTheory Kirby TangleB FiniteTypeFoundations

namespace StatementNotions

/-- The diagram `E` draws every class of framed tangles that the diagram `D` draws. -/
def DrawsMore {a b : ℕ} (D E : KirbyDiagram a b) : Prop :=
  ∀ ⦃v w : FT⦄ ⦃F : v ⟶ w⦄, DrawsClass D F → DrawsClass E F

/-- The class `F` is still drawn when the parts of the diagram `D` are replaced by diagrams that
draw more, and when `D` is a dotted unknot, its dot may be left out. -/
def DrawsParts : {a b : ℕ} → KirbyDiagram a b → {v w : FT} → (v ⟶ w) → Prop
  | _, _, .comp D E, _, _, F =>
    ∀ D' E', DrawsMore D D' → DrawsMore E E' → DrawsClass (.comp D' E') F
  | _, _, .tensor D E, _, _, F =>
    ∀ D' E', DrawsMore D D' → DrawsMore E E' → DrawsClass (.tensor D' E') F
  | _, _, .ring n, _, _, F => DrawsClass (KirbyDiagram.meridianCircle n) F
  | _, _, _, _, _, _ => True

theorem DrawsClass.drawsParts {a b : ℕ} {D : KirbyDiagram a b} {v w : FT} {F : v ⟶ w}
    (h : DrawsClass D F) : DrawsParts D F := by
  cases h with
  | comp h h' => exact fun _ _ hD hE => .comp (hD h) (hE h')
  | tensor h h' => exact fun _ _ hD hE => .tensor (hD h) (hE h')
  | ring h => exact h
  | _ => exact trivial

variable {a b c d n : ℕ}

theorem DrawsMore.refl (D : KirbyDiagram a b) : DrawsMore D D :=
  fun _ _ _ h => h

theorem DrawsMore.comp {D D' : KirbyDiagram a b} {E E' : KirbyDiagram b c} (hD : DrawsMore D D')
    (hE : DrawsMore E E') : DrawsMore (D.comp E) (D'.comp E') :=
  fun _ _ _ h => h.drawsParts _ _ hD hE

theorem DrawsMore.tensor {D D' : KirbyDiagram a b} {E E' : KirbyDiagram c d} (hD : DrawsMore D D')
    (hE : DrawsMore E E') : DrawsMore (D.tensor E) (D'.tensor E') :=
  fun _ _ _ h => h.drawsParts _ _ hD hE

/-- The dot of an unknot may be left out. -/
theorem drawsMore_ring : DrawsMore (KirbyDiagram.ring n) (KirbyDiagram.meridianCircle n) :=
  fun _ _ _ h => h.drawsParts

/-- A circle without curls may be dotted. -/
theorem drawsMore_meridianCircle :
    DrawsMore (KirbyDiagram.meridianCircle n) (KirbyDiagram.ring n) :=
  fun _ _ _ h => h.ring

/-- A diagram that draws more presents more. -/
theorem DrawsMore.presentsCobordism {s t : ℕ} {D E : KirbyDiagram (2 * s) (2 * t)}
    (h : DrawsMore D E) {x : CobordismClass t s} (hx : PresentsCobordism D x) :
    PresentsCobordism E x := by
  obtain ⟨v, w, F, hF, hx⟩ := presentsCobordism_iff.1 hx
  exact presentsCobordism_iff.2 ⟨v, w, F, h hF, hx⟩

end StatementNotions
