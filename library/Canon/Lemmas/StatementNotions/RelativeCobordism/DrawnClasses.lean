/-
The framed tangles drawn by one diagram of a Kirby tangle differ by the directions of their
components.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.Orientation
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawsClass

/-!
# The classes drawn by one diagram

A diagram of a Kirby tangle draws a class of framed oriented tangles for every choice of directions
of its strands.  All these classes have the same framing, so two of them which go between the same
sign words differ only by the directions of closed curves.

## Main results

* `TangleB.FT.hasSameFraming_braid`: crossings of bundles have the same framing whatever the signs
  of their strands are.
* `StatementNotions.DrawsClass.hasSameFraming`: two classes drawn by one diagram have the same
  framing.
* `StatementNotions.DrawsClass.exists_isMember_reverse`: every member of a class drawn by a diagram,
  with some closed curves reversed, is a member of any other class which the diagram draws between
  the same words.
-/

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

variable {u v w u' v' w' : List Bool}

/-- Identities of words of the same length have the same framing, also when they are read as
morphisms between equal words. -/
theorem hasSameFraming_eqToHom (h : v = w) (h' : v' = w') (hl : v.length = v'.length) :
    FramedHom.HasSameFraming (eqToHom h : of v ⟶ of w) (eqToHom h' : of v' ⟶ of w') := by
  subst h h'
  exact FramedHom.hasSameFraming_strands hl

/-- Composites of morphisms with the same framing have the same framing. -/
theorem hasSameFraming_comp {F : of u ⟶ of v} {G : of v ⟶ of w} {F' : of u' ⟶ of v'}
    {G' : of v' ⟶ of w'} (h : FramedHom.HasSameFraming F F') (h' : FramedHom.HasSameFraming G G') :
    FramedHom.HasSameFraming (F ≫ G) (F' ≫ G') :=
  h.comp h'

/-- Strands to the right of morphisms with the same framing give morphisms with the same
framing. -/
theorem hasSameFraming_whiskerRight {F : of u ⟶ of v} {F' : of u' ⟶ of v'}
    (h : FramedHom.HasSameFraming F F') (hl : w.length = w'.length) :
    FramedHom.HasSameFraming (F ▷ of w) (F' ▷ of w') :=
  h.tensor (FramedHom.hasSameFraming_strands hl)

/-- Strands to the left of morphisms with the same framing give morphisms with the same
framing. -/
theorem hasSameFraming_whiskerLeft {F : of u ⟶ of v} {F' : of u' ⟶ of v'}
    (hl : w.length = w'.length) (h : FramedHom.HasSameFraming F F') :
    FramedHom.HasSameFraming (of w ◁ F) (of w' ◁ F') :=
  (FramedHom.hasSameFraming_strands hl).tensor h

/-- Associators of words of the same lengths have the same framing. -/
theorem hasSameFraming_associator (hu : u.length = u'.length) (hv : v.length = v'.length)
    (hw : w.length = w'.length) :
    FramedHom.HasSameFraming (α_ (of u) (of v) (of w)).hom (α_ (of u') (of v') (of w')).hom ∧
      FramedHom.HasSameFraming (α_ (of u) (of v) (of w)).inv (α_ (of u') (of v') (of w')).inv :=
  ⟨hasSameFraming_eqToHom (v := (u ++ v) ++ w) (w := u ++ (v ++ w)) (v' := (u' ++ v') ++ w')
      (w' := u' ++ (v' ++ w')) (List.append_assoc _ _ _) (List.append_assoc _ _ _)
      (by simp [hu, hv, hw]),
    hasSameFraming_eqToHom (v := u ++ (v ++ w)) (w := (u ++ v) ++ w) (v' := u' ++ (v' ++ w'))
      (w' := (u' ++ v') ++ w') (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
      (by simp [hu, hv, hw])⟩

/-- The braids of one strand with a bundle have the same framing, whatever the signs are. -/
theorem hasSameFraming_strandBraid (p s s' : Bool) : ∀ {w w' : List Bool}
    (_ : w.length = w'.length),
    FramedHom.HasSameFraming (strandBraid p s w) (strandBraid p s' w')
  | [], [], _ =>
    hasSameFraming_comp (hasSameFraming_eqToHom (List.append_nil [s]) (List.append_nil [s']) rfl)
      (hasSameFraming_eqToHom rfl rfl rfl)
  | t :: w, t' :: w', h => by
    have hl : w.length = w'.length := Nat.succ.inj h
    have hs : [s].length = [s'].length := rfl
    have ht : [t].length = [t'].length := rfl
    exact hasSameFraming_comp (hasSameFraming_associator hs ht hl).2
      (hasSameFraming_comp (hasSameFraming_whiskerRight
        (FramedHom.hasSameFraming_crossing p s t s' t') hl)
        (hasSameFraming_comp (hasSameFraming_associator ht hs hl).1
          (hasSameFraming_comp (hasSameFraming_whiskerLeft ht
            (hasSameFraming_strandBraid p s s' hl)) (hasSameFraming_associator ht hl hs).2)))

/-- **Crossings of bundles have the same framing**, whatever the signs of their strands are. -/
theorem hasSameFraming_braid (p : Bool) : ∀ {v v' w w' : List Bool} (_ : v.length = v'.length)
    (_ : w.length = w'.length), FramedHom.HasSameFraming (braid p v w) (braid p v' w')
  | [], [], _, _, _, hw =>
    hasSameFraming_comp (hasSameFraming_eqToHom rfl rfl hw)
      (hasSameFraming_eqToHom (List.append_nil _).symm (List.append_nil _).symm hw)
  | s :: v, s' :: v', w, w', h, hw => by
    have hv : v.length = v'.length := Nat.succ.inj h
    have hs : [s].length = [s'].length := rfl
    exact hasSameFraming_comp (hasSameFraming_associator hs hv hw).1
      (hasSameFraming_comp (hasSameFraming_whiskerLeft hs (hasSameFraming_braid p hv hw))
        (hasSameFraming_comp (hasSameFraming_associator hs hw hv).2
          (hasSameFraming_comp (hasSameFraming_whiskerRight (hasSameFraming_strandBraid p s s' hw)
            hv) (hasSameFraming_associator hw hs hv).1)))

end FT

end TangleB

namespace StatementNotions

open TangleB Kirby

/-- What a diagram of a Kirby tangle says about a class of framed tangles, by the last step of its
construction. -/
def HasShape : {a b : ℕ} → KirbyDiagram a b → {v w : FT} → (v ⟶ w) → Prop
  | _, _, .id n, _, _, F => ∃ x : List Bool, x.length = n ∧
      FramedHom.HasSameFraming F (𝟙 (FT.of x))
  | _, _, .comp D E, v, w, F => ∃ (u : FT) (G : v ⟶ u) (H : u ⟶ w), F = G ≫ H ∧ DrawsClass D G ∧
      DrawsClass E H
  | _, _, .tensor D E, _, _, F => ∃ (v w v' w' : FT) (G : v ⟶ w) (H : v' ⟶ w'),
      FramedHom.HasSameFraming F (G ⊗ₘ H) ∧ DrawsClass D G ∧ DrawsClass E H
  | _, _, .crossing m n, _, _, F => ∃ x y : List Bool, x.length = m ∧ y.length = n ∧
      FramedHom.HasSameFraming F (β_ (FT.of x) (FT.of y)).hom
  | _, _, .crossingInv m n, _, _, F => ∃ x y : List Bool, x.length = m ∧ y.length = n ∧
      FramedHom.HasSameFraming F (β_ (FT.of x) (FT.of y)).inv
  | _, _, .cup, _, _, F => FramedHom.HasSameFraming F (FramedHom.cup true)
  | _, _, .cap, _, _, F => FramedHom.HasSameFraming F (FramedHom.cap true)
  | _, _, .ring n, _, _, F => DrawsClass (KirbyDiagram.meridianCircle n) F

/-- A class drawn by a diagram has the shape of the diagram. -/
theorem DrawsClass.hasShape {a b : ℕ} {D : KirbyDiagram a b} {v w : FT} {F : v ⟶ w}
    (h : DrawsClass D F) : HasShape D F := by
  cases h with
  | id v => exact ⟨v, rfl, .refl _⟩
  | comp h₁ h₂ => exact ⟨_, _, _, rfl, h₁, h₂⟩
  | tensor h₁ h₂ => exact ⟨_, _, _, _, _, _, .refl _, h₁, h₂⟩
  | crossing v w => exact ⟨v, w, rfl, rfl, .refl _⟩
  | crossingInv v w => exact ⟨v, w, rfl, rfl, .refl _⟩
  | cup s => exact FramedHom.hasSameFraming_cup s true
  | cap s => exact FramedHom.hasSameFraming_cap s true
  | ring h => exact h

/-- **Two classes drawn by one diagram have the same framing**: they differ only by the directions
of the strands. -/
theorem DrawsClass.hasSameFraming {a b : ℕ} {D : KirbyDiagram a b} {v w v' w' : FT} {F : v ⟶ w}
    {F' : v' ⟶ w'} (h : DrawsClass D F) (h' : DrawsClass D F') : FramedHom.HasSameFraming F F' := by
  induction h generalizing v' w' with
  | id v =>
    obtain ⟨x, hx, hF⟩ := h'.hasShape
    exact (FramedHom.hasSameFraming_strands hx.symm).trans hF.symm
  | comp h₁ h₂ ih₁ ih₂ =>
    obtain ⟨u, G, H, rfl, hG, hH⟩ := h'.hasShape
    exact (ih₁ hG).comp (ih₂ hH)
  | tensor h₁ h₂ ih₁ ih₂ =>
    obtain ⟨_, _, _, _, G, H, hF, hG, hH⟩ := h'.hasShape
    exact ((ih₁ hG).tensor (ih₂ hH)).trans hF.symm
  | crossing v w =>
    obtain ⟨x, y, hx, hy, hF⟩ := h'.hasShape
    exact (FT.hasSameFraming_braid true hx.symm hy.symm).trans hF.symm
  | crossingInv v w =>
    obtain ⟨x, y, hx, hy, hF⟩ := h'.hasShape
    exact (FT.hasSameFraming_braid false hy.symm hx.symm).trans hF.symm
  | cup s => exact (FramedHom.hasSameFraming_cup s true).trans (.symm h'.hasShape)
  | cap s => exact (FramedHom.hasSameFraming_cap s true).trans (.symm h'.hasShape)
  | ring h ih => exact ih h'.hasShape

/-- **A diagram determines a class up to the directions of closed curves**: if it draws two classes
between the same sign words, then every member of the first, with some closed curves reversed, is a
member of the second. -/
theorem DrawsClass.exists_isMember_reverse {a b : ℕ} {D : KirbyDiagram a b} {v w : FT}
    {F F' : v ⟶ w} (h : DrawsClass D F) (h' : DrawsClass D F') {m n : ℕ} {T : FramedTangleB m n}
    (hT : FT.IsMember F T) : ∃ r : Fin n → Bool, FT.IsMember F' (T.reverse (fun _ => false) r) :=
  (h.hasSameFraming h').exists_isClassOf_reverse_circles hT

end StatementNotions
