import Canon.Lemmas.Tangle.Ribbon.Word

/-!
# The event relations for words of slabs

The relations of the presented ribbon category, as equalities between the morphisms of words of
slabs, in the form in which they are read off a moving tangle diagram: two nodes pass the same
height (distant slabs commute), a birth or a death of a cup and a cap (the zig-zags), a tangency
of two strands (a crossing and the opposite crossing cancel), and a triple point (the braid
relation, for every order of the three strands in depth and every orientation).
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat

namespace TangleB

namespace RibbonCat

/-- A2 (two nodes at one height). Distant slabs commute. -/
theorem ofWord_interchange (l m r : List Bool) (g g' : Gen sig) {v w : List Bool}
    (h : IsPath v [⟨l, g, m ++ (g'.dom ++ r)⟩, ⟨l ++ (g.cod ++ m), g', r⟩] w)
    (h' : IsPath v [⟨l ++ (g.dom ++ m), g', r⟩, ⟨l, g, m ++ (g'.cod ++ r)⟩] w) :
    ofWord _ h = ofWord _ h' := by
  have e := Step.mk [] [] (Basic.interchange (S := sig) l m r g g')
  exact congrArg proj.map (homMk_sound e)

/-- A3 (birth and death). The two zig-zags are identities. -/
theorem ofWord_zig (x : Bool) {v w : List Bool}
    (h : IsPath v [⟨[], .cup x, [x]⟩, ⟨[x], .cap x, []⟩] w) (h' : IsPath v [] w) :
    ofWord _ h = ofWord _ h' := by
  have e := Step.mk [] [] (Basic.zig (S := sig) [] [] x)
  exact congrArg proj.map (homMk_sound e)

/-- A3'. The second zig-zag is the identity. -/
theorem ofWord_zag (x : Bool) {v w : List Bool}
    (h : IsPath v [⟨[!x], .cup x, []⟩, ⟨[], .cap x, [!x]⟩] w) (h' : IsPath v [] w) :
    ofWord _ h = ofWord _ h' := by
  have e := Step.mk [] [] (Basic.zag (S := sig) [] [] x)
  exact congrArg proj.map (homMk_sound e)

/-- A4 (tangency). A crossing followed by the opposite crossing is the identity. -/
theorem ofWord_cross_cross (p s t : Bool) {v w : List Bool}
    (h : IsPath v [⟨[], .box (p, s, t), []⟩, ⟨[], .box (!p, t, s), []⟩] w)
    (h' : IsPath v [] w) : ofWord _ h = ofWord _ h' := by
  obtain rfl : v = w := h'
  obtain ⟨rfl, -⟩ := h
  exact MonoidalQuotient.functor_map_eq (Rel.inv p s t)

/-- The opposite of a crossing followed by the crossing is the identity. -/
theorem ofWord_cross_cross' (p s t : Bool) {v w : List Bool}
    (h : IsPath v [⟨[], .box (!p, s, t), []⟩, ⟨[], .box (p, t, s), []⟩] w)
    (h' : IsPath v [] w) : ofWord _ h = ofWord _ h' := by
  cases p
  · exact ofWord_cross_cross true s t h h'
  · exact ofWord_cross_cross false s t h h'

/-- The braid relation for three strands, for the crossings of kinds `p₁₂`, `p₁₃`, `p₂₃` and
all signs of the strands. -/
private def BraidHolds (p₁₂ p₁₃ p₂₃ : Bool) : Prop :=
  ∀ (s₁ s₂ s₃ : Bool) (v w : List Bool)
    (h : IsPath v [⟨[], .box (p₁₂, s₁, s₂), [s₃]⟩, ⟨[s₂], .box (p₁₃, s₁, s₃), []⟩,
      ⟨[], .box (p₂₃, s₂, s₃), [s₁]⟩] w)
    (h' : IsPath v [⟨[s₁], .box (p₂₃, s₂, s₃), []⟩, ⟨[], .box (p₁₃, s₁, s₃), [s₂]⟩,
      ⟨[s₃], .box (p₁₂, s₁, s₂), []⟩] w), ofWord _ h = ofWord _ h'

/-- The braid relation for three positive crossings, for all signs of the strands. -/
private theorem braidHolds_pos : BraidHolds true true true := by
  intro s t u v w h h'
  obtain ⟨rfl, -, -, rfl⟩ := h
  exact MonoidalQuotient.functor_map_eq (Rel.yangBaxter s t u)

/-- Exchanging the last two strands of the braid relation. -/
private theorem BraidHolds.swapLast {p₁₂ p₁₃ p₂₃ : Bool} (H : BraidHolds p₁₂ p₁₃ p₂₃) :
    BraidHolds p₁₃ p₁₂ (!p₂₃) := by
  intro a b c v w h h'
  obtain rfl : v = [a, b, c] := h.1
  obtain rfl : [c, b, a] = w := h.2.2.2
  have e₁ : IsPath (S := sig) [a, b, c] [⟨[a], .box (!p₂₃, b, c), []⟩, ⟨[a], .box (p₂₃, c, b), []⟩,
      ⟨[], .box (p₁₃, a, b), [c]⟩, ⟨[b], .box (p₁₂, a, c), []⟩,
      ⟨[], .box (!p₂₃, b, c), [a]⟩] [c, b, a] := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e₂ : IsPath (S := sig) [a, b, c] [⟨[a], .box (!p₂₃, b, c), []⟩, ⟨[], .box (p₁₂, a, c), [b]⟩,
      ⟨[c], .box (p₁₃, a, b), []⟩, ⟨[], .box (p₂₃, c, b), [a]⟩,
      ⟨[], .box (!p₂₃, b, c), [a]⟩] [c, b, a] := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  calc ofWord _ h
      = ofWord _ e₁ :=
        (ofWord_eq_of_window (wb := []) (L := [a]) (R := []) (wt := [⟨[], .box (p₁₃, a, b), [c]⟩,
          ⟨[b], .box (p₁₂, a, c), []⟩, ⟨[], .box (!p₂₃, b, c), [a]⟩]) e₁ h
          (fun _ _ e e' => ofWord_cross_cross' p₂₃ b c e e')).symm
    _ = ofWord _ e₂ :=
        (ofWord_eq_of_window (wb := [⟨[a], .box (!p₂₃, b, c), []⟩]) (L := []) (R := [])
          (wt := [⟨[], .box (!p₂₃, b, c), [a]⟩]) e₂ e₁ (fun _ _ e e' => H a c b _ _ e e')).symm
    _ = ofWord _ h' :=
        ofWord_eq_of_window (wb := [⟨[a], .box (!p₂₃, b, c), []⟩, ⟨[], .box (p₁₂, a, c), [b]⟩,
          ⟨[c], .box (p₁₃, a, b), []⟩]) (L := []) (R := [a]) (wt := []) e₂ h'
          (fun _ _ e e' => ofWord_cross_cross p₂₃ c b e e')

/-- Exchanging the first two strands of the braid relation. -/
private theorem BraidHolds.swapFirst {p₁₂ p₁₃ p₂₃ : Bool} (H : BraidHolds p₁₂ p₁₃ p₂₃) :
    BraidHolds (!p₁₂) p₂₃ p₁₃ := by
  intro a b c v w h h'
  obtain rfl : v = [a, b, c] := h.1
  obtain rfl : [c, b, a] = w := h.2.2.2
  have e₁ : IsPath (S := sig) [a, b, c] [⟨[], .box (!p₁₂, a, b), [c]⟩,
      ⟨[b], .box (p₂₃, a, c), []⟩, ⟨[], .box (p₁₃, b, c), [a]⟩, ⟨[c], .box (p₁₂, b, a), []⟩,
      ⟨[c], .box (!p₁₂, a, b), []⟩] [c, b, a] := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e₂ : IsPath (S := sig) [a, b, c] [⟨[], .box (!p₁₂, a, b), [c]⟩,
      ⟨[], .box (p₁₂, b, a), [c]⟩, ⟨[a], .box (p₁₃, b, c), []⟩, ⟨[], .box (p₂₃, a, c), [b]⟩,
      ⟨[c], .box (!p₁₂, a, b), []⟩] [c, b, a] := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  calc ofWord _ h
      = ofWord _ e₁ :=
        (ofWord_eq_of_window (wb := [⟨[], .box (!p₁₂, a, b), [c]⟩, ⟨[b], .box (p₂₃, a, c), []⟩,
          ⟨[], .box (p₁₃, b, c), [a]⟩]) (L := [c]) (R := []) (wt := []) e₁ h
          (fun _ _ e e' => ofWord_cross_cross p₁₂ b a e e')).symm
    _ = ofWord _ e₂ :=
        (ofWord_eq_of_window (wb := [⟨[], .box (!p₁₂, a, b), [c]⟩]) (L := []) (R := [])
          (wt := [⟨[c], .box (!p₁₂, a, b), []⟩]) e₂ e₁ (fun _ _ e e' => H b a c _ _ e e')).symm
    _ = ofWord _ h' :=
        ofWord_eq_of_window (wb := []) (L := []) (R := [c]) (wt := [⟨[a], .box (p₁₃, b, c), []⟩,
          ⟨[], .box (p₂₃, a, c), [b]⟩, ⟨[c], .box (!p₁₂, a, b), []⟩]) e₂ h'
          (fun _ _ e e' => ofWord_cross_cross' p₁₂ a b e e')

/-- A5 (triple point). The braid relation for three strands with signs `s₁ s₂ s₃`, read from
the left at the bottom; `p₁₂` says that the first strand is in front of the second, and so on.
The three depth relations come from an order of the three strands. -/
theorem ofWord_braid (p₁₂ p₁₃ p₂₃ s₁ s₂ s₃ : Bool)
    (hd : ¬(p₁₂ = true ∧ p₁₃ = false ∧ p₂₃ = true) ∧ ¬(p₁₂ = false ∧ p₁₃ = true ∧ p₂₃ = false))
    {v w : List Bool}
    (h : IsPath v [⟨[], .box (p₁₂, s₁, s₂), [s₃]⟩, ⟨[s₂], .box (p₁₃, s₁, s₃), []⟩,
      ⟨[], .box (p₂₃, s₂, s₃), [s₁]⟩] w)
    (h' : IsPath v [⟨[s₁], .box (p₂₃, s₂, s₃), []⟩, ⟨[], .box (p₁₃, s₁, s₃), [s₂]⟩,
      ⟨[s₃], .box (p₁₂, s₁, s₂), []⟩] w) : ofWord _ h = ofWord _ h' := by
  have key : BraidHolds p₁₂ p₁₃ p₂₃ := by
    cases p₁₂ <;> cases p₁₃ <;> cases p₂₃
    · exact braidHolds_pos.swapLast.swapFirst.swapLast
    · exact braidHolds_pos.swapLast.swapFirst
    · exact absurd ⟨rfl, rfl, rfl⟩ hd.2
    · exact braidHolds_pos.swapFirst
    · exact braidHolds_pos.swapFirst.swapLast
    · exact absurd ⟨rfl, rfl, rfl⟩ hd.1
    · exact braidHolds_pos.swapLast
    · exact braidHolds_pos
  exact key s₁ s₂ s₃ v w h h'

end RibbonCat

end TangleB
