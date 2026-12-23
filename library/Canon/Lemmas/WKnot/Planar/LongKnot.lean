/-
Long v-knots and long w-knots are planar diagrams up to the moves in the plane.
-/
import Canon.Lemmas.WKnot.Planar.Coherence
import Canon.Lemmas.WKnot.Planar.Construct
import Canon.Lemmas.WKnot.Planar.Unique

/-!
# Long v-knots and long w-knots by planar diagrams

A planar diagram of a long virtual knot is determined by its Gauss diagram up to planar isotopies
and virtual moves, every Gauss diagram occurs, and the real moves and the relation that
overcrossings commute are the same for planar diagrams and for Gauss diagrams.

## Main results

* `WKnot.PlanarDiagram.exists_longGaussDiagram_equiv`: Gauss diagrams are planar diagrams up to
  planar isotopies and virtual moves.
* `WKnot.PlanarDiagram.exists_longVKnot_equiv`, `WKnot.PlanarDiagram.exists_longWKnot_equiv`: long
  v-knots and long w-knots are planar diagrams up to the moves in the plane.
-/

namespace WKnot.PlanarDiagram

open PlanarSlice

variable {D D' : PlanarDiagram} {G : LongGaussDiagram}

/-- Planar isotopies and virtual moves keep the Gauss diagram. -/
theorem HasGaussDiagram.of_step (h : D.HasGaussDiagram G)
    (hD : D.Step (fun l l' => IsotopyMove l l' ∨ VirtualMove l l') D') : D'.HasGaussDiagram G := by
  obtain ⟨u, v, l, l', hl, h1, h2⟩ := hD
  obtain ⟨cs, hr, hp⟩ := h
  obtain ⟨cs', hp', hr'⟩ := exists_reads_congr (u := u) (v := v) (b := 1) (.inl hl)
    (h2 ▸ D'.fits) (h1 ▸ hr)
  exact ⟨cs', h2 ▸ hr', hp'.trans hp⟩

/-- **Gauss diagrams are planar diagrams up to planar isotopies and virtual moves.** -/
theorem exists_longGaussDiagram_equiv :
    ∃ Φ : Quot (Step fun l l' => IsotopyMove l l' ∨ VirtualMove l l') ≃ LongGaussDiagram,
      ∀ D G, Φ (Quot.mk _ D) = G ↔ D.HasGaussDiagram G := by
  choose F hF using exists_hasGaussDiagram
  have key : ∀ D G, F D = G ↔ D.HasGaussDiagram G := fun D G =>
    ⟨fun h => h ▸ hF D, fun h => (hF D).eq h⟩
  refine ⟨Equiv.ofBijective (Quot.lift F fun D D' h => ((hF D).of_step h).eq (hF D')) ⟨?_, ?_⟩,
    fun D G => key D G⟩
  · rintro ⟨D⟩ ⟨D'⟩ h
    exact Quot.eqvGen_sound ((hF D).eqvGen ((key D' _).1 h.symm))
  · intro G
    obtain ⟨D, hD⟩ := exists_diagram G
    exact ⟨Quot.mk _ D, (key D G).2 hD⟩

/-- Classes of planar diagrams under further moves are classes of Gauss diagrams, when these moves
are moves of Gauss diagrams. -/
theorem exists_quot_equiv {M : List PlanarSlice → List PlanarSlice → Prop}
    {N : LongGaussDiagram → LongGaussDiagram → Prop}
    (hM : ∀ {D D' : PlanarDiagram} {G}, D.HasGaussDiagram G → D.Step M D' →
      ∃ G', D'.HasGaussDiagram G' ∧ N G G')
    (hN : ∀ {G G'}, N G G' → ∃ D D' : PlanarDiagram, D.HasGaussDiagram G ∧
      D'.HasGaussDiagram G' ∧ (D.Step M D' ∨ D'.Step M D)) :
    ∃ Φ : Quot (Step fun l l' => IsotopyMove l l' ∨ VirtualMove l l' ∨ M l l') ≃ Quot N,
      ∀ D G, D.HasGaussDiagram G → Φ (Quot.mk _ D) = Quot.mk _ G := by
  choose F hF using exists_hasGaussDiagram
  choose E hE using exists_diagram
  have hq : ∀ {D D' : PlanarDiagram} {G}, D.HasGaussDiagram G → D'.HasGaussDiagram G →
      Quot.mk (Step fun l l' => IsotopyMove l l' ∨ VirtualMove l l' ∨ M l l') D = Quot.mk _ D' :=
    fun h h' => Quot.eqvGen_sound ((h.eqvGen h').mono fun _ _ ⟨u, v, l, l', h, h'⟩ =>
      ⟨u, v, l, l', h.imp_right .inl, h'⟩)
  refine ⟨⟨Quot.lift (fun D => Quot.mk _ (F D)) ?_, Quot.lift (fun G => Quot.mk _ (E G)) ?_,
    ?_, ?_⟩, fun D G h => congrArg _ ((hF D).eq h)⟩
  · rintro D D' ⟨u, v, l, l', h | h | h, h'⟩
    · exact congrArg _ (((hF D).of_step ⟨u, v, l, l', .inl h, h'⟩).eq (hF D'))
    · exact congrArg _ (((hF D).of_step ⟨u, v, l, l', .inr h, h'⟩).eq (hF D'))
    · obtain ⟨G, hG, h⟩ := hM (hF D) ⟨u, v, l, l', h, h'⟩
      exact (Quot.sound h).trans (congrArg _ (hG.eq (hF D')))
  · intro G G' h
    have key : ∀ {D D' : PlanarDiagram}, D.Step M D' →
        Quot.mk (Step fun l l' => IsotopyMove l l' ∨ VirtualMove l l' ∨ M l l') D =
          Quot.mk _ D' := fun ⟨u, v, l, l', h, h'⟩ => Quot.sound ⟨u, v, l, l', .inr (.inr h), h'⟩
    obtain ⟨D, D', hD, hD', h⟩ := hN h
    exact (hq (hE G) hD).trans ((h.elim key fun h => (key h).symm).trans (hq hD' (hE G')))
  · rintro ⟨D⟩
    exact hq (hE _) (hF D)
  · rintro ⟨G⟩
    exact congrArg _ ((hF _).eq (hE G))

/-- **Long v-knots are planar diagrams up to the moves in the plane**: planar isotopies, the virtual
moves VR1, VR2, VR3 and M, and the real moves R1ˢ, R2 and R3. -/
theorem exists_longVKnot_equiv :
    ∃ Φ : Quot (Step fun l l' => IsotopyMove l l' ∨ VirtualMove l l' ∨ RealMove l l') ≃ LongVKnot,
      ∀ D G, D.HasGaussDiagram G → Φ (Quot.mk _ D) = LongVKnot.mk G :=
  exists_quot_equiv HasGaussDiagram.exists_vMove exists_step_of_vMove

/-- **Long w-knots are planar diagrams up to the moves in the plane**: planar isotopies, the virtual
moves VR1, VR2, VR3 and M, the real moves R1ˢ, R2 and R3, and overcrossings commute. -/
theorem exists_longWKnot_equiv :
    ∃ Φ : Quot (Step fun l l' => IsotopyMove l l' ∨ VirtualMove l l' ∨ RealMove l l' ∨
      OverMove l l') ≃ LongWKnot,
      ∀ D G, D.HasGaussDiagram G → Φ (Quot.mk _ D) = LongWKnot.mk G := by
  have hW : ∀ G G', WMove G G' ↔ VMove G G' ∨ OCMove G G' := fun _ _ => by
    simp only [WMove, VMove, or_assoc]
  refine exists_quot_equiv (N := WMove) (fun h ⟨u, v, l, l', hl, h'⟩ => ?_) fun h => ?_
  · obtain hl | hl := hl
    · obtain ⟨G', h1, h2⟩ := h.exists_vMove ⟨u, v, l, l', hl, h'⟩
      exact ⟨G', h1, (hW _ _).2 (.inl h2)⟩
    · obtain ⟨G', h1, h2⟩ := h.exists_ocMove ⟨u, v, l, l', hl, h'⟩
      exact ⟨G', h1, (hW _ _).2 (.inr h2)⟩
  · obtain h | h := (hW _ _).1 h
    · obtain ⟨D, D', hD, hD', h⟩ := exists_step_of_vMove h
      exact ⟨D, D', hD, hD', h.imp (fun ⟨u, v, l, l', h, h'⟩ => ⟨u, v, l, l', .inl h, h'⟩)
        fun ⟨u, v, l, l', h, h'⟩ => ⟨u, v, l, l', .inl h, h'⟩⟩
    · obtain ⟨D, D', hD, hD', u, v, l, l', h, h'⟩ := exists_step_of_ocMove h
      exact ⟨D, D', hD, hD', .inl ⟨u, v, l, l', .inr h, h'⟩⟩

end WKnot.PlanarDiagram
