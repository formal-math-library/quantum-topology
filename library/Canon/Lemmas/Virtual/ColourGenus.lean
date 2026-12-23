/-
The ribbon graphs of the two checkerboard colours have one genus.
-/
import Canon.Lemmas.RibbonGraph.BoundaryBound
import Canon.Lemmas.Virtual.ColourDuality

/-!
# Components and genus do not depend on the colour

The components of the ribbon graph of the black regions are the pieces of the diagram: classes of
darts under going along arcs, walking around regions and crossing at classical crossings.  These
do not see the colouring, so the graphs of the two colours have equally many components and,
with the duality of boundary circles and vertices, the same genus.

* `Virtual.LinkDiagram.numComponentsOn_univ_eq`: the components as pieces of the diagram.
* `Virtual.LinkDiagram.card_edge_compl`: the two graphs have equally many edges.
* `Virtual.LinkDiagram.genus_compl`: the two graphs have one genus.
-/

namespace Virtual.LinkDiagram

variable {D : LinkDiagram} {χ : D.code.Dart → Bool}

/-- The steps inside a piece of the diagram: along an arc, around a region, and across a
classical crossing. -/
def PieceStep (D : LinkDiagram) (a b : D.code.Dart) : Prop :=
  b = D.code.edge a ∨ b = D.nextCorner a ∨ (D.isVirtual a.1 = false ∧ b = D.code.opp a)

/-- The pieces of the diagram that pass a double point. -/
abbrev Piece (D : LinkDiagram) : Type := Quotient (Relation.EqvGen.setoid D.PieceStep)

/-- **Components do not see the colour.**  The ribbon graph has one component for each piece of
the diagram and one for each loop. -/
theorem numComponentsOn_univ_eq (hχ : D.IsCheckerboardColouring χ) :
    (D.ribbonGraph χ hχ).numComponentsOn Set.univ = Nat.card (D.Piece ⊕ Fin D.code.loops) := by
  classical
  let G := D.ribbonGraph χ hχ
  rw [G.numComponentsOn_eq_card]
  set S := Relation.EqvGen.setoid fun u v : BlackRegion hχ =>
    ∃ h, G.edgeOf h ∈ Set.univ ∧ G.vert h = u ∧ G.vert (G.flip h) = v with hS
  let b : D.code.Dart → D.BlackDart χ := fun d =>
    if h : χ d = true then ⟨d, h⟩ else ⟨D.code.edge d, by rw [hχ.2]; simpa using h⟩
  let g : D.code.Dart → Quotient S := fun d => Quotient.mk S (Sum.inl (Quotient.mk _ (b d)))
  have hreg : ∀ x y : D.BlackDart χ, y.1 = D.nextCorner x.1 →
      Quotient.mk S (Sum.inl (Quotient.mk _ x)) = Quotient.mk S (Sum.inl (Quotient.mk _ y)) :=
    fun x y h => congrArg (fun q => Quotient.mk S (Sum.inl q))
      (Quotient.sound (⟨1, Subtype.ext h.symm⟩ : (blackWalk hχ).SameCycle x y))
  have hopp : ∀ (x y : D.BlackDart χ), D.isVirtual x.1.1 = false → y.1 = D.code.opp x.1 →
      Quotient.mk S (Sum.inl (Quotient.mk _ x)) = Quotient.mk S (Sum.inl (Quotient.mk _ y)) := by
    intro x y hv h
    refine Quotient.sound (Relation.EqvGen.rel _ _
      ⟨⟨x.1, hv, x.2⟩, Set.mem_univ _, rfl, ?_⟩)
    exact congrArg (fun z : D.BlackDart χ => Sum.inl (Quotient.mk _ z)) (Subtype.ext h.symm)
  have hb : ∀ d, χ d = true → (b d).1 = d := fun d h => by simp [b, h]
  have hb' : ∀ d, χ d = false → (b d).1 = D.code.edge d := fun d h => by simp [b, h]
  have hedge : ∀ d, g (D.code.edge d) = g d := fun d => by
    refine congrArg (fun q => Quotient.mk S (Sum.inl (Quotient.mk _ q))) (Subtype.ext ?_)
    cases h : χ d
    · rw [hb' d h, hb _ (by rw [hχ.2, h]; rfl)]
    · rw [hb d h, hb' _ (by rw [hχ.2, h]; rfl), D.code.edge_edge]
  have hrot : ∀ e : D.code.Dart, D.nextCorner (D.code.edge e) = D.turn e := fun e => by
    show D.turn (D.code.edge (D.code.edge e)) = _
    rw [D.code.edge_edge]
  have hnext : ∀ d, g (D.nextCorner d) = g d := fun d => by
    cases h : χ d
    · set e := D.code.edge d with he
      set x := D.nextCorner d with hx
      have hxe : x = D.turn e := rfl
      have hχe : χ e = true := by rw [he, hχ.2, h]; rfl
      have hχx : χ x = false := (hχ.1 d).trans h
      rw [← hedge x, ← hedge d]
      have hchi : χ (D.code.edge x) = true := by rw [hχ.2, hχx]; rfl
      cases hv : D.isVirtual e.1
      · refine (hreg _ (⟨D.code.opp e, (hχ.apply_opp hv).trans hχe⟩) ?_).trans
          (hopp (b e) _ ?_ ?_).symm
        · rw [hb _ hchi, hrot, hxe]
          show D.code.opp e = D.turn (D.turn e)
          have h1 : D.turn e = D.code.rot e := by
            show (if D.isVirtual e.1 then _ else _) = _
            rw [hv]; rfl
          rw [h1]
          show D.code.opp e = if D.isVirtual e.1 then _ else D.code.rot (D.code.rot e)
          rw [hv]
          exact Prod.ext rfl (show e.2 + 2 = e.2 + 1 + 1 by ring)
        · rw [hb _ hχe]; exact hv
        · rw [hb _ hχe]
      · refine hreg _ (b e) ?_
        rw [hb _ hchi, hb _ hχe, hrot, hxe]
        show e = D.turn (D.turn e)
        have h1 : D.turn e = D.code.opp e := by
          show (if D.isVirtual e.1 then _ else _) = _
          rw [hv]; rfl
        rw [h1]
        show e = if D.isVirtual e.1 then D.code.opp (D.code.opp e) else _
        rw [hv, D.code.opp_opp]
        rfl
    · exact (hreg (b d) (b (D.nextCorner d))
        (by rw [hb _ h, hb _ ((hχ.1 d).trans h)])).symm
  have hstep : ∀ d d', D.PieceStep d d' → g d = g d' := by
    rintro d d' (rfl | rfl | ⟨hv, rfl⟩)
    · exact (hedge d).symm
    · exact (hnext d).symm
    · cases h : χ d
      · have e1 := (hnext (D.code.edge d)).trans (hedge d)
        have e2 := (hnext (D.code.edge (D.code.opp d))).trans (hedge (D.code.opp d))
        rw [hrot] at e1 e2
        have t1 : D.turn d = D.code.rot d := by
          show (if D.isVirtual d.1 then _ else _) = _
          rw [hv]; rfl
        have t2 : D.turn (D.code.opp d) = D.code.opp (D.code.rot d) := by
          show (if D.isVirtual d.1 then _ else D.code.rot (D.code.opp d)) = _
          rw [hv]
          exact Prod.ext rfl (show d.2 + 2 + 1 = d.2 + 1 + 2 by ring)
        rw [← e1, ← e2, t1, t2]
        have hr : χ (D.code.rot d) = true := by
          rw [show D.code.rot d = (d.1, d.2 + 1) from rfl, hχ.apply_add_one hv, h]; rfl
        have hv' : D.isVirtual (D.code.rot d).1 = false := hv
        exact hopp _ _ (by rw [hb _ hr]; exact hv')
          (by rw [hb _ hr, hb _ ((hχ.apply_opp hv').trans hr)])
      · exact hopp _ _ (by rw [hb _ h]; exact hv)
          (by rw [hb _ h, hb _ ((hχ.apply_opp hv).trans h)])
  let P : D.code.Dart → D.Piece := Quotient.mk _
  let f : BlackRegion hχ → D.Piece ⊕ Fin D.code.loops := Sum.map
    (Quotient.lift (fun x : D.BlackDart χ => P x.1) fun x y hxy => by
      obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (hxy : (blackWalk hχ).SameCycle x y)
      subst hn
      clear hxy
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.trans (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))))) id
  have hf : ∀ u v : BlackRegion hχ, S.r u v → f u = f v := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨h, -, rfl, rfl⟩ := huv
      exact congrArg Sum.inl
        (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨h.2.1, rfl⟩))))
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  refine Nat.card_congr
    { toFun := Quotient.lift f hf
      invFun := Sum.elim (Quotient.lift g fun d d' h => by
          induction h with
          | rel d d' h => exact hstep d d' h
          | refl d => rfl
          | symm d d' _ ih => exact ih.symm
          | trans d d' d'' _ _ ih ih' => exact ih.trans ih') fun l => Quotient.mk S (Sum.inr l)
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨⟨x⟩⟩ | l⟩
    · show g x.1 = Quotient.mk S (Sum.inl (Quotient.mk _ x))
      exact congrArg (fun q => Quotient.mk S (Sum.inl (Quotient.mk _ q)))
        (Subtype.ext (hb _ x.2))
    · rfl
  · rintro (⟨⟨d⟩⟩ | l)
    · show Sum.inl (P (b d).1) = Sum.inl (P d)
      cases h : χ d
      · rw [hb' d h]
        exact congrArg Sum.inl
          (Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))))
      · rw [hb d h]
    · rfl

/-- The graphs of the two colours have equally many edges, one for each classical crossing. -/
theorem card_edge_compl (hχ : D.IsCheckerboardColouring χ) :
    Nat.card (D.ribbonGraph (fun d => !χ d) hχ.compl).Edge =
      Nat.card (D.ribbonGraph χ hχ).Edge := by
  obtain ⟨e, -⟩ := exists_ribbonGraph_edgeEquiv hχ
  obtain ⟨e', -⟩ := exists_ribbonGraph_edgeEquiv hχ.compl
  exact Nat.card_congr (e'.trans e.symm)

/-- The graphs of the two colours have equally many components. -/
theorem numComponentsOn_univ_compl (hχ : D.IsCheckerboardColouring χ) :
    (D.ribbonGraph (fun d => !χ d) hχ.compl).numComponentsOn Set.univ =
      (D.ribbonGraph χ hχ).numComponentsOn Set.univ := by
  rw [numComponentsOn_univ_eq, numComponentsOn_univ_eq]

/-- **Duality of the genus.**  The ribbon graphs of the two colours have one genus. -/
theorem genus_compl (hχ : D.IsCheckerboardColouring χ) :
    (D.ribbonGraph (fun d => !χ d) hχ.compl).genus = (D.ribbonGraph χ hχ).genus := by
  have hV : Nat.card (BlackRegion hχ) =
      (D.ribbonGraph (fun d => !χ d) hχ.compl).numBoundary Set.univ := by
    rw [← numBoundary_empty hχ]
    exact (numBoundary_compl hχ ∅ Set.univ fun a b _ => iff_of_true trivial id).symm
  show (2 * _ + _ - (_ + _)) / 2 = (2 * _ + _ - (_ + _)) / 2
  rw [numComponentsOn_univ_compl hχ, card_edge_compl hχ, ← hV, numBoundary_univ hχ,
    Nat.add_comm (Nat.card (BlackRegion hχ.compl))]

end Virtual.LinkDiagram
