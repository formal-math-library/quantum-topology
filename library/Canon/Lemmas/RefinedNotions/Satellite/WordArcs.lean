/-
The arc diagram of a planar word of cups, caps and crossings.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.WordArcs
import Canon.Lemmas.FoamCategories.Kirby.WordMoves

/-!
# The diagram of a planar word

A planar word of cups, caps and crossings is drawn by a planar arc diagram with a hole for every
crossing: its pieces are stacked, the first lowest.  The complex of the word is the operation of
this diagram on the brackets of its crossings.

## Main definitions

* `RefinedNotions.planarArcs`: the diagram of a word.
* `RefinedNotions.wordOver`: the over strands at its crossings.

## Main results

* `RefinedNotions.nonempty_wordComplex_iso_planarArcs`: the complex of the word.
-/

open CategoryTheory BarNatan FoamCat

namespace RefinedNotions

/-! ### The arcs of a word -/

/-- The arcs of a flat diagram, without holes. -/
def flatArcs {a b : ℕ} (D : TemperleyLiebB.Diagram a b) :
    ArcDiagram (Fin 0) (fun _ => 4) (a + b) where
  pair := Sum.elim (fun q => Sum.inl ((Smoothing.ofDiagram D).pair q)) fun y => y.1.elim0
  pair_pair := by
    rintro (q | ⟨i, p⟩)
    · exact congrArg Sum.inl ((Smoothing.ofDiagram _).pair_pair q)
    · exact i.elim0
  pair_ne := by
    rintro (q | ⟨i, p⟩)
    · exact fun h => (Smoothing.ofDiagram _).pair_ne q (Sum.inl_injective h)
    · exact i.elim0
  loops := 0

/-- A flat diagram can be drawn. -/
theorem isDrawable_flatArcs {a b : ℕ} (D : TemperleyLiebB.Diagram a b) :
    (flatArcs D).IsDrawable := by
  refine (ArcDiagram.isDrawable_congr
    (D := (Smoothing.ofDiagram D).toArcDiagram) (D' := flatArcs D)
    ((Equiv.refl (Fin (a + b))).sumCongr (Equiv.equivOfIsEmpty _ _)) ?_ ?_).1
    (Smoothing.toArcDiagram_isDrawable _)
  · rintro (q | ⟨i, p⟩)
    · rfl
    · exact i.elim0
  · rintro (q | ⟨i, p⟩)
    · rfl
    · exact i.elim0

/-- The arcs of a piece among `n` strands, with a hole for a crossing. -/
def pieceArcs {n : ℕ} : (p : PlanarPiece) → p.place + p.ins ≤ n →
    ArcDiagram (Fin p.crossings) (fun _ => 4) (n + p.after n)
  | .cup i, h => flatArcs (TemperleyLiebB.Diagram.cupAt i h)
  | .cap i, h => flatArcs (capDiagram n i h)
  | .cross i _, h => crossingArcs i h

/-- A piece can be drawn. -/
theorem isDrawable_pieceArcs {n : ℕ} : ∀ (p : PlanarPiece) (h : p.place + p.ins ≤ n),
    (pieceArcs p h).IsDrawable
  | .cup _, _ => isDrawable_flatArcs _
  | .cap _, _ => isDrawable_flatArcs _
  | .cross _ _, _ => isDrawable_crossingArcs _ _

/-- The place of a crossing of a word on a piece among the crossings of the longer word. -/
def pieceSlot (a b : ℕ) : (Σ s : Fin 2, Fin (![a, b] s)) → Fin (b + a)
  | ⟨⟨0, _⟩, p⟩ => Fin.natAdd b (p : Fin a)
  | ⟨⟨1, _⟩, p⟩ => Fin.castAdd a (p : Fin b)

/-- The crossings of a word on a piece, in the order of the longer word. -/
def pieceSlots (a b : ℕ) : (Σ s : Fin 2, Fin (![a, b] s)) ≃ Fin (b + a) where
  toFun := pieceSlot a b
  invFun := Fin.addCases (fun p => ⟨1, p⟩) fun p => ⟨0, p⟩
  left_inv := by
    rintro ⟨⟨s, hs⟩, p⟩
    match s, hs, p with
    | 0, _, p => exact Fin.addCases_right (m := b) (n := a) p
    | 1, _, p => exact Fin.addCases_left (m := b) (n := a) p
  right_inv q := by
    refine Fin.addCases (fun p => ?_) (fun p => ?_) q
    · exact congrArg (pieceSlot a b) (Fin.addCases_left (m := b) (n := a)
        (motive := fun _ => Σ s : Fin 2, Fin (![a, b] s)) (left := fun p => ⟨1, p⟩)
        (right := fun p => ⟨0, p⟩) p)
    · exact congrArg (pieceSlot a b) (Fin.addCases_right (m := b) (n := a)
        (motive := fun _ => Σ s : Fin 2, Fin (![a, b] s)) (left := fun p => ⟨1, p⟩)
        (right := fun p => ⟨0, p⟩) p)

/-- A word and a piece below it, as the contents of the two holes of a stack. -/
def stackParts {a b c m l : ℕ} (W : ArcDiagram (Fin m) (fun _ => 4) (b + c))
    (P : ArcDiagram (Fin l) (fun _ => 4) (a + b)) :
    ∀ s : Fin 2, ArcDiagram (Fin (![m, l] s)) (fun _ => 4) (stackSizes a b c s)
  | ⟨0, _⟩ => W
  | ⟨1, _⟩ => P

/-- The contents of the two holes can be drawn. -/
theorem isDrawable_stackParts {a b c m l : ℕ} {W : ArcDiagram (Fin m) (fun _ => 4) (b + c)}
    {P : ArcDiagram (Fin l) (fun _ => 4) (a + b)} (hW : W.IsDrawable) (hP : P.IsDrawable) :
    ∀ s, (stackParts W P s).IsDrawable
  | ⟨0, _⟩ => hW
  | ⟨1, _⟩ => hP

/-- **The diagram of a planar word** with `n` strands below: its pieces stacked, the first
lowest. -/
def planarArcs : (n : ℕ) → (w : List PlanarPiece) → Fits n w →
    ArcDiagram (Fin (wordCrossings w)) (fun _ => 4) (n + wordAfter n w)
  | n, [], _ => flatArcs (TemperleyLiebB.Diagram.id n)
  | n, p :: w, h =>
    ((stackArcs n (p.after n) (wordAfter (p.after n) w)).subst
      (stackParts (planarArcs (p.after n) w h.2) (pieceArcs p h.1))).reindex
        (pieceSlots (wordCrossings w) p.crossings)

/-- The diagram of a word can be drawn. -/
theorem isDrawable_planarArcs : ∀ (n : ℕ) (w : List PlanarPiece) (h : Fits n w),
    (planarArcs n w h).IsDrawable
  | _, [], _ => isDrawable_flatArcs _
  | _, p :: w, h => ((isDrawable_stackArcs _ _ _).subst (isDrawable_stackParts
      (isDrawable_planarArcs _ w h.2) (isDrawable_pieceArcs p h.1))).reindex _

/-- Whether the strand through the darts `1` and `3` of a piece is above. -/
def pieceOver : PlanarPiece → Bool
  | .cross _ o => !o
  | .cup _ | .cap _ => false

/-- Whether the strand through the darts `1` and `3` is above, at the crossings of a word. -/
def wordOver : (w : List PlanarPiece) → Fin (wordCrossings w) → Bool
  | [] => Fin.elim0
  | p :: w => Fin.addCases (fun _ : Fin p.crossings => pieceOver p) (wordOver w)

/-! ### The complex of a word -/

noncomputable section

variable {R : Type} [CommRing R]

/-- A flat diagram is its smoothing. -/
def flatArcsObjIso {a b : ℕ} (D : TemperleyLiebB.Diagram a b) (F : ∀ _ : Fin 0, ShiftedDotted R 4) :
    ((flatArcs D).shiftedDotOp (R := R) (isDrawable_flatArcs D)).obj F ≅
      ShiftedDotted.of R (Smoothing.ofDiagram D) 0 :=
  ShiftedDotted.isoOfIso R (O' := Smoothing.ofDiagram D)
    { pair_eq := fun q => by
        rw [ArcDiagram.IsDrawable.smoothing_pair (isDrawable_flatArcs D)]
        have h : ((flatArcs D).subst fun i =>
            (Cob3Dotl.smoothing R (F i).obj.obj).toArcDiagram).pair (Sum.inl q) =
              Sum.inl ((Smoothing.ofDiagram D).pair q) :=
          ArcDiagram.subst_pair_eq_of_iterate _ _ _ _ 0 rfl
        have : IsEmpty (Σ _ : Fin 0, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
        exact Sum.inl_injective ((ArcDiagram.inl_outerPair _ q).trans h)
      loop :=
        have : IsEmpty ((flatArcs D).SubstLoop fun i =>
            (Cob3Dotl.smoothing R (F i).obj.obj).toArcDiagram) :=
          isEmpty_closedCurve_of_forall_iterate (ArcDiagram.substArc_involutive _ _)
            ArcDiagram.substSeam_involutive (by
              rintro ((q | ⟨i, p⟩) | ⟨i, w⟩)
              · exact ⟨0, rfl⟩
              · exact i.elim0
              · exact i.elim0)
        (Equiv.sumEmpty _ _).trans (Fintype.equivFin (Smoothing.ofDiagram _).Loop).symm }
    (Finset.sum_eq_zero fun i _ => i.elim0)

/-- A flat diagram as an operation without arguments. -/
theorem nonempty_single_iso_flatArcs {a b : ℕ} (D : TemperleyLiebB.Diagram a b)
    (Ω : Fin 0 → CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ) (hΩ : ∀ c, boundedAbove (Ω c)) :
    Nonempty ((TangleKom.single (k := R) (Smoothing.ofDiagram D) 0 0).1 ≅
      boundedAboveOperation ((flatArcs D).shiftedDotOp (isDrawable_flatArcs D))
        (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_flatArcs D)) (Or.inl rfl) Ω
          hΩ) := by
  obtain ⟨e⟩ := nonempty_boundedAboveOperation_isEmpty (c := ComplexShape.up ℤ)
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_flatArcs D)) (Or.inl rfl) Ω hΩ
  exact ⟨oneSummandMapIso 0 (flatArcsObjIso D _).symm ≪≫ e.symm⟩

/-- The complex of a piece is the operation of its diagram on the bracket of its crossing. -/
theorem nonempty_pieceComplex_iso {n : ℕ} : ∀ (p : PlanarPiece) (h : p.place + p.ins ≤ n),
    Nonempty ((pieceComplex R n p).1 ≅
      boundedAboveOperation ((pieceArcs p h).shiftedDotOp (isDrawable_pieceArcs p h))
        (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_pieceArcs p h)) (Or.inl rfl)
        (fun _ => crossingBracket R (pieceOver p)) fun _ => boundedAbove_crossingBracket R _)
  | .cup i, h => by
    rw [pieceComplex, dif_pos (show i ≤ n from h)]
    exact nonempty_single_iso_flatArcs _ _ _
  | .cap i, h => by
    rw [pieceComplex, dif_pos (show i + 1 < n from h)]
    exact nonempty_single_iso_flatArcs _ _ _
  | .cross i o, h => by
    rw [pieceComplex, dif_pos (show i + 1 < n from h)]
    have := additive_mapMat (oneHoleOp (R := R) (crossingArcs (n := n) i h)
      (isDrawable_crossingArcs i h))
    obtain ⟨e⟩ := nonempty_mapped_holeEdge_iso (R := R) (sh := ComplexShape.up ℤ) (Or.inl rfl)
      i h (!o) 0 (show (ComplexShape.up ℤ).Rel 0 1 by simp)
    have : (Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R 4)) ⋙
        (crossingArcs (n := n) i h).shiftedDotOp (isDrawable_crossingArcs i h)).Additive :=
      oneHoleOp_additive (R := R) _ (isDrawable_crossingArcs i h)
    obtain ⟨eU⟩ := nonempty_boundedAboveOperation_unique
      (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_crossingArcs (n := n) i h))
      (Or.inl rfl) (crossingBracket R (!o)) (boundedAbove_crossingBracket R _)
    exact ⟨e.symm ≪≫ eU.symm⟩

/-- **The complex of a planar word** is the operation of its diagram on the brackets of its
crossings. -/
theorem nonempty_wordComplex_iso_planarArcs : ∀ (n : ℕ) (w : List PlanarPiece) (h : Fits n w),
    Nonempty ((wordComplex R n w).1 ≅
      boundedAboveOperation ((planarArcs n w h).shiftedDotOp (isDrawable_planarArcs n w h))
        (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_planarArcs n w h)) (Or.inl rfl)
        (fun c => crossingBracket R (wordOver w c)) fun _ => boundedAbove_crossingBracket R _)
  | n, [], _ => nonempty_single_iso_flatArcs _ _ _
  | n, p :: w, h => by
    obtain ⟨eW⟩ := nonempty_wordComplex_iso_planarArcs (p.after n) w h.2
    obtain ⟨eP⟩ := nonempty_pieceComplex_iso (R := R) p h.1
    let W := planarArcs (p.after n) w h.2
    let P := pieceArcs p h.1
    let e := pieceSlots (wordCrossings w) p.crossings
    let D := stackArcs n (p.after n) (wordAfter (p.after n) w)
    let Ω : ∀ (s : Fin 2) (_ : Fin (![wordCrossings w, p.crossings] s)),
        CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ
      | ⟨0, _⟩, c => crossingBracket R (wordOver w c)
      | ⟨1, _⟩, _ => crossingBracket R (pieceOver p)
    have hΩ : ∀ s c, boundedAbove (Ω s c)
      | ⟨0, _⟩, _ => boundedAbove_crossingBracket R _
      | ⟨1, _⟩, _ => boundedAbove_crossingBracket R _
    have hp : ∀ x, (planarArcs n (p :: w) h).pair (ArcDiagram.reindexEnd e x) =
        ArcDiagram.reindexEnd e ((D.subst (stackParts W P)).pair x) := fun x =>
      congrArg (fun y => ArcDiagram.reindexEnd e ((D.subst (stackParts W P)).pair y))
        (ArcDiagram.reindexEndSymm_reindexEnd e x)
    have hΩ' : ∀ c, HEq (Ω (e.symm c).1 (e.symm c).2)
        (crossingBracket R (wordOver (p :: w) c)) := by
      intro c
      obtain ⟨⟨⟨s, hs⟩, q⟩, rfl⟩ := e.surjective c
      rw [e.symm_apply_apply]
      match s, hs, q with
      | 0, _, q => exact heq_of_eq (congrArg (crossingBracket R) (Fin.addCases_right
          (m := p.crossings) (motive := fun _ => Bool) (left := fun _ => pieceOver p)
          (right := wordOver w) q).symm)
      | 1, _, q => exact heq_of_eq (congrArg (crossingBracket R) (Fin.addCases_left
          (n := wordCrossings w) (motive := fun _ => Bool) (left := fun _ => pieceOver p)
          (right := wordOver w) q).symm)
    obtain ⟨eT⟩ := ArcDiagram.nonempty_boundedAboveOperation_compose (R := R)
      (sh := ComplexShape.up ℤ) D (isDrawable_stackArcs _ _ _) (stackParts W P)
      (isDrawable_stackParts (isDrawable_planarArcs _ w h.2) (isDrawable_pieceArcs p h.1))
      e (fun _ => rfl) (planarArcs n (p :: w) h) (isDrawable_planarArcs n (p :: w) h) hp rfl
      (Or.inl rfl) Ω hΩ (fun c => crossingBracket R (wordOver (p :: w) c))
      (fun _ => boundedAbove_crossingBracket R _) hΩ'
    refine ⟨boundedAboveMapIso (hF := isSlotAdditive_stackOp) (hc := Or.inl rfl) _ _ ?_ ≪≫
      eT.symm⟩
    intro ⟨s, hs⟩
    match s, hs with
    | 0, _ => exact eW
    | 1, _ => exact eP

end

end RefinedNotions
