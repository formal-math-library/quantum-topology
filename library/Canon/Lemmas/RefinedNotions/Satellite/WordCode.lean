/-
Khovanov's homology of the link drawn by a closed planar word.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.KhovanovBridge
import Canon.Lemmas.FoamCategories.Kirby.RegionHoms
import Canon.Lemmas.RefinedNotions.Satellite.WordArcs

/-!
# Khovanov's homology of a planar word

A planar word that begins and ends without strands draws a link diagram.  The homology of its
complex under the field theory is Khovanov's homology of this diagram.

## Main definitions

* `RefinedNotions.codeOfArcs`, `RefinedNotions.wordCode`: the code of the link diagram.

## Main results

* `RefinedNotions.nonempty_homology_wordComplex`: **the homology of a closed word**.
-/

open CategoryTheory BarNatan FoamCat Diagram

namespace RefinedNotions

/-! ### The code of a closed word -/

open OrientedTangleDiagram in
/-- The code of the link diagram drawn by arcs without ends between crossings, where `o` tells
whether the strand through the darts `1` and `3` is above. -/
def codeOfArcs {n : ℕ} (A : ArcDiagram (Fin n) (fun _ => 4) 0) (hA : A.IsDrawable)
    (o : Fin n → Bool) : PD where
  numCrossings := n
  edge d := dartOf (A.pair (Sum.inr ⟨d.1, d.2⟩))
  edge_edge d := by
    rw [inr_dartOf, A.pair_pair]
    rfl
  edge_ne d h := A.pair_ne (Sum.inr ⟨d.1, d.2⟩) (by
    have h2 := inr_dartOf (A.pair (Sum.inr ⟨d.1, d.2⟩))
    rw [h] at h2
    exact h2.symm)
  isOver := PD.overOfOdd o
  isOver_rot := PD.overOfOdd_rot _
  loops := A.loops
  planar := ⟨⟨A.dartPair_dartPair, hA.faceCount_dartPair _⟩⟩

variable {n : ℕ} (A : ArcDiagram (Fin n) (fun _ => 4) 0) (hA : A.IsDrawable) (o : Fin n → Bool)

/-- The over strands of the code. -/
theorem oddOver_codeOfArcs : (codeOfArcs A hA o).oddOver = o := by
  funext c
  show (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == o c) = o c
  simp

open OrientedTangleDiagram in
/-- The arcs of the code. -/
theorem ofPD_codeOfArcs : ArcDiagram.ofPD (codeOfArcs A hA o) = A := by
  refine ArcDiagram.ext (fun x => ?_) rfl
  show (Sum.inr ⟨((codeOfArcs A hA o).edge (dartOf x)).1, ((codeOfArcs A hA o).edge (dartOf x)).2⟩ :
    ArcEnd (Fin n) (fun _ => 4) 0) = A.pair x
  exact (inr_dartOf _).trans (congrArg A.pair (inr_dartOf x))

/-- Arcs with another number of ends. -/
def castArcs {n k k' : ℕ} (h : k = k') (A : ArcDiagram (Fin n) (fun _ => 4) k) :
    ArcDiagram (Fin n) (fun _ => 4) k' :=
  h ▸ A

theorem isDrawable_castArcs {n k k' : ℕ} (h : k = k') {A : ArcDiagram (Fin n) (fun _ => 4) k}
    (hA : A.IsDrawable) : (castArcs h A).IsDrawable := by
  subst h
  exact hA

/-- **The code of the link diagram drawn by a closed planar word.** -/
def wordCode (w : List PlanarPiece) (h : Fits 0 w) (hw : wordAfter 0 w = 0) : PD :=
  codeOfArcs (castArcs ((zero_add _).trans hw) (planarArcs 0 w h))
    (isDrawable_castArcs _ (isDrawable_planarArcs 0 w h)) (wordOver w)

/-! ### Its homology -/

noncomputable section

/-- The coefficients: the comparison with Khovanov's bracket is available over the rational
numbers. -/
private abbrev k : Type := ℚ

/-- The rational homology of an operation on the brackets of crossings is that of its code. -/
theorem nonempty_homology_operation (i j : ℤ) :
    Nonempty ((((Mat_.lift (ShiftedDotted.tqftPart k ⋙ GradedObject.eval j)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (boundedAboveOperation (A.shiftedDotOp hA)
          (ArcDiagram.isSlotAdditive_shiftedDotOp k _ hA) (Or.inl rfl)
          (fun c => crossingBracket k (o c)) fun _ => boundedAbove_crossingBracket k _)).homology i
        ≃ₗ[k] KhovanovB.bracketHomology k (codeOfArcs A hA o) i j) := by
  have key : ∀ (Q : PD) (A : ArcDiagram (Fin Q.numCrossings) (fun _ => 4) 0) (hA : A.IsDrawable)
      (o : Fin Q.numCrossings → Bool), ArcDiagram.ofPD Q = A → Q.oddOver = o →
      Nonempty ((((Mat_.lift (ShiftedDotted.tqftPart k ⋙
        GradedObject.eval j)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (boundedAboveOperation (A.shiftedDotOp hA)
          (ArcDiagram.isSlotAdditive_shiftedDotOp k _ hA) (Or.inl rfl)
          (fun c => crossingBracket k (o c)) fun _ => boundedAbove_crossingBracket k _)).homology i
        ≃ₗ[k] KhovanovB.bracketHomology k Q i j) := by
    rintro Q _ hA _ rfl rfl
    exact ArcDiagram.nonempty_homology_boundedAboveOperation_linearEquiv Q hA _ i j
  exact key (codeOfArcs A hA o) A hA o (ofPD_codeOfArcs A hA o) (oddOver_codeOfArcs A hA o)

/-- **The homology of a closed planar word** is Khovanov's homology of the link diagram that it
draws, with rational coefficients. -/
theorem nonempty_homology_wordComplex (w : List PlanarPiece) (h : Fits 0 w)
    (hw : wordAfter 0 w = 0) (i j : ℤ) :
    Nonempty ((((Mat_.lift (ShiftedDotted.tqftPart k ⋙ GradedObject.eval j)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (castTop hw (wordComplex k 0 w)).1).homology i ≃ₗ[k]
      KhovanovB.bracketHomology k (wordCode w h hw) i j) := by
  have key : ∀ {n b : ℕ} (hb : b = 0) (X : TangleKom k (0 + b))
      (A : ArcDiagram (Fin n) (fun _ => 4) (0 + b)) (hA : A.IsDrawable) (o : Fin n → Bool),
      Nonempty (X.1 ≅ boundedAboveOperation (A.shiftedDotOp hA)
          (ArcDiagram.isSlotAdditive_shiftedDotOp k _ hA) (Or.inl rfl)
          (fun c => crossingBracket k (o c)) fun _ => boundedAbove_crossingBracket k _) →
      Nonempty ((((Mat_.lift (ShiftedDotted.tqftPart k ⋙
        GradedObject.eval j)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (castTop hb X).1).homology i ≃ₗ[k]
        KhovanovB.bracketHomology k (codeOfArcs (castArcs ((zero_add _).trans hb) A)
          (isDrawable_castArcs _ hA) o) i j) := by
    rintro n b rfl X A hA o ⟨e⟩
    obtain ⟨f⟩ := nonempty_homology_operation A hA o i j
    exact ⟨((HomologicalComplex.homologyFunctor _ _ i).mapIso
      (((Mat_.lift (ShiftedDotted.tqftPart k ⋙
        GradedObject.eval j)).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso e)).toLinearEquiv
          |>.trans f⟩
  exact key hw _ _ _ _ (nonempty_wordComplex_iso_planarArcs 0 w h)

end

end RefinedNotions
