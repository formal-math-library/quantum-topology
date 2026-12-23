/-
Choices on manifolds glued along free 2-cells.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.Seam
import Canon.TuraevViro.StateSumInvariant

/-!
# Orientations and first sides on both sides of a seam

## Main definitions

* `TuraevViro.CellGluing.Seam.manifold`: the manifold glued along a seam.
* `TuraevViro.CellGluing.Seam.orientationInl`, `orientationInr`, `firstSidesInl`, `firstSidesInr`:
  the choices on the two parts that choices on the whole give.
-/

open Function

namespace TuraevViro.CellGluing.Seam

open CategoryTheory MonoidalCategory TensorCat StringNet

variable {A B : CombinatorialThreeManifold} {D : Type}
  (S : Seam A.toCellGluing B.toCellGluing D)

/-- The links of the vertices of the glued space are spheres and discs. -/
abbrev IsManifold : Prop :=
  ∀ v, (S.cells.IsBoundaryVertex v → S.cells.twiceLinkEulerChar v = 2) ∧
    (¬ S.cells.IsBoundaryVertex v → S.cells.twiceLinkEulerChar v = 4)

variable {S} (h : S.IsManifold)

/-- The manifold glued along a seam. -/
@[reducible]
noncomputable def manifold : CombinatorialThreeManifold :=
  ⟨S.cells, h⟩

/-- The orientation of the edges of the first manifold. -/
def orientationInl (o : (manifold h).EdgeOrientation) : A.EdgeOrientation :=
  ⟨fun d => o.1 (inl _ _ d), fun d => o.2.1 (inl _ _ d), fun d hd =>
    (congrArg o.1 (S.glue_inl (S.notMem_left hd))).symm.trans
      (o.2.2 (inl _ _ d) (S.isInterior_inl.2 (.inl hd)))⟩

/-- The orientation of the edges of the second manifold. -/
def orientationInr (o : (manifold h).EdgeOrientation) : B.EdgeOrientation :=
  ⟨fun d => o.1 (inr _ _ d), fun d => o.2.1 (inr _ _ d), fun d hd =>
    (congrArg o.1 (S.glue_inr (S.notMem_right hd))).symm.trans
      (o.2.2 (inr _ _ d) (S.isInterior_inr.2 (.inl hd)))⟩

/-- The first sides of the 2-cells of the first manifold. -/
def firstSidesInl (b : (manifold h).FirstSides) : A.FirstSides :=
  ⟨fun p => b.1 (.inl p), fun p f q d hd hg => by
    refine b.2 (.inl p) f (.inl q) d (S.isInterior_inl.2 (.inl hd)) ?_
    have h₀ := A.isInterior_step_symm.2 hd
    exact (S.glue_inl (S.notMem_left h₀)).trans (congrArg (inl A.toCellGluing B.toCellGluing) hg)⟩

/-- The first sides of the 2-cells of the second manifold. -/
def firstSidesInr (b : (manifold h).FirstSides) : B.FirstSides :=
  ⟨fun p => b.1 (.inr p), fun p f q d hd hg => by
    refine b.2 (.inr p) f (.inr q) d (S.isInterior_inr.2 (.inl hd)) ?_
    have h₀ := B.isInterior_step_symm.2 hd
    exact (S.glue_inr (S.notMem_right h₀)).trans (congrArg (inr A.toCellGluing B.toCellGluing) hg)⟩

/-- The other side of a 2-cell of the first manifold. -/
theorem partner_faceInl (b : (manifold h).FirstSides) {i : Σ p, A.Face p}
    (hi : A.partner (firstSidesInl h b) i ≠ i) :
    (manifold h).partner b (S.faceInl i) = S.faceInl (A.partner (firstSidesInl h b) i) :=
  congrArg S.cells.faceOf (S.glue_inl (S.notMem_left (A.isInterior_firstSide _ hi)))

/-- The other side of a 2-cell of the second manifold. -/
theorem partner_faceInr (b : (manifold h).FirstSides) {i : Σ p, B.Face p}
    (hi : B.partner (firstSidesInr h b) i ≠ i) :
    (manifold h).partner b (S.faceInr i) = S.faceInr (B.partner (firstSidesInr h b) i) :=
  congrArg S.cells.faceOf (S.glue_inr (S.notMem_right (B.isInterior_firstSide _ hi)))

end TuraevViro.CellGluing.Seam
